"""Check the actual Verso source in Lean, then query every theorem in one environment."""
from pathlib import Path
from config import root, code as book
import hashlib, re, subprocess, json

def check(src):
    ver = subprocess.check_output(["lean", "--version"], text=True).strip()
    expected = (root/"lean-toolchain").read_text().strip().split(":v")[1]
    assert f"version {expected}," in ver, ver
    code = re.sub(r"(?s)/-!.*?-/", "", src)
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|opaque|native_decide|extern)\b", code)
    imports = ["Std"]
    if book == "C26":
        imports += [
            "Mathlib.Probability.Independence.Integration",
            "Mathlib.Analysis.InnerProductSpace.SingularValues",
            "Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho",
            "Mathlib.Analysis.SpecialFunctions.ImproperIntegrals",
            "Mathlib.Probability.Distributions.Gamma",
            "Mathlib.Analysis.InnerProductSpace.GramMatrix",
            "Mathlib.Probability.Moments.ComplexMGF",
            "Mathlib.MeasureTheory.Function.SpecialFunctions.Inner",
            "Mathlib.Analysis.Analytic.IsolatedZeros",
            "Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic",
            "Mathlib.Data.Fin.Tuple.Sort",
            "Mathlib.Data.Finset.Powerset",
            "Mathlib.MeasureTheory.Measure.Basic",
            "Mathlib.Analysis.Normed.Module.Normalize",
            "Mathlib.Probability.Distributions.Gaussian.Multivariate",
            "Mathlib.Probability.StrongLaw",
            "Mathlib.Analysis.SpecialFunctions.Integrals.Basic",
            "Mathlib.Tactic.Linarith",
            "Mathlib.Tactic.Ring",
            "Mathlib.Tactic.FieldSimp",
            "Mathlib.Tactic.Positivity",
            "Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar",
            "Mathlib.Analysis.InnerProductSpace.Rayleigh",
            "Mathlib.Analysis.InnerProductSpace.Positive",
            "Mathlib.Tactic.FunProp",
            "Mathlib.Analysis.SpecialFunctions.Trigonometric.Series",
            "Mathlib.Probability.Distributions.Bernoulli",
            "Mathlib.Analysis.CStarAlgebra.Matrix",
            "Mathlib.Probability.Moments.Variance",
            "Mathlib.NumberTheory.Harmonic.Bounds",
            "Mathlib.Algebra.Order.Star.Real",
            "Mathlib.Analysis.SpecialFunctions.Exponential",
            "Mathlib.Analysis.Matrix.PosDef",
            "Mathlib.Analysis.Normed.Algebra.MatrixExponential",
            "Mathlib.Analysis.Convex.SpecificFunctions.Basic",
            "Mathlib.Analysis.SpecialFunctions.Log.Deriv",
            "Mathlib.Algebra.Polynomial.Eval.Degree",
            "Mathlib.Analysis.Calculus.Deriv.MeanValue",
            "Mathlib.Analysis.Complex.ExponentialBounds",
            "Mathlib.Analysis.Convex.Integral",
            "Mathlib.Analysis.Convex.Jensen",
            "Mathlib.Analysis.Convex.Mul",
            "Mathlib.Analysis.InnerProductSpace.Adjoint",
            "Mathlib.Analysis.InnerProductSpace.Basic",
            "Mathlib.Analysis.InnerProductSpace.PiL2",
            "Mathlib.Analysis.InnerProductSpace.Projection.Basic",
            "Mathlib.Analysis.Normed.Operator.Basic",
            "Mathlib.Analysis.SpecialFunctions.Arcosh",
            "Mathlib.Analysis.SpecialFunctions.Pow.Real",
            "Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic",
            "Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp",
            "Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse",
            "Mathlib.LinearAlgebra.Span.Basic",
            "Mathlib.MeasureTheory.Constructions.BorelSpace.Order",
            "Mathlib.RingTheory.Polynomial.Chebyshev",
            "Mathlib.Tactic.NormNum",
            "Mathlib.Topology.DenseEmbedding",
            "Mathlib.Algebra.BigOperators.Field",
            "Mathlib.Algebra.Order.BigOperators.Group.Finset",
            "Mathlib.Analysis.Real.Sqrt",
            "Mathlib.Data.Fintype.BigOperators",
            "Mathlib.MeasureTheory.Integral.Bochner.Basic",
            "Mathlib.Tactic.ByContra",
            "MathBooks.Research.C26Support.GoldenThompsonInequality",
        ]
    assert re.findall(r"^(?:public )?import (.*)$", code, re.M) == imports
    stack, names = [], []
    for op, identifier in re.findall(r"^(namespace|end|theorem|lemma) ([\w.]+)", code, re.M):
        if op == "namespace":
            stack.append(identifier)
        elif op == "end":
            assert stack.pop() == identifier
        else:
            names.append(".".join(stack + [identifier]))
    assert names and not stack and len(set(names)) == len(names)
    assert len(names) == len(re.findall(r"\b(?:theorem|lemma)\b",code))
    args = ["lean", "-Ddoc.verso=true", "-DwarningAsError=true"]
    subprocess.run(args + [book+".lean"], check=True)
    probe = src + "\n" + "".join(f"#print axioms {name}\n" for name in names)
    run = subprocess.run(args + ["--stdin"], input=probe, text=True, capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stderr + run.stdout)
    results = {}
    for name in names:
        hits = re.findall("^'" + re.escape(name) +
            r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",run.stdout,re.M)
        assert len(hits)==1, (name, hits)
        deps = sorted(item.strip() for item in hits[0].split(",") if item.strip())
        assert set(deps) <= {"Classical.choice", "propext", "Quot.sound"}, (name,deps)
        results[name] = deps
    report = {"source_sha256": hashlib.sha256(src.encode()).hexdigest(),
              "lean": expected, "theorems":len(names), "dependencies":results}
    Path("audit.json").write_text(json.dumps(report, indent=2) + "\n", newline="\n")
    print(f"Lean {expected} checked {len(results)} declarations")
    Path("axioms.txt").write_text(ver+"\n"+report["source_sha256"]+f"\nChecked declarations: {len(names)}\n"+run.stdout, newline="\n")
    return report

if __name__ == "__main__":
    check(Path(book+".lean").read_text())
