"""Replay selected editions and capture the kernel's per-declaration reports."""
import json
import re
import subprocess
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = HERE / "historical/cantor1891/Diagonal.lean"
PROBABILITY_DRAFTS = ("InformationTheory", "StochasticCalculus",
                      "MathematicalStatistics", "HighDimensionalProbability",
                      "ProbabilityFoundations", "StatisticsFoundations",
                      "ProbabilityTheoryFoundations", "StochasticProcessesFoundations")
APPLIED_MATHEMATICS = ("NumericalError", "NumericalLinearAlgebraCertificates",
                       "ConvexOptimization", "DataAnalysis", "SignalProcessing",
                       "CombinatorialOptimization", "ClassicalMechanics", "Cryptography")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def declarations(text):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    if re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|opaque|example)\b", code):
        raise ValueError("Incomplete or unindexed declaration")
    names = re.findall(r"^(?:noncomputable )?(?:theorem|lemma|def) (\w+(?:\.\w+)*)", code, re.M)
    if not names or len(set(names)) != len(names):
        raise ValueError("Empty or ambiguous index")
    return names


def parse(names, output, namespace="Historical.Cantor"):
    result = {}
    for name in names:
        qualified = namespace + "." + name
        m = re.search(r"^'" + re.escape(qualified) +
                      r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                      output, re.M)
        if not m:
            raise ValueError("Missing audit for " + qualified)
        used = {x.strip() for x in (m[1] or "").split(",") if x.strip()}
        if used - ALLOWED:
            raise ValueError(f"{qualified} uses {used - ALLOWED}")
        result[name] = sorted(used)
    return result


def replay(source=SOURCE, namespace="Historical.Cantor", report="axioms.json"):
    src = source.read_text(encoding="utf-8")
    names = declarations(src)
    checks = "".join(f"\n#print axioms {namespace}.{n}" for n in names)
    p = subprocess.run(["lake", "env", "lean", "-Ddoc.verso=true", "-DwarningAsError=true", "--stdin"], cwd=ROOT,
                       input=src + checks + "\n", text=True, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, flush=True)
    p.check_returncode()
    audit = dict(toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                 sha256=sha256(src.encode()).hexdigest(), axioms=parse(names, p.stdout, namespace))
    out = ROOT / ".lake/build/editorial"
    out.mkdir(exist_ok=True, parents=True)
    (out / report).write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    print(f"{namespace}: {len(names)} declarations checked", flush=True)
    return audit


if __name__ == "__main__":
    replay()
    for module in PROBABILITY_DRAFTS + APPLIED_MATHEMATICS:
        replay(ROOT / "MathBooks" / f"{module}.lean", f"MathBooks.{module}", f"{module}-axioms.json")
