"""Recheck every public result, the book order and the companion index."""
import argparse
import hashlib
import json
import os
import tempfile
from pathlib import Path
import re
import subprocess


here = Path(__file__).resolve().parent
book = here.parent
prefix = "C26."
public = re.compile(r"^(?:theorem|lemma) ([\w']+)", re.M)


def check(test, msg):
    if not test:
        raise ValueError(msg)


def source(path):
    raw = path.read_text(encoding="utf-8")
    code = re.sub(r"(?s)/-.*?-/", "", raw)
    code = re.sub(r"--.*", "", code)
    bad = r"\b(sorry|admit|sorryAx|unsafe|axiom|opaque|native_decide|extern|implemented_by)\b"
    check(not re.search(bad, code), f"Unreviewed declaration or proof escape in {path}")
    check("set_option warningAsError true" in code, f"Expected strict warnings in {path}")
    return raw, code


def predicate(text, label):
    blocks = re.findall(r"(?ms)^def " + label + r"\b(.*?)(?=\n\s*\n)", text)
    check(len(blocks) == 1, "Missing or duplicate predicate " + label)
    signature, separator, expression = blocks[0].partition(":=")
    check(separator, "Missing predicate definition " + label)
    return signature.strip().removesuffix(": Prop").split(), expression.split()


def run(*args, env=None):
    p = subprocess.run(args, cwd=here, env=env, text=True, capture_output=True, encoding="utf-8")
    if p.returncode:
        raise RuntimeError(p.stdout + p.stderr)
    return p.stdout


def sync(path, data):
    if options.write:
        path.write_bytes(data.encode("utf-8"))
    check(path.read_text(encoding="utf-8") == data, f"{path.name} changed")


def audit(unit, names):
    head = "module\n\npublic " if unit == "C26" else ""
    text = head + "import " + unit + "\n\n" + "".join("#print axioms " + n + "\n" for n in names)
    path = here / ("Audit.lean" if unit == "C26Lab" else "BookAudit.lean")
    sync(path, text)
    result = run("lake", "env", "lean", path.name)
    return result, dependencies(unit, names, result)


def dependencies(unit, names, result):
    lines = result.splitlines()
    check(len(lines) == len(names), "Incomplete report for " + unit)
    deps = {}
    for name, line in zip(names, lines):
        mat = re.fullmatch("'" + re.escape(name) +
                           r"' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
        check(mat, f"Unexpected output for {name} in {line}")
        ds = set(mat[1].split(", ")) if mat[1] else set()
        check(ds <= {"propext", "Classical.choice", "Quot.sound"}, f"{name} uses {ds}")
        deps[name] = sorted(ds)
    return deps


def audit_probes():
    # Build outside the source tree, with only the pinned Lean distribution.
    with tempfile.TemporaryDirectory() as temp:
        env = dict(os.environ, LEAN_PATH=temp)
        (Path(temp) / "C26Lab").mkdir()
        for unit in ["C26Lab/Formalization", "ProbeThreshold", "ProbeRisk"]:
            output = run("lean", "-o", str(Path(temp) / (unit + ".olean")),
                         unit + ".lean", env=env)
            if unit != "C26Lab/Formalization":
                _, body = source(here / (unit + ".lean"))
                names = [prefix + unit + "." + n for n in public.findall(body)]
                dependencies(unit, names, output)
                print(output, end="")


def audit_standalone(modules):
    count = 0
    for module in sorted(modules):
        raw, code = source(here / (module + ".lean"))
        namespace = prefix + module.removeprefix("C26")
        names = [namespace + "." + name for name in public.findall(code)]
        check(names, "Missing standalone theorems in " + module)
        if "#print axioms" not in code:
            raw += "\n" + "".join("#print axioms " + n + "\n" for n in names)
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Audit.lean"
            path.write_text(raw, encoding="utf-8")
            output = run("lake", "env", "lean", str(path))
        # Some supplements print their worked examples before their general
        # statements. Match every full name exactly once in either order.
        dependencies(module, sorted(names), "\n".join(sorted(output.splitlines())))
        print(f"{module}: {len(names)} axiom reports verified", flush=True)
        count += len(names)
    return count


parser = argparse.ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--index-only", action="store_true",
                  help="check the source and proof index without building Lean")
mode.add_argument("--probes", action="store_true",
                  help="check the index, then compile and audit the Chapter 57 supplements")
mode.add_argument("--write", action="store_true", help="refresh checked reports after source edits")
options = parser.parse_args()
meta = json.loads((book / "audit.json").read_text(encoding="utf-8"))
volume = book / "C26.lean"
check(hashlib.sha256(volume.read_bytes()).hexdigest() == meta["source_sha256"], "Rebuild C26 first")
raw, code = source(volume)
# Keep the Std-only companion insulated from the book's Mathlib instances.
# Generate these declarations from the exact blocks printed in Chapter 11.
kernel = []
for name in ("def cfPairs", "theorem cfPairsFormula", "theorem cfPacking",
             "theorem cfNetChoice", "def cfEvenProd", "theorem cfCosh"):
    hits = re.findall(r"(?ms)^"+name+r"\b.*?(?=^/-!)", raw)
    check(len(hits)==1, f"Missing or duplicate canonical source block: {name}")
    kernel.append(hits[0].rstrip())
sync(here / "C26StdKernel.lean",
     "import Std\n\nset_option warningAsError true\n\n"
     + "namespace C26.StdKernel\n\n" + "\n\n".join(kernel)
     + "\n\nend C26.StdKernel\n")
kinds = "Theorem|Lemma|Proposition|Exercise|Example|Counterexample|Corollary"
label = re.compile(r"^\*\*(" + kinds + r") (\d+)\.(\d+) · (.+?[.?])\*\* (.+)$", re.M)
proof = re.compile(r"^\*\*(Proof|Solution)\.\*\* ", re.M)
events = sorted((m.start(), k, m) for k, regex in enumerate([label, proof, public])
                for m in regex.finditer(raw))
ids = [(ch, n) for ch in range(1, 61)
       for n in range(1, {10: 10, 11: 12, 12: 14, 13: 28, 14: 15, 15: 32, 16: 21, 17: 21, 18: 32, 19: 22, 20: 61, 21: 38, 23: 6, 47: 8, 50: 7, 52: 7, 54: 7, 55: 8, 60: 7}.get(ch, 5))]
check(len(events) == 3*len(ids), f"Expected {len(ids)} numbered arguments")
numbered = {}
for j, item in enumerate(ids):
    part = events[3*j:3*j+3]
    check([e[1] for e in part] == [0, 1, 2], f"Broken order at item {j+1}")
    a, b, c = [e[2] for e in part]
    kind, ch, n, title, claim = a.groups()
    check((int(ch), int(n)) == item, "Sequence error " + title)
    check((kind == "Exercise") == (b[1] == "Solution"), "Wrong argument type " + title)
    numbered[ch+"."+n] = c[1]
inline = [prefix + n for n in numbered.values()]
check(inline == list(meta["dependencies"]), "Changed inline names or order")
check(public.findall(code) == list(numbered.values()), "Additional book declarations")
_, imports = source(here / "C26Lab.lean")
mods = re.findall(r"^import C26Lab\.(\w+)$", imports, re.M)
files = {p.stem: p for p in (here / "C26Lab").glob("*.lean")}
check(set(mods) == set(files), "Missing project imports")
supp = []
header = ["C26 · supplemental public declarations · Lean 4.36.0"]
for mod in mods:
    path = files[mod]
    _, body = source(path)
    ns = prefix + mod
    check(re.findall(r"^namespace (.*)$", body, re.M) == [ns], "Unexpected namespace " + mod)
    names = [ns + "." + n for n in public.findall(body)]
    check(names, f"No public statements for {mod}")
    supp.extend(names)
    header.append(f"{path.name}  {len(names)}  {hashlib.sha256(path.read_bytes()).hexdigest()}")
check(len(set(inline + supp)) == len(inline + supp), "Duplicate name")
index = (here / "Correspondence.md").read_text(encoding="utf-8")
rows = re.findall(r"^\| (\d+\.\d+) \| ([^|]+) \| ([^|]+) \|", index, re.M)
expected = [f"{ch}.{n}" for ch, n in ids]
check([r[0] for r in rows] == expected, "Review set or order changed")
# Standalone files have separate axiom checks. Bind each reference to its
# actual item so an unrelated but syntactically valid link cannot pass.
standalone = {
    "21.5": [("C26UniformBlocks", "block_count")],
    "21.6": [("C26UniformBlocks", "block_mass")],
    "21.7": [("C26UniformBlocks", "history_block_count")],
    "21.8": [("C26UniformBlocks", "history_block_mass")],
    "21.19": [("C26UniformBlocks", "seen_mono")],
    "21.20": [("C26UniformBlocks", "seen_step")],
    "21.21": [("C26UniformBlocks", "hit_unique")],
    "21.22": [("C26UniformBlocks", "hit_card")],
    "21.23": [("C26UniformBlocks", "hit_exists")],
    "21.26": [("C26UniformBlocks", "seen_agree")],
    "22.1": [("C26LeverageComposition", "safe_weights lower_sharp upper_sharp"),
             ("C26SketchRank", "sketch_injective changed_sketch_injective changed_lower")],
    "48.4": [("C26SharedEvidence", "sharedMedian_event rare_probability")],
    "49.2": [("C26SharedEvidence", "full_mean deflated_mean full_variance deflated_variance")],
    "53.1": [("C26MomentCertificates", "repeated_mass diagonal_form")],
    "53.2": [("C26Normalization", "normalized_mean normalization_bias")],
    "53.4": [("C26MomentCertificates", "same_affine matching_first_different_second no_single_node")],
    "57.1": [("ProbeThreshold", "probes_up"),
             ("ProbeRisk", "population sum_squares weighted_le error_event certificate sign_certificate triangle_count")],
    "57.2": [("ProbeThreshold", "variance_down one_iff two_iff boundary least_at_boundary")],
    "58.3": [("C26DeflationCensus", "coordinate_variance original_variance variance_ratio")],
    "58.4": [("C26DeflationCensus", "diagonal_sign_constant diagonal_coordinate_mean diagonal_coordinate_variance")],
}
check(standalone.keys() <= numbered.keys(), "Unknown standalone item")
for num, name, extras in rows:
    check(numbered[num] == name.strip(chr(96)), "Inline link at " + num)
    if num in standalone:
        refs = standalone[num]
        for module, required in refs:
            _, body = source(here / (module + ".lean"))
            namespace = prefix + module.removeprefix("C26")
            check(re.findall(r"^namespace (.*)$", body, re.M) == [namespace],
                  "Wrong standalone namespace at " + num)
            missing = set(required.split()) - set(public.findall(body))
            check(not missing, f"Missing standalone results at {num}: {sorted(missing)}")
            if module == "ProbeThreshold":
                # Keep the Std-only model aligned with the printed predicate.
                check(predicate(code, "trAdequate") == predicate(body, "adequate"),
                      "Probe certificate differs from Chapter 57")
        pattern = ", ".join(r"\[[^\[\]]+\]\(" + re.escape(mod + ".lean") + r"\)" for mod, _ in refs)
        if num == "22.1":
            companions = "`Leverage.columnBounds`, `Leverage.rowBounds`, `Leverage.safeWeight`"
            pattern = re.escape(companions + ", ") + pattern
        check(re.fullmatch(pattern, extras), "Wrong standalone reference at " + num)
        if num != "22.1":
            continue
        extras = companions
    check(extras == "Inline only" or re.fullmatch(r"`[\w.]+`(?:, `[\w.]+`)*", extras),
          "Unparsed companion reference at " + num)
    for extra in re.findall(chr(96) + r"([\w.]+)" + chr(96), extras):
        check(prefix + extra in supp, "Unknown companion theorem " + extra)
print(f"Checked {len(rows)} index entries including {len(standalone)} items with standalone files.", flush=True)
if options.index_only:
    print("Lean compilation and axiom checks are separate.")
    raise SystemExit(0)
audit_probes()
if options.probes:
    raise SystemExit(0)

print(run("lake", "build").strip(), flush=True)
modules = {mod for references in standalone.values() for mod, _ in references}
extra_count = audit_standalone(modules - {"ProbeRisk", "ProbeThreshold"})
_, actual = audit("C26", inline)
check(actual == meta["dependencies"], "Changed book dependencies")
report, _ = audit("C26Lab", supp)
header.append(f"Public theorems {len(supp)}")
sync(here / "axioms.txt", "\n".join(header) + "\n\n" + report)
print(f"{extra_count} additional standalone results checked")
print(f"{len(inline)} inline, {len(supp)} public companion results, {len(rows)} indexed comparisons")
