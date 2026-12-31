"""Recheck every public result, the book order and the companion index."""
import argparse
import hashlib
import json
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


def run(*args):
    p = subprocess.run(args, cwd=here, text=True, capture_output=True, encoding="utf-8")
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
    return result, deps


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true", help="refresh checked reports after source edits")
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
label = re.compile(r"^\*\*(" + kinds + r") (\d+)\.(\d+) · (.+?[.?](?: ★{1,5})?)\*\* (.+)$", re.M)
proof = re.compile(r"^\*\*(Proof|Solution)\.\*\* ", re.M)
events = sorted((m.start(), k, m) for k, regex in enumerate([label, proof, public])
                for m in regex.finditer(raw))
ids = [(ch, n) for ch in range(1, 61)
       for n in range(1, {1: 13, 2: 16, 3: 16, 4: 16, 5: 16, 6: 17, 7: 12, 8: 8, 9: 8, 10: 16, 11: 17, 12: 14, 13: 33, 14: 15, 15: 32, 16: 21, 17: 22, 18: 32, 19: 24, 20: 63, 21: 71, 22: 17, 23: 11, 24: 9, 33: 46, 34: 24, 35: 38, 36: 37, 37: 19, 46: 10, 47: 44, 48: 20, 49: 32, 50: 64, 51: 12, 52: 7, 53: 8, 54: 7, 55: 8, 56: 6, 58: 10, 59: 7, 60: 7}.get(ch, 5))]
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
for num, name, extras in rows:
    check(numbered[num] == name.strip(chr(96)), "Inline link at " + num)
    check(extras == "Inline only" or re.fullmatch(r"`[\w.]+`(?:, `[\w.]+`)*", extras),
          "Unparsed companion reference at " + num)
    for extra in re.findall(chr(96) + r"([\w.]+)" + chr(96), extras):
        check(prefix + extra in supp, "Unknown companion theorem " + extra)
print(run("lake", "build").strip(), flush=True)
_, actual = audit("C26", inline)
check(actual == meta["dependencies"], "Changed book dependencies")
report, _ = audit("C26Lab", supp)
header.append(f"Public theorems {len(supp)}")
sync(here / "axioms.txt", "\n".join(header) + "\n\n" + report)
print(f"{len(inline)} inline, {len(supp)} public companion results, {len(rows)} indexed comparisons")
