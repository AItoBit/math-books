"""Rebuild C37 and check its proof coverage map. Run with Python 3.10+."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import guide
import companion


def require(test, why):
    if not test:
        raise ValueError(why)


def run(*args):
    p = subprocess.run(args, cwd=here, text=True, capture_output=True, encoding="utf-8")
    if p.returncode:
        raise RuntimeError(p.stdout + p.stderr)
    return p.stdout


here = Path(__file__).resolve().parent
book = here.parent
source = book / "C37.lean"
meta = json.loads((book / "audit.json").read_text(encoding="utf-8"))
raw = source.read_bytes()
require(hashlib.sha256(raw).hexdigest() == meta["source_sha256"], "Source hash changed")
src = raw.decode("utf-8")
code = re.sub(r"(?s)/-!.*?-/", "", src)
require(re.findall(r"^import (.*)$", code, re.M) == ["Std"], "Unexpected import")
forbidden = r"\b(sorry|admit|sorryAx|unsafe|axiom|opaque|native_decide|extern|implemented_by)\b"
require(not re.search(forbidden, code), "Unreviewed proof escape or declaration")
require(re.findall(r"^set_option .*", code, re.M) == [
    "set_option doc.verso true",
    "set_option doc.verso.suggestions false",
    "set_option warningAsError true"], "Changed options")
require(re.findall(r"^(?:namespace|end) .*", code, re.M) ==
        ["namespace C37", "end C37"], "Unexpected scope")
kinds = "Theorem|Lemma|Proposition|Exercise|Example|Counterexample|Corollary"
label = re.compile(r"^\*\*(" + kinds + r") (\d+)\.(\d+) · (.*?[.?])\*\* (.+)$", re.M)
proof = re.compile(r"^\*\*(Proof|Solution)\.\*\* ", re.M)
thm = re.compile(r"^theorem ([\w']+)", re.M)
events = sorted((m.start(), k, m) for k, regex in enumerate([label, proof, thm])
                for m in regex.finditer(src))
require(len(events) == 780, "Check the number of statements, arguments and declarations")
rows = []
for j in range(260):
    part = events[3*j:3*j+3]
    require([e[1] for e in part] == [0, 1, 2], "Missing correspondence at " + str(j))
    a, b, c = [e[2] for e in part]
    kind, ch, n, title, statement = a.groups()
    require((int(ch), int(n)) == (1+j//4, 1+j%4), "Sequence error " + title)
    require((kind == "Exercise") == (b[1] == "Solution"), "Wrong argument type")
    name = "C37." + c[1]
    line = lambda i: 1 + src.count("\n", 0, i)
    rows.append(dict(result=ch+"."+n, kind=kind, title=title, statement=statement,
                     statement_line=line(a.start()), argument_line=line(b.start()),
                     theorem_line=line(c.start()), declaration=name))
names = [r["declaration"] for r in rows]
require(len(set(names)) == 260 and names == list(meta["dependencies"]), "Theorem list mismatch")
require(sum(r["kind"] == "Exercise" for r in rows) == 130, "Exercise count mismatch")
require(len(re.findall(r"\b(?:theorem|lemma)\b", code)) == len(names), "Unmapped declaration")
expected = "import C37\n\n" + "".join("#print axioms "+name+"\n" for name in names)
require((here/"Audit.lean").read_text(encoding="utf-8") == expected, "Audit order changed")
print(run("lake", "build").strip(), flush=True)
result = run("lake", "env", "lean", "Audit.lean")
lines = result.splitlines()
require(len(lines) == len(names), "Missing dependency reports")
standard = {"propext", "Classical.choice", "Quot.sound"}
for row, ln in zip(rows, lines):
    name = row["declaration"]
    m = re.fullmatch("'" + re.escape(name) +
        r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", ln)
    require(m, "Bad axiom report for " + name)
    deps = sorted(x.strip() for x in (m[1] or "").split(",") if x.strip())
    require(set(deps) <= standard and deps == meta["dependencies"][name], "Unexpected dependency")
    row["axioms"] = deps
report = dict(source_sha256=meta["source_sha256"], lean=meta["lean"], results=rows)
if sys.argv[1:] == ["--write"]:
    (here/"coverage.json").write_bytes((json.dumps(report, indent=2, ensure_ascii=False)+"\n").encode())
else:
    require(report == json.loads((here/"coverage.json").read_text(encoding="utf-8")),
            "Proof map changed")
print("C37: 260 statements, 260 arguments, 260 audited declarations, 130 solved exercises.")

supplement = companion.audit()
guide.render(rows, supplement)
print("Verified guide for", len(rows) + len(supplement), "declarations.")
