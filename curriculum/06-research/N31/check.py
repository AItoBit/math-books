"""Check every named N31 theorem and its transitive axiom dependencies."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
source = (root / "N31.lean").read_text(encoding="utf-8")
edition = json.loads((root / "edition.json").read_text(encoding="utf-8"))
assert hashlib.sha256((root / "N31.lean").read_bytes()).hexdigest() == edition["sha256"]["N31.lean"]
namespace = []
names = []
for line in source.splitlines():
    if m := re.match(r"namespace (\w+)", line):
        namespace.append(m[1])
    elif re.match(r"end \w+", line):
        namespace.pop()
    elif m := re.match(r"theorem (\w+)", line):
        names.append(".".join(namespace + [m[1]]))
assert len(names) == edition["formal_declarations"]
with tempfile.TemporaryDirectory() as tmp:
    audit = Path(tmp) / "Audit.lean"
    audit.write_text(source + "\n" + "\n".join("#print axioms " + n for n in names), encoding="utf-8")
    result = subprocess.run(["lean", str(audit)], text=True, capture_output=True, check=True)
    rows = result.stdout.splitlines()
    if len(rows) != len(names):
        raise RuntimeError(result.stdout + result.stderr)
    for name, row in zip(names, rows):
        if not row.startswith("'" + name + "' "):
            raise RuntimeError(row)
        if "depends on axioms:" in row:
            axioms = set(re.findall(r"[\w.]+", row.split("depends on axioms:", 1)[1]))
            if axioms - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(row)
        elif "does not depend on any axioms" not in row:
            raise RuntimeError(row)
    if "--write" in __import__("sys").argv:
        (root / "axioms.txt").write_text(f"Checked declarations: {len(names)}\nSource SHA256: {edition['sha256']['N31.lean']}\n" + result.stdout, encoding="utf-8")
    print(result.stdout, end="")
print(f"N31: {len(names)} theorem axiom audits passed")
