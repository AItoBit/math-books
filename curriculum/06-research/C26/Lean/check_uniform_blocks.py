"""Check the finite-word results and their axiom dependencies."""
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
source = (root / "C26UniformBlocks.lean").read_text(encoding="utf-8")
code = re.sub(r"(?s)/-.*?-/", "", source)
code = re.sub(r"--.*", "", code)
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", code):
    raise ValueError("Unreviewed proof escape")
names = re.findall(r"^theorem (\w+)", code, re.M)
if not names:
    raise ValueError("No theorems")
subprocess.run(["lake", "build", "C26Lab.Coverage"], cwd=root, check=True)
with tempfile.TemporaryDirectory() as tmp:
    audit = Path(tmp) / "Audit.lean"
    audit.write_text(source + "\n" + "\n".join(
        "#print axioms C26.UniformBlocks." + n for n in names), encoding="utf-8")
    result = subprocess.run(["lake", "env", "lean", str(audit)], cwd=root,
                            check=False, text=True, capture_output=True)
if result.returncode:
    raise RuntimeError(result.stdout + result.stderr)
lines = result.stdout.splitlines()
if len(lines) != len(names):
    raise ValueError(result.stdout)
for name, line in zip(names, lines):
    match = re.fullmatch(r"'C26.UniformBlocks\." + re.escape(name) +
                         r"' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
    if not match or (match[1] and set(match[1].split(", ")) -
                     {"propext", "Classical.choice", "Quot.sound"}):
        raise ValueError(line)
print(result.stdout, end="")
