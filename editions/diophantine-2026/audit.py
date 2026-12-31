"""Check transitive axioms of every theorem in the study editions."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BOOKS = ("ElementaryNumberStudy", "AlgebraicNumberStudy", "AnalyticNumberStudy",
         "EllipticCurvesStudy", "LocalFieldsStudy", "RationalApproximation",
         "ArithmeticTranscendence", "DiophantineMethods")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def main():
    names = []
    for book in BOOKS:
        source = (ROOT / "MathBooks" / (book + ".lean")).read_text(encoding="utf-8")
        source = re.sub(r"/-[!\-].*?-/", "", source, flags=re.S)
        namespace = re.search(r"^namespace (\w+)", source, re.M).group(1)
        names.extend(namespace + "." + name
                     for name in re.findall(r"^theorem (\w+)", source, re.M))
    commands = "\n".join("import MathBooks." + book for book in BOOKS)
    commands += "\n" + "\n".join("#print axioms " + name for name in names) + "\n"
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", prefix="Audit_",
                                     dir=ROOT, encoding="utf-8") as file:
        file.write(commands)
        file.flush()
        result = subprocess.run(["lake", "env", "lean", file.name], cwd=ROOT,
                                text=True, capture_output=True, check=True)
    records = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                         result.stdout, re.M)
    if {name for name, _ in records} != set(names):
        raise SystemExit("Incomplete axiom report")
    for name, axioms in records:
        unexpected = set(filter(None, (a.strip() for a in axioms.split(",")))) - ALLOWED
        if unexpected:
            raise SystemExit(f"{name}: unexpected axioms {sorted(unexpected)}")
    print(f"Checked {len(records)} theorems with only standard Lean axioms.")

if __name__ == "__main__":
    main()
