"""Audit the new edition declarations after the Lake build."""
from pathlib import Path
import argparse
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CODES = (1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--direct", action="store_true", help="use lean from PATH")
    args = parser.parse_args()
    lines = []
    names = []
    for n in CODES:
        path = ROOT / "MathBooks" / "Editions2026" / f"F{n}.lean"
        source = path.read_text(encoding="utf-8")
        body = re.sub(r"/-!.*?-/", "", source, flags=re.S)
        if re.search(r"^\s*(sorry|admit|axiom|unsafe)\b|:=\s*(sorry|admit)\b", body, re.M):
            raise ValueError(f"Untrusted declaration in {path}")
        lines.append(f"import MathBooks.Editions2026.F{n}")
        names.extend(f"EditionF{n}.{name}" for name in
                     re.findall(r"^theorem\s+([A-Za-z0-9_]+)", body, re.M))
    lines.extend(f"#print axioms {name}" for name in names)
    with tempfile.TemporaryDirectory() as tmp:
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("\n".join(lines) + "\n", encoding="utf-8")
        command = ["lean"] if args.direct else ["lake", "env", "lean"]
        result = subprocess.run(command + [str(audit)], cwd=ROOT, text=True,
                                capture_output=True, check=True)
    found = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                       result.stdout)
    if len(found) != len(names):
        raise ValueError(f"Expected {len(names)} reports, got {len(found)}")
    for name, axioms in found:
        unexpected = {a.strip() for a in axioms.split(",") if a.strip()} - ALLOWED
        if unexpected:
            raise ValueError(f"{name}: unexpected axioms {unexpected}")
    print(f"Checked {len(found)} declarations in {len(CODES)} editions")


if __name__ == "__main__":
    main()
