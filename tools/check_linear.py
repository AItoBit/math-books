"""Audit the compiled first-semester book and check its print and reader maps."""
import argparse
import json
import re
import subprocess

from year4 import ROOT, check as check_declarations, chapters, DECL, digest, source

MODULE = "LinearAlgebra"
SOURCE = source(MODULE)
DIR = ROOT / "Year 1/Semester 1/linear-algebra"
PDF = DIR.parent / "Linear_Algebra.pdf"
AUDIT = DIR / "verification.json"
EDITION = json.loads((DIR / "edition.json").read_text(encoding="utf-8"))
COUNT = 120


def dependencies():
    return re.findall(r"^public import (Mathlib[\w.]*)", SOURCE.read_text(encoding="utf-8"), re.M)


def check(update=False):
    src = SOURCE.read_text(encoding="utf-8")
    page_refs = list(map(int, re.findall(r"\(books/LinearAlgebra\.pdf#page=(\d+)\)", src)))
    if page_refs != [1, *EDITION["chapters"], EDITION["verification"]]:
        raise ValueError("Check print links against the edition map")
    if len(EDITION["chapters"]) != COUNT or len(EDITION["solutions"]) != COUNT:
        raise ValueError("Missing chapters or solutions")
    if len(re.findall(r"^### Workshop \d+ ", src, re.M)) != EDITION["workshops"]:
        raise ValueError("Check workshop count")
    code = re.sub(r"/-.*?-/|--[^\n]*", lambda m: "\n" * m[0].count("\n"), src, flags=re.S)
    lines = {m[2]: code.count("\n", 0, m.start()) + 1 for m in DECL.finditer(code)}
    if lines.keys() != EDITION["declarations"].keys():
        raise ValueError("The PDF proof index and Lean source disagree")
    by_name = {}
    exercises = 0
    for n, title, section in chapters(MODULE, COUNT):
        if not all(label in section for label in ["Prerequisites.", "Example.", "Theorem.", "Proof.", "Scope."]):
            raise ValueError(f"Incomplete chapter {n}")
        problems = re.split(r"^Exercise\. ", section, flags=re.M)[1:]
        if len(problems) < 4:
            raise ValueError(f"Too few problems in {title}")
        for problem in problems:
            if not re.match(r".*?^Hint\. .*?^Solution\. .*?^-/\s+theorem ", problem, re.S | re.M):
                raise ValueError(f"Missing hint, solution or Lean proof in {title}")
        exercises += len(problems)
        for _, name in DECL.findall(re.sub(r"/-.*?-/|--[^\n]*", "", "/-!"+section, flags=re.S)):
            by_name[name] = dict(chapter=n, line=lines[name], page=EDITION["declarations"][name])
    if exercises != EDITION["exercises"]:
        raise ValueError("Check exercise count")
    results = check_declarations(MODULE, COUNT)
    for name, axioms in results.items():
        by_name[name]["axioms"] = axioms
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    report = dict(toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                  revisions={p["name"]: p["rev"] for p in manifest["packages"]
                             if p["name"] in ("mathlib", "verso")},
                  sha256={path.name: digest(path) for path in (SOURCE, PDF, DIR / "edition.json")},
                  declarations=by_name)
    if update:
        AUDIT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    elif report != json.loads(AUDIT.read_text(encoding="utf-8")):
        raise ValueError("Run python tools/check_linear.py --update after rebuilding the edition")
    return report


def check_downloads(out):
    """Check all chapter files under distinct namespaces in one Lean process."""
    folder = out / "read/linear-algebra"
    files = [(folder / str(n) / "Chapter.lean").read_text(encoding="utf-8")
             for n in range(1, COUNT + 1)]
    header = SOURCE.read_text(encoding="utf-8").split("noncomputable section", 1)[0]
    if not all(file.startswith(header) for file in files):
        raise ValueError("Check chapter imports")
    # Keep the shared import header once. Each chapter opens and closes its
    # own namespace and sections, without importing MathBooks.LinearAlgebra.
    target = ROOT / ".lake/build/LinearAlgebraChapters.lean"
    target.write_text(header + "\n".join(f[len(header):] for f in files), encoding="utf-8")
    subprocess.run(["lake", "env", "lean", str(target)], cwd=ROOT, check=True)
    print(f"Checked {COUNT} downloadable Linear Algebra chapters.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="Replace the tracked verification report")
    check(parser.parse_args().update)
