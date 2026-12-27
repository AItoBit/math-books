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
    counts = dict.fromkeys(["Theorem", "Lemma", "Example", "Exercise"], 0)
    item = re.compile(r"^(Theorem|Lemma|Example|Exercise)\. ", re.M)
    for n, title, section in chapters(MODULE, COUNT):
        if not all(label in section for label in ["Prerequisites.", "Example.", "Theorem.", "Scope."]):
            raise ValueError(f"Incomplete chapter {n}")
        starts = list(item.finditer(section))
        if sum(m[1] == "Exercise" for m in starts) < 4:
            raise ValueError(f"Too few problems in {title}")
        for i, match in enumerate(starts):
            role = match[1]
            counts[role] += 1
            stop = starts[i + 1].start() if i + 1 < len(starts) else len(section)
            fragment = section[match.end():stop]
            if role in {"Lemma", "Theorem"} and not re.search(r"^Proof\. ", fragment, re.M):
                raise ValueError(f"Missing English proof in {title}")
            if role == "Exercise" and not re.search(r"^Hint\. .*?^Solution\. ", fragment, re.M | re.S):
                raise ValueError(f"Missing hint or solution in {title}")
            proofs = DECL.findall(re.sub(r"/-.*?-/|--[^\n]*", "", "/-!"+fragment, flags=re.S))
            if not proofs:
                raise ValueError(f"Missing Lean proof for {role} in {title}")
            for _, name in proofs:
                by_name[name] = dict(chapter=n, role=role, line=lines[name],
                                     page=EDITION["declarations"][name])
    if counts["Exercise"] != EDITION["exercises"] or by_name.keys() != lines.keys():
        raise ValueError("Check exercises and proof locations")
    results = check_declarations(MODULE, COUNT)
    for name, axioms in results.items():
        by_name[name]["axioms"] = axioms
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    report = dict(toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                  revisions={p["name"]: p["rev"] for p in manifest["packages"]
                             if p["name"] in ("mathlib", "verso")},
                  sha256={path.name: digest(path) for path in (SOURCE, PDF, DIR / "edition.json")},
                  items=counts, declarations=by_name)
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
