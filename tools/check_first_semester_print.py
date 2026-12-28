"""Compare the three printed books with a completed Verso build. Requires PyMuPDF."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import unicodedata

import pymupdf

ROOT = Path(__file__).resolve().parents[1]
SEMESTER = ROOT / "Year 1" / "Semester 1"
PDFS = {
    "LinearAlgebra": "Linear_Algebra.pdf",
    "Discrete": "Discrete_Mathematics_with_Lean_4.pdf",
    "Statistics": "Statistics_with_Lean_4.pdf",
}


def compact(text):
    """Ignore typesetting spaces, discretionary hyphens and font compatibility forms."""
    return "".join(unicodedata.normalize("NFKC", text).replace("\u00ad", "").split())


def proofs(source):
    # These literate sources start commands in column zero. Keep continuation
    # lines and tactic blocks, including multiline declarations with blank lines.
    lines = source.splitlines()
    for i, line in enumerate(lines):
        match = re.match(r"^theorem\s+([\w']+)", line)
        if not match:
            continue
        stop = i + 1
        while stop < len(lines):
            part = lines[stop]
            if part.strip() and not part.startswith((" ", "\t", "|", "--")):
                break
            stop += 1
        yield i + 1, (match[1], compact("\n".join(lines[i:stop])))


def check_book(site, module, filename):
    report = site / "verification" / module / "verification.json"
    rows = json.loads(report.read_text(encoding="utf-8"))["declarations"]
    source = (ROOT / "MathBooks" / f"{module}.lean").read_text(encoding="utf-8")
    blocks = dict(proofs(source))
    pdf = SEMESTER / filename
    if pdf.read_bytes() != (site / "books" / f"{module}.pdf").read_bytes():
        raise ValueError(f"{filename} differs from the staged PDF")
    with pymupdf.open(pdf) as doc:
        pages = {p.number + 1: compact(p.get_text()) for p in doc}
    for name, row in rows.items():
        number, where = row["line"], row["page"]
        item = blocks.pop(number, None)
        if not item or item[0] != name.split(".")[-1]:
            raise ValueError(f"Check source line {number} for {name}")
        if item[1] not in pages.get(where, ""):
            raise ValueError(f"Missing or changed listing for {name} on page {where}")
    if blocks:
        raise ValueError(f"{module} has unindexed theorem lines {sorted(blocks)}")
    exercises = [r for r in rows.values()
                 if r.get("role", r.get("kind")) == "Exercise" and not r.get("auxiliary")]
    if module == "Statistics":
        expected = Counter((r["number"], str(r["page"])) for r in exercises)
        with pymupdf.open(SEMESTER / "Statistics_Practice.pdf") as book:
            actual = Counter(pair for p in book for pair in
                             re.findall(r"(\d+\.\d+)\s+p\.\s*(\d+)", p.get_text()))
        if expected != actual:
            raise ValueError(f"Practice references missing {expected - actual}, extra {actual - expected}")
    print(f"{module}  {len(pages)} pages, {len(rows)} listings, {len(exercises)} exercises")
    return len(rows), len(exercises)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", nargs="?", type=Path, default=ROOT / ".lake/build/literate-html",
                        help="Verso output or unpacked math-books-verso artifact")
    args = parser.parse_args()
    results = [check_book(args.site, name, pdf) for name, pdf in PDFS.items()]
    total, exercises = map(sum, zip(*results))
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    for phrase in (f"{total:,} named Lean proofs", f"{exercises:,} solved exercises"):
        if phrase not in readme:
            raise ValueError(f"Update the README total to {phrase}")
    print(f"Matched {total:,} listings and {exercises:,} solved exercises")


if __name__ == "__main__":
    main()
