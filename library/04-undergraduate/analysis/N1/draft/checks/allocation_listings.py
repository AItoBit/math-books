"""Render the allocation chapter with complete declaration bodies from the Lean source."""

import csv
from pathlib import Path
import re


DRAFT = Path(__file__).resolve().parents[1]
CHAPTER = DRAFT / "chapters/quadrature-allocation.md"


def main() -> None:
    source = (DRAFT.parents[4] / "MathBooks/Studies/CalculusQuadrature.lean").read_text()
    chapter = CHAPTER.read_text()
    with (DRAFT / "quadrature-allocation.tsv").open() as registry:
        for row in csv.DictReader(registry, delimiter="\t"):
            ident = row["obligation"]
            name = row["declaration"].rsplit(".", 1)[-1]
            declaration = re.search(
                rf"^(?:noncomputable )?(?:def|theorem) {name}\b[\s\S]+?(?=\n\n\S|\Z)",
                source, re.MULTILINE,
            )
            if declaration is None or f"#print axioms {name}\n" not in source:
                raise ValueError(f"{ident} lacks a source declaration or an axiom query")
            if row["kind"] == "exercise and solution":
                marker = rf"^\[Exercise {ident}\]\(#[^)]+\)\."
            else:
                marker = rf"^\*\*{ident}(?: ·|\.)"
            paragraph = re.search(rf"{marker}[\s\S]+?(?=\n\n|\Z)", chapter, re.MULTILINE)
            if paragraph is None:
                raise ValueError(f"{ident} lacks a result paragraph or a complete solution")
            listing = f"\n\n**Lean 4 — {ident}**\n\n```lean\n{declaration[0].rstrip()}\n```"
            chapter = chapter[:paragraph.end()] + listing + chapter[paragraph.end():]
    print(chapter, end="")


if __name__ == "__main__":
    main()
