"""Export the checked Finite Groups through Actions study book."""
from pathlib import Path
from algebra_study import sections, body_for, write_pdf, write_epub, STYLE

MODULE = "FiniteGroupsBook2026"
TITLE = "Finite Groups through Actions"


def stage(root: Path, out: Path) -> None:
    source = (root / "MathBooks" / (MODULE + ".lean")).read_text(encoding="utf-8")
    parts = sections(source)
    target = out / "read/finite-groups-2026"
    target.mkdir(parents=True, exist_ok=True)
    (target / (MODULE + ".lean")).write_text(source, encoding="utf-8")
    write_pdf(target / (MODULE + ".pdf"), TITLE, parts)
    write_epub(target / (MODULE + ".epub"), TITLE, parts, MODULE)
    links = (f'<p><a href="../../MathBooks/{MODULE}/">Verso</a> · '
             f'<a href="{MODULE}.pdf">PDF</a> · <a href="{MODULE}.epub">EPUB</a> · '
             f'<a href="{MODULE}.lean">Lean source</a></p>')
    page = ('<!doctype html><html lang="en"><meta charset="utf-8"><style>'
            + STYLE + '</style><body>' + links + body_for(parts) + '</body></html>')
    (target / "index.html").write_text(page, encoding="utf-8")
