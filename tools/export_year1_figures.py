"""Re-extract the original vector diagrams from the two print editions (PyMuPDF)."""
import json
from pathlib import Path
import xml.etree.ElementTree as ET

import pymupdf as pdf

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "web" / "first-year"


def export(module, file, start, stop):
    directory = OUT / module
    directory.mkdir(exist_ok=True, parents=True)
    doc = pdf.open(next((ROOT / "Year 1").glob(f"Semester */{file}")))
    captions = {}
    openers = [n for depth, _, n in doc.get_toc() if depth == 1 and start <= n <= stop]
    if len(openers) != 15:
        raise ValueError(f"{module} needs 15 opening diagrams")
    for chapter, page in enumerate(openers, 1):
        p = doc[page-1]
        blocks = p.get_text("blocks")
        if module == "Discrete":
            label = next(b for b in blocks if b[4].startswith("FIG. "))
            caption = label[4].split("\n", 1)[1]
            rect = pdf.Rect(46, 198, 566, label[1]-3)
        else:
            label = next(b for b in blocks[3:] if len(b[4]) > 30)
            caption = label[4]
            rect = pdf.Rect(36, blocks[2][3]+1, p.rect.width-36, label[1]-2)
        # PDF text extraction flattens the superscripts on these three labels.
        caption = " ".join(caption.split())
        if module == "Calculus":
            caption = (caption.replace("e−t", "e⁻ᵗ").replace("x2", "x²").replace("t2", "t²")
                       .replace("−p ", "− p ").replace("−ct", "− ct").replace("≤y", "≤ y")
                       .replace("≤x", "≤ x").replace("≤1", "≤ 1").replace("−y", "− y"))
        captions[str(chapter)] = caption
        # Keep paths and glyph outlines. Remove the surrounding paragraphs from
        # the SVG itself, so they cannot reappear in an EPUB renderer.
        p.add_redact_annot(pdf.Rect(0, 0, p.rect.width, rect.y0), fill=False)
        p.add_redact_annot(pdf.Rect(0, rect.y1, p.rect.width, p.rect.height), fill=False)
        p.apply_redactions(graphics=1)
        p.set_cropbox(rect)
        svg = p.get_svg_image()
        svg = svg.replace('>\n', '>\n<rect width="100%" height="100%" fill="white"/>\n', 1)
        ET.fromstring(svg)
        (directory/f"{chapter}.svg").write_text(svg, encoding="utf-8")
    (directory/"captions.json").write_text(
        json.dumps(captions, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    export("Calculus", "Calculus_II_Lean4.pdf", 5, 198)
    # The 15 Discrete openers come from the earlier 212-page edition.
    # Preserve them when rebuilding from the current 210-page edition.
    if len(pdf.open(next((ROOT / "Year 1").glob("Semester */Discrete_Mathematics_with_Lean_4.pdf")))) == 212:
        export("Discrete", "Discrete_Mathematics_with_Lean_4.pdf", 7, 197)
