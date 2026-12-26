"""Expose the separate Lean 4.28 books without mixing their imports into 4.36."""

from hashlib import sha256
from html import escape
from pathlib import Path
import re
from zipfile import ZipFile

SEMESTER = Path(__file__).resolve().parents[1] / "Year 4" / "Semester 2"
ARCHIVES = {
    "AlgebraicTopology": ("Algebraic Topology · extended edition", 23,
                          "0931137c56ca95550cb91b589b8afa1b4e8c19568459a633627ee9a26027673e"),
    "FunctionalAnalysis": ("Functional Analysis", 16,
                           "f1aed39b92c18108cee1182f423211690abac3168bb51d3cc703e171f4590498"),
    "NonlinearDynamics": ("Nonlinear Dynamics and Chaos", 15,
                          "4a0b7e5c521c1ac1897d672bdf20ffc10608b3a98401bcbb165672e47f3ff344"),
    "SamplingTechniques": ("Sampling Techniques", 12,
                           "f0583b3d4c0288e5a97ab7507750f26666aac304fde70aef1e2ab42df5a53bb6"),
}


def read(module):
    archive = SEMESTER / f"{module}_Project.zip"
    if sha256(archive.read_bytes()).hexdigest() != ARCHIVES[module][2]:
        raise ValueError(f"Review the new reader before publishing {archive}")
    with ZipFile(archive) as z:
        lean = z.read(f"{module}/{module}.lean").decode("utf-8-sig")
        html = z.read(f"{module}/{module}_Study.html").decode("utf-8")
    headings = [(i, s) for i, s in enumerate(lean.splitlines(), 1) if re.match(r"^## \d+\. ", s)]
    if len(headings) != ARCHIVES[module][1] or html.count("present(8,false);") != 1:
        raise ValueError(f"Unexpected chapter or reader structure in {module}")
    return lean, html, headings


def stage(out):
    for module, (title, _, _) in ARCHIVES.items():
        lean, html, _ = read(module)
        target = out / "Study" / module
        target.mkdir(parents=True, exist_ok=True)
        html = html.replace("present(8,false);", """
const chapterNumber = Number(new URLSearchParams(location.search).get('chapter'));
const selected = chapters.find(c => c.i === chapterNumber);
present(selected ? selected.pg : chapters[0].pg, false);
""")
        (target / "index.html").write_text(html, encoding="utf-8")
        (target / f"{module}.lean").write_text(lean, encoding="utf-8")
        lines = "\n".join(f'<span id="L{i}">{escape(s)}</span>' for i, s in enumerate(lean.splitlines(), 1))
        src = f"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{escape(title)} · Lean source</title>
<style>body{{margin:2rem;color:#162f43}}a{{color:#006d68}}pre{{line-height:1.55}}
:target{{background:#ffe5a0}}span{{scroll-margin:1.5rem}}</style>
<h1>{escape(title)}</h1><a href="./">Study edition</a> ·
<a href="{module}.lean" download>Download the Lean source</a><pre>{lines}</pre></html>"""
        (target / "source.html").write_text(src, encoding="utf-8")
