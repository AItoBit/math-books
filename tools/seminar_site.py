"""Cross-link the seminar's reader, print edition and Lean dependency report."""

from html import escape
import json
from pathlib import Path
import re
import shutil
import xml.etree.ElementTree as ET

import year4

MODULE = "TopologySeminar"


def stage(out: Path, chapters: list[str]) -> list[str]:
    book = json.loads((year4.SEMESTER / "edition.json").read_text())[MODULE]
    report = json.loads((out / "year4-axioms.json").read_text())[MODULE]
    source = year4.source(MODULE)
    dest = out / "verification" / MODULE
    dest.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(source, dest / source.name)

    result = []
    toc = []
    names = []
    rows = []
    text = source.read_text(encoding="utf-8")
    headings = list(year4.HEADER.finditer(text))
    for i, (heading, fragment, page) in enumerate(
            zip(headings, chapters, book["chapters"], strict=True), 1):
        figure = year4.SEMESTER / "figures" / f"{MODULE}-{i}.svg"
        caption = ET.parse(figure).findtext("{http://www.w3.org/2000/svg}title")
        if not caption:
            raise ValueError(f"Missing caption for {figure}")
        shutil.copyfile(figure, out / "books" / figure.name)
        art = (f'<figure><img src="books/{figure.name}" alt="{escape(caption)}">'
               f'<figcaption>{escape(caption)}</figcaption></figure>')
        # Keep the reading introduction and the chapter PDF link ahead of the diagram.
        first = fragment.find('<p class="')
        if first < 0:
            raise ValueError(f"Missing chapter labels in {MODULE} {i}")
        result.append(fragment[:first] + art + fragment[first:])
        title = escape(heading[2])
        toc.append(f'<a href="#chapter-{i}">{i}. {title}</a>')
        rows.append(f'<h2 id="chapter-{i}">{i}. {title}</h2>'
                    f'<p><a href="../../read/topology-seminar/{i}/">Read the chapter</a> · '
                    f'<a href="../../books/{MODULE}.pdf#page={page}">PDF page {page}</a></p>'
                    '<table><thead><tr><th>Kind</th><th>Lean declaration</th>'
                    '<th>Transitive axioms</th></tr></thead><tbody>')
        stop = headings[i].start() if i < len(headings) else len(text)
        for decl in year4.DECL.finditer(text, heading.end(), stop):
            kind, name = decl.groups()
            line = text.count("\n", 0, decl.start()) + 1
            url = f"https://github.com/AItoBit/math-books/blob/main/MathBooks/{MODULE}.lean#L{line}"
            deps = ", ".join(report[name]) or "None"
            names.append(name)
            rows.append(f'<tr><td>{kind}</td><td><a href="{url}"><code>{escape(name)}</code>'
                        f'</a></td><td>{escape(deps)}</td></tr>')
        rows.append("</tbody></table>")
    if names != list(report):
        raise ValueError("Seminar proof index and Lean report disagree")
    html = f"""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Algebraic Topology · Proof index</title>
<style>
body{{font:1rem/1.55 system-ui;color:#162f43;max-width:62rem;margin:3rem auto;padding:0 1rem}}
h1,h2{{font-family:Georgia,serif;line-height:1.2}}h2{{margin:2.5rem 0 0}}
a{{color:#00665e;text-underline-offset:.2em}}nav a{{display:block}}
table{{width:100%;border-collapse:collapse;overflow-wrap:anywhere}}
td,th{{text-align:left;border-bottom:1px solid #c8d9dc;padding:.6rem .4rem;vertical-align:top}}
th{{background:#edf5f5}}code{{font-size:.92em}}tr:target{{background:#faeee1}}
@media(max-width:40rem){{body{{margin:1rem auto}}table{{font-size:.85rem}}}}
</style>
<main><a href="../../read/topology-seminar/">← Back to the seminar</a>
<h1>Algebraic Topology · Proof index</h1>
<p>Lean checks {len(names)} declarations in this edition. Each name opens the source.
Definitions supply constructions. Theorems prove propositions.
The last column reports the axioms used through all dependencies.</p>
<p><a href="{MODULE}.lean" download>Download the manuscript</a> ·
<a href="../../year4-axioms.json">Axiom report</a> ·
<a href="../../books/{MODULE}.pdf#page={book["verification"]}">Print index</a></p>
<nav>{''.join(toc)}</nav>
{''.join(rows)}</main></html>"""
    (dest / "index.html").write_text(html, encoding="utf-8")
    return result
