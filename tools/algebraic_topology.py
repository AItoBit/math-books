"""Bind the print and study editions to the checked Algebraic Topology module."""

import base64
import csv
from html import escape
from io import StringIO
import json
from pathlib import Path
import re
import shutil
from zipfile import ZipFile

import year4

MODULE = "AlgebraicTopology"
PROJECT = "AlgebraicTopology_Project.zip"
PREFIX = f"MathBooks.{MODULE}."
SITE = "https://github.com/AItoBit/math-books/blob/main/MathBooks/AlgebraicTopology.lean"
ROUTE = Path(__file__).parent / "print-map" / "AlgebraicTopology.json"


def dependencies():
    return re.findall(r"^(?:public )?import (Mathlib[\w.]*)", year4.source(MODULE).read_text(encoding="utf-8"), re.M)


def check():
    route = json.loads(ROUTE.read_text(encoding="utf-8"))
    src = year4.source(MODULE)
    pdf = year4.SEMESTER / "AlgebraicTopology_Lean4.pdf"
    if year4.digest(src) != route["source"] or year4.digest(pdf) != route["pdf"]:
        raise ValueError("Check the updated Algebraic Topology source and PDF")
    source = src.read_text(encoding="utf-8")
    lines = source.splitlines()
    with ZipFile(year4.SEMESTER / PROJECT) as bundle:
        def read(name):
            return bundle.read(f"{MODULE}/{name}").decode("utf-8-sig")

        if read(MODULE + ".lean") != source:
            raise ValueError("The study package and live module differ")
        study = read(MODULE + "_Study.html").split("const chapters=", 1)[1]
        chapters, end = json.JSONDecoder().raw_decode(study)
        embedded, _ = json.JSONDecoder().raw_decode(study[end:].split(", source=", 1)[1])
        if embedded != source or [c["pg"] for c in chapters] != route["chapters"]:
            raise ValueError("Outdated offline source or chapter map")
        # Reuse the print captions. The EPUB renderer reads inline TeX and
        # would otherwise repeat both the MathML text and its annotation.
        for chapter, raw in zip(chapters, json.loads(read("captions.json")), strict=True):
            chapter["print_caption"] = re.sub(
                r"\$([^$]+)\$", r'<code class="math inline">\1</code>', escape(raw))
        rows = list(csv.DictReader(StringIO(read("verification/register.csv"))))
    items = [b for c in chapters for b in c["items"]]
    declarations = re.findall(r"^(?:theorem|lemma) (\w+)", source, re.M)
    if len(rows) != 194 or [b["name"] for b in items] != declarations:
        raise ValueError("Numbered result list differs from the source")
    if len(items) != len(rows) or [c["i"] for c in chapters] != list(range(1, 25)):
        raise ValueError("Incomplete course")
    if [int(n) for n in re.findall(r"^\[(?:Open page|Page) (\d+)\]", source, re.M)] != list(range(8, 226)):
        raise ValueError("Incorrect sequence of page references")
    for item, row in zip(items, rows):
        start, stop = int(row["Block starts"]), int(row["Block ends"])
        block = "\n".join(lines[start-1:stop])
        if (block != item["code"] or row["Declaration"] != PREFIX + item["name"]
                or str(item["pg"]) != row["Page"] or item["title"] != row["Heading"]
                or item["kind"] != row["Category"] or not item["proof"]
                or (item["kind"] in {"Exercise", "Workshop"} and not item["hint"])):
            raise ValueError(f"Stale study entry at {item['name']}")
    return rows, chapters


def publish(out, axioms):
    rows, chapters = check()
    target = out / "verification" / MODULE
    target.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(year4.SEMESTER / PROJECT, target / PROJECT)
    (target / "axioms.json").write_text(json.dumps(axioms, indent=2) + "\n", encoding="utf-8")
    result = ['''<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Algebraic Topology · Proof index</title>
<style>body{font:1rem/1.6 system-ui;color:#172e42;margin:auto;padding:2rem;max-width:62rem}
a{color:#006966}article{border-top:1px solid #ccc;padding:1rem 0}p,h3{margin:.4rem 0}
h1,h2{font-family:Georgia,serif}h2{margin-top:2rem}code{overflow-wrap:anywhere}
input{padding:.75rem;width:100%;font-size:1rem;box-sizing:border-box}
@media(prefers-color-scheme:dark){body{background:#15232c;color:#eee}a{color:#8de4d5}}</style>
<main><a href="../../read/algebraic-topology/">Algebraic Topology</a>
<h1>Proof index</h1>
<p>194 numbered results in 24 chapters. Each link opens the exact source block.
The dependency list reports foundational axioms for the formal statement. The diagrams and English arguments require separate review.</p>
<p><a href="AlgebraicTopology_Project.zip">Download the project</a> ·
<a href="axioms.json">Axioms for all declarations</a> ·
<a href="../../study/AlgebraicTopology/">Study mode</a></p>
<label for="filter">Find a topic, exercise or Lean declaration</label>
<input type="search" id="filter" placeholder="e.g. winding, Workshop 8.7, liftFrom">''']
    for chapter in chapters:
        n = chapter["i"]
        result.append(f'<section id="chapter-{n}"><h2>{n}. <a href="../../read/algebraic-topology/{n}/">{escape(chapter["title"])}</a></h2>')
        for row in rows:
            if int(row["Chapter"]) != n:
                continue
            name = row["Declaration"].removeprefix(PREFIX)
            page = row["Page"]
            use = ", ".join(axioms[name]) or "None"
            result.append(f"""<article id="{name}"><h3>{row['Category']} {n}.{row['Item']} · {escape(row['Heading'])}</h3>
<a href="{SITE}#L{row['Block starts']}-L{row['Block ends']}"><code>{name}</code></a> ·
<a href="../../books/AlgebraicTopology.pdf#page={page}">PDF {page}</a> ·
<a href="../../study/AlgebraicTopology/?page={page}">Read the proof</a>
<p>Foundations · {escape(use)}</p></article>""")
        result.append("</section>")
    result.append('''</main><script>
document.querySelector("input").addEventListener("input", e => {
  const q = e.target.value.toLowerCase().trim();
  document.querySelectorAll("section").forEach(s => {
    const all = s.querySelector("h2").textContent.toLowerCase().includes(q);
    s.querySelectorAll("article").forEach(a => a.hidden = !all && !a.textContent.toLowerCase().includes(q));
    s.hidden = !s.querySelector("article:not([hidden])");
  });
});</script></html>''')
    (target / "index.html").write_text("\n".join(result), encoding="utf-8")
    # Include the vector figures both in Verso and the standalone reader.
    doc = out / "MathBooks" / MODULE / "index.html"
    text = doc.read_text(encoding="utf-8")
    # A cached Verso page may already contain the figures from a previous build.
    text = re.sub(r'<!-- at:figure -->.*?<!-- /at:figure -->', '', text, flags=re.S)
    for chapter in chapters:
        n = chapter["i"]
        href = f'study/AlgebraicTopology/?page={chapter["pg"]}'
        marker = f'href="{href}"'
        if marker not in text:
            raise ValueError(f"Missing Algebraic Topology overview {n}")
        pos = text.index("</p>", text.index(marker)) + 4
        path = f"books/AlgebraicTopology-{n}.svg"
        plot = chapter["plot"].removeprefix("data:image/svg+xml;base64,")
        (out / path).write_bytes(base64.b64decode(plot, validate=True))
        figure = (f'<!-- at:figure --><figure class="study-figure"><img src="{path}" '
                  f'alt="{escape(chapter["title"])}"><figcaption>{chapter["print_caption"]}</figcaption></figure><!-- /at:figure -->')
        text = text[:pos] + figure + text[pos:]
    doc.write_text(text, encoding="utf-8")
