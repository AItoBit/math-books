"""Produce a complete code listing and a numbered cross-reference for Linear Systems."""
import csv
from collections import Counter
from html import escape
from pathlib import Path
import re
from xml.etree import ElementTree as ET
from zipfile import ZipFile

from algebra_study import sections, prose, write_epub, font_cmap
from linear_systems_print import print_book

TITLE = "Linear Systems in Lean"
SOURCE = "https://georgejpappas.org/book/Pappas-LinearSystemsTheory-2027.pdf"
GITHUB = "https://github.com/AItoBit/math-books/blob/main/MathBooks/LinearSystems.lean"
BASE = "LinearSystems"
STYLE = """
*{box-sizing:border-box}
body{margin:0;color:#182f39;background:#fffefa;font:1.13rem/1.65 Georgia,serif}
main{width:min(70rem,94%);margin:2rem auto 6rem}
header{background:#102e3d;color:#fffefa;padding:2rem max(4%,calc((100% - 70rem)/2))}
h1,h2{font-weight:500;line-height:1.17}
h1{font-size:clamp(2rem,6vw,4.1rem);margin:.55em 0}
h2{font-size:1.9rem;margin:2.1em 0 .6em;color:#134e52}
p{max-width:72ch}
a{color:#09655c;text-underline-offset:.2em}
header a{color:#bdebe1}header p{max-width:66ch}
nav,small,summary,.tag,th,td,label,input,select{font:500 .94rem/1.6 system-ui,sans-serif}
nav{display:flex;flex-wrap:wrap;gap:.65rem 1.5rem}
.tag{color:#f6cb90;font-size:.81rem;letter-spacing:.13em;text-transform:uppercase}
details{border-block-end:1px solid #c8d8d6;padding:.8rem 0}
summary{cursor:pointer;color:#115e58;font-weight:600}
pre{font: .91rem/1.6 "DejaVu Sans Mono",monospace;overflow:auto;background:#edf4f3;
 padding:1.1rem;border-left:3px solid #298077;tab-size:2}
code{font-family:"DejaVu Sans Mono",monospace}
ol{columns:2;column-gap:3rem;padding-left:1.6rem}
li{break-inside:avoid;margin-bottom:.3rem}
table{width:100%;border-collapse:collapse}
th,td{text-align:left;padding:.6rem;vertical-align:top;border-bottom:1px solid #d3dedc}
td a{display:inline-block;margin-right:1em;overflow-wrap:anywhere;max-width:100%}
th{background:#e2eeeb}tr[data-status=solution] td:nth-child(3){color:#065943;font-weight:700}
.scroll{overflow:auto;max-height:34rem}
input,select{padding:.35rem .5rem;margin:.5rem .3rem .6rem 0;max-width:100%}
section{scroll-margin:1rem}
:target{outline:2px solid #ae671e;outline-offset:4px}
@media(max-width:650px){ol{columns:1}body{font-size:1.04rem}pre{font-size:.82rem}}
"""
FILTER = """
const query=document.getElementById('find'),sel=document.getElementById('status');
function narrow(){
  const q=query.value.toLowerCase().trim();
  let n=0;
  document.querySelectorAll('tbody tr').forEach(row=>{
    row.hidden=!!((sel.value && sel.value!==row.dataset.status) ||
        (q && !row.textContent.toLowerCase().includes(q)));
    if(!row.hidden)n++;
  });
  document.getElementById('count').textContent=n+' matches';
}
query.oninput=sel.onchange=narrow;
narrow();
"""


def read_index(root, source, out):
    base = root / "editions/linear-systems"
    pages, rows = [], []
    for name, result in (("pages.csv", pages), ("targets.csv", rows)):
        data = (base / name).read_text(encoding="utf-8")
        (out / name).write_text(data, encoding="utf-8")
        result.extend(csv.DictReader(data.splitlines()))
    if [int(p["pdf"]) for p in pages] != list(range(1, 704)):
        raise ValueError("Missing or repeated source page")
    if len(set((row["kind"], row["number"]) for row in rows)) != len(rows):
        raise ValueError("Repeated target")
    found = {m[1]: source.count("\n", 0, m.start()) + 1
             for m in re.finditer(r"^(?:theorem|lemma) (\w+)", source, re.M)}
    used = set()
    counts = Counter()
    table = []
    for row in rows:
        number = row["number"]
        p = int(row["pdf"])
        kind = row["kind"]
        names = row["declarations"].split()
        status = row["status"]
        if not 1 <= p <= len(pages) or pages[p-1]["chapter"] != number.split(".")[0]:
            raise ValueError(f"Incorrect location for {kind} {number}")
        if (status == "pending") != (not names):
            raise ValueError(f"Missing evidence for {kind} {number}")
        if kind == "Exercise":
            counts[status] += 1
        used.update(names)
        links = "".join(f'<a href="{GITHUB}#L{found[n]}">{escape(n)}</a>' for n in names)
        table.append(f'<tr data-status="{status}"><td>{kind} {number}</td>'
                     f'<td><a href="{SOURCE}#page={p}">{p}</a></td>'
                     f'<td>{status}</td><td>{links}</td></tr>')
    if sum(counts.values()) != 426 or set(found) != used:
        raise ValueError(f"Check exercise count and theorem coverage {set(found) ^ used}")
    return counts, len(found), "\n".join(table)


def stage(root: Path, out: Path) -> None:
    target = out / "read/linear-systems"
    target.mkdir(parents=True, exist_ok=True)
    source = (root / "MathBooks" / (BASE + ".lean")).read_text(encoding="utf-8")
    (target / (BASE + ".lean")).write_text(source, encoding="utf-8")
    counts, results, table = read_index(root, source, target)
    parts = sections(source)
    imports = "\n".join(re.findall(r"^import .*$", source, re.M))
    parts[0][1] = imports + "\n\n" + parts[0][1]
    expected = [l.strip() for l in re.sub(r"/-!.*?-/", "", source, flags=re.S).splitlines()
                if l.strip()]
    if expected != [l.strip() for _, c in parts for l in c.splitlines() if l.strip()]:
        raise ValueError("The study reader would omit source lines")
    print_book(target / (BASE + ".pdf"), parts, font_cmap)
    epub = target / (BASE + ".epub")
    scratch = epub.with_suffix(".draft")
    write_epub(scratch, TITLE, parts, BASE)
    with ZipFile(scratch) as src, ZipFile(epub, "w") as dst:
        for item in src.infolist():
            data = src.read(item)
            if item.filename.endswith(".opf"):
                data = data.replace(b"2026-12-31T00:00:00Z", b"2027-01-02T00:00:00Z")
            dst.writestr(item, data)
    scratch.unlink()
    with ZipFile(epub) as book:
        if book.testzip() or book.namelist()[0] != "mimetype":
            raise ValueError("Broken EPUB")
        code = []
        for f in book.namelist():
            if f.endswith((".opf", ".xhtml", ".xml")):
                tree = ET.fromstring(book.read(f))
                for block in tree.findall(".//{*}code"):
                    code.extend(l.strip() for l in (block.text or "").splitlines() if l.strip())
        if code != expected:
            raise ValueError("Some Lean lines did not reach the EPUB")
    nav = []
    body = []
    for i, (p, c) in enumerate(parts):
        if p.startswith("# "):
            p = p.split("\n", 1)[1]
        elif p.startswith("## "):
            name = escape(p.splitlines()[0][3:])
            nav.append(f'<li><a href="#unit-{i}">{name}</a></li>')
        block = f'<pre><code>{escape(c)}</code></pre>' if c else ""
        body.append(f'<section id="unit-{i}">{prose(p)}{block}</section>')
    page = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{TITLE}</title><style>{STYLE}</style></head>
<body><header><nav><a href="../">Library</a><a href="#contents">Contents</a>
<a href="#index">Exercise and theorem index</a></nav>
<p class="tag">AItoBit Mathematics &nbsp; / &nbsp; Graduate study companion</p>
<h1>{TITLE}</h1>
<p>What can an experiment tell us about the hidden state of a system?
Follow the question from subspaces to a noisy sensor, with the Lean proof beside each argument.</p>
<nav><a href="../../MathBooks/{BASE}/">Verso</a>
<a href="{BASE}.pdf">PDF</a><a href="{BASE}.epub">EPUB</a>
<a href="{BASE}.lean">Lean source</a><a href="{SOURCE}">Pappas, original PDF</a></nav>
</header><main><h2 id="contents">Reading guide</h2>
<p>Partial edition with {results} named Lean results. Of 426 end-of-chapter exercises,
{counts['solution']} have worked solutions here, {counts['partial']} have partial solutions
and {counts['pending']} remain pending. A theorem count includes supporting steps.</p>
<ol>{''.join(nav)}</ol>
<h2 id="index">Find a numbered item</h2>
<p>Numbers refer to George J. Pappas, <i>Linear Systems Theory</i> (Pella Press, 2027).
Each page link opens the original PDF. The companion contains independent work.
The original carries a <a href="https://creativecommons.org/licenses/by-nc-nd/4.0/">CC BY-NC-ND 4.0</a> license.</p>
<p>The index locates numbered headings automatically. A linked result has a corresponding
argument. Partial entries cover only some claims. A pending entry may use a definition
available in Mathlib without a separate treatment here. Indexing a page does not certify it.</p>
<nav><a href="targets.csv">All numbered items (CSV)</a>
<a href="pages.csv">Page map (CSV)</a></nav>
<label>Look up <input type="search" id="find" placeholder="Exercise 8.2"></label>
<label>Coverage <select id="status"><option value="">All items</option>
<option value="solution">Solutions</option><option value="partial">Partial</option>
<option value="linked">Linked results</option><option value="pending">Pending</option>
</select></label> <small id="count" aria-live="polite"></small>
<div class="scroll"><table><thead><tr><th>Reference</th><th>PDF page</th>
<th>Coverage</th><th>Lean declarations</th></tr></thead><tbody>{table}</tbody></table></div>
{''.join(body)}<p><a href="#contents">Return to contents</a></p></main>
<script>{FILTER}</script></body></html>"""
    (target / "index.html").write_text(page, encoding="utf-8")
    print(f"Linear Systems: {results} results, {len(expected)} code lines, {dict(counts)}")


if __name__ == "__main__":
    stage(Path(__file__).resolve().parents[1], Path(".lake/linear-systems-preview"))
