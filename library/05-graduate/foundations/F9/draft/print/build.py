"""Typeset the F9 working edition from the literate Lean module."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
from html import escape
from xml.etree import ElementTree as ET
import csv
import json
import os
import re
import subprocess
import tempfile
import zipfile


DRAFT = Path(__file__).resolve().parents[1]
ROOT = DRAFT.parents[4]
OUT = ROOT / "curriculum/05-graduate/F9-forcing"
MODULE = ROOT / "MathBooks/Forcing.lean"
SOURCE = MODULE.read_text(encoding="utf-8")
AUDIT = DRAFT / "proofs/Audit.lean"
BOOK = "Forcing"
SUBTITLE = "Names, generic filters and relative consistency"
PATTERN = r"^(?:noncomputable )?(abbrev|def|inductive|theorem) (\w+)"


def sections():
    chapter = ""
    for doc, code in re.findall(r"/-!\n(.*?)\n-/\n(.*?)(?=/-!|end MathBooks.Forcing)", SOURCE, re.S):
        head, text = doc.split("### ", 1)
        if "## " in head:
            chapter = head.split("## ")[1].strip()
        heading, prose = text.split("\n\n", 1)
        number, title = heading.split("  ", 1)
        declarations = re.findall(PATTERN, code, re.M)
        yield dict(number=number, title=title, chapter=chapter,
                   paragraphs=[p.replace("\n", " ") for p in prose.strip().split("\n\n")],
                   code=code.strip(), names=[name for _, name in declarations])


def marked(s):
    s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", escape(s))
    s = re.sub(r"\*(.+?)\*", r"<i>\1</i>", s)
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", s)


def markup(items):
    body, toc = [], []
    previous = ""
    for row in items:
        num = row["number"]
        label = f"{num}  {row['title']}"
        if row["chapter"] != previous:
            previous = row["chapter"]
            body.append(f"<h2>{escape(previous)}</h2>")
            toc.append(f"<strong>{escape(previous)}</strong>")
        body.append(f'<section id="s{num}"><h3>{escape(label)}</h3>')
        toc.append(f'<a href="#s{num}">{escape(label)}</a>')
        for para in row["paragraphs"]:
            text = re.sub(r"Section (\d+\.\d+[a-z]?)",
                          r'<a href="#s\1">Section \1</a>', marked(para))
            anchor = ""
            if para.startswith("**Problem.**"):
                text += f' <a href="#solution-{num}">See solution</a>'
            if para.startswith("**Solution.**"):
                anchor = f' id="solution-{num}"'
            body.append(f"<div{anchor}><p>{text}</p></div>" if anchor else f"<p>{text}</p>")
        if num == "6.26":
            body.append("""<figure><svg xmlns="http://www.w3.org/2000/svg" width="370" height="132"
viewBox="0 0 370 132" role="img" aria-label="Evaluate in the source or lift the filter and relabel the name before evaluating in the target">
<rect width="370" height="132" fill="#edf4f3"/>
<path d="M66 28 H294 m-7 -4 l7 4 -7 4 M151 106 H294 m-7 -4 l7 4 -7 4 M42 43 V85 m-4 -7 l4 7 4 -7 M321 43 V85 m-4 -7 l4 7 4 -7" stroke="#006157" stroke-width="2" fill="none"/>
<g fill="#142e40" font-family="sans-serif" font-size="15" text-anchor="middle">
<text x="39" y="33">(A, t)</text><text x="321" y="33">z</text>
<text x="77" y="111">(lift A, relabel t)</text><text x="321" y="111">z</text>
<text x="178" y="21">evaluate</text><text x="222" y="99">evaluate</text>
<text x="111" y="68">change labels</text><text x="282" y="68">identity</text>
</g></svg><figcaption>Figure 2. Both paths give the same set z.</figcaption></figure>""")
        body.append(f'<pre><code>{escape(row["code"])}</code></pre></section>')
    return "\n".join(body), "\n".join(toc)


def study_guide():
    """Read the editorial appendix after the last mathematical declaration."""
    tail = SOURCE.split("end MathBooks.Forcing\n", 1)[1]
    prefix = "/-!\n## Study guide and indexes\n\n"
    if not tail.strip().startswith(prefix) or not tail.strip().endswith("-/"):
        raise ValueError("Missing study guide")
    text = tail.strip()[len(prefix):-2].strip()
    pages = []
    for block in re.split(r"^### ", text, flags=re.M)[1:]:
        title, paragraphs = block.strip().split("\n\n", 1)
        pages.append((title, paragraphs.split("\n\n")))
    return pages


def guide_html():
    body, toc = ["<h2>Study guide and indexes</h2>"], []
    for i, (title, entries) in enumerate(study_guide(), 1):
        toc.append(f'<a href="#guide-{i}">{escape(title)}</a>')
        body.append(f'<section id="guide-{i}"><h3>{escape(title)}</h3>')
        for para in entries:
            rendered = re.sub(r"Section (\d+\.\d+[a-z]?)",
                              r'<a href="#s\1">Section \1</a>', marked(para))
            rendered = re.sub(r"^Solution (\d+\.\d+[a-z]?)",
                              r'<a href="#solution-\1">Solution \1</a>', rendered)
            body.append(f"<p>{rendered}</p>")
        body.append("</section>")
    return "\n".join(body), "\n".join(toc)


def result_index(obligations, deps):
    """Keep mathematical tasks distinct from the declaration lookup."""
    exercises = {row["section"] for row in obligations if row["kind"] == "exercise"}
    kinds = sorted({row["kind"] for row in obligations})
    options = "".join(f'<option value="{escape(k)}">{escape(k.capitalize())}</option>'
                      for k in kinds)
    entries = []
    for row in obligations:
        section = row["section"]
        worked = row["kind"] == "solution" and section in exercises
        target = "solution-" if worked else "s"
        axioms = sorted({dep for name in row["declarations"] for dep in deps[name]})
        names = ", ".join(row["declarations"])
        requirements = ", ".join(axioms) or "None"
        entries.append(
            f'<li data-kind="{escape(row["kind"])}" id="{row["id"]}">'
            f'<a href="#{target}{section}">{section} · {escape(row["kind"].capitalize())}</a> '
            f'{escape(row["statement"])}'
            f'<small>Lean · {escape(names)}</small>'
            f'<small>Axioms · {escape(requirements)}</small></li>')
    return (
        '<details id="results"><summary>Results, examples and worked solutions</summary>'
        '<p>Search the mathematical statements or choose a category. Each entry leads to '
        'the argument and its Lean code. The listed axioms are the combined dependencies '
        'of its declarations. This index covers the current inventory. '
        '<a href="audit.json">Download the audit</a>.</p>'
        '<label for="result-query">Statement, section or declaration</label>'
        '<input type="search" id="result-query" placeholder="Try dense atoms">'
        '<label for="result-kind">Category</label>'
        f'<select id="result-kind"><option value="">All categories</option>{options}</select>'
        f'<output id="result-count" aria-live="polite">{len(entries)} entries</output>'
        '<ol>' + "".join(entries) + '</ol></details>')


def digital(items, obligations, deps):
    body, toc = markup(items)
    extra, links = guide_html()
    body += extra
    toc += "<strong>Study guide and indexes</strong>" + links
    body += """<h2>Further reading</h2>
<p>Chapter 6 uses <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/W/Basic.lean">W types</a> for structural recursion and <a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/PSet.lean">pre-sets</a> to interpret membership up to extensional equivalence.</p>
<p><a href="https://karagila.org/files/Forcing-2023.pdf">Asaf Karagila,
Lecture Notes: Forcing &amp; Symmetric Extensions</a>. See sections 2.1 and 2.2
for names and generic models, and 3.1 for Cohen forcing.</p>
<p><a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Ideal.lean">Mathlib,
Mathlib.Order.Ideal</a>. Compare the cofinal ideal construction with the duality argument in 3.10.</p>
<p><a href="https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Basic.lean">Mathlib, Mathlib.SetTheory.ZFC.Basic</a>. See the quotient and membership lemmas used in 6.22 and 7.1.</p>"""
    opening = ("<h1>Forcing</h1><p>" + SUBTITLE + "</p>"
               "<p>F9 · Graduate foundations · Chapters 1 to 16 · Working draft</p>"
               "<p>Background includes logic and elementary topology. Read the English proof first. "
               "The Lean 4 listings form a single module in reading order. "
               "Begin with <code>import Std</code>, <code>import Mathlib.Order.Interval.Finset.Nat</code>, <code>import Mathlib.Data.Set.Finite.Basic</code>, <code>import Mathlib.Order.Ideal</code>, <code>import Mathlib.Data.W.Basic</code>, <code>import Mathlib.SetTheory.ZFC.PSet</code>, <code>import Mathlib.SetTheory.ZFC.Basic</code> and <code>namespace MathBooks.Forcing</code>, "
               "then close with <code>end MathBooks.Forcing</code>.</p>")
    opening += """<figure><svg xmlns="http://www.w3.org/2000/svg" width="300" height="115"
viewBox="0 0 300 115" role="img" aria-label="Prefix 01 splits into 010 and 011">
<rect width="300" height="115" fill="#edf4f3"/>
<path d="M150 36 L68 75 M150 36 L232 75" stroke="#006157" stroke-width="2" fill="none"/>
<g fill="#142e40" font-family="monospace" font-size="21" text-anchor="middle">
<text x="150" y="27">01</text><text x="68" y="99">010</text><text x="232" y="99">011</text></g>
</svg><figcaption>The two children of 01 disagree at position two. See Sections 1.2 and 1.7.</figcaption></figure>"""
    entries = []
    for row in items:
        for name in row["names"]:
            entries.append(f'<a href="#s{row["number"]}">{row["number"]} · {name}</a>')
    registry = ('<details><summary>Lean declaration index</summary>'
                '<input type="search" aria-label="Filter declarations" placeholder="Find a declaration" />'
                '<nav id="registry" aria-label="Lean declarations">' + "".join(entries) + '</nav></details>')
    registry += result_index(obligations, deps)
    html = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Forcing · Graduate mathematics</title>
<style>
body{margin:0;color:#142e40;background:#fcfcf8;font:1.16rem/1.65 Georgia,serif}
main,header{max-width:45rem;margin:auto;padding:2rem max(1.25rem,4vw)}
header{border-top:6px solid #007467;border-bottom:1px solid #adc8c3}
h1,h2,h3{line-height:1.16;text-wrap:balance}
h1{font-size:clamp(2.4rem,9vw,4.7rem);margin:.4em 0}
h2{font-size:2rem;margin-top:2em}
h3{font-size:1.5rem;color:#006157}
nav,aside{display:flex;flex-wrap:wrap;gap:1.1em;font:600 1rem/1.5 system-ui}
nav{display:grid;gap:.45rem}nav strong{margin-top:1rem}
a{color:#006157;text-underline-offset:3px}
pre{overflow:auto;padding:1.1rem;background:#edf4f3;border-left:3px solid #007467;
font:.95rem/1.55 monospace}code{font-size:.92em}
@media(prefers-color-scheme:dark){
 body{background:#10222d;color:#eef6fa}h3,a{color:#7ee6d7}pre,input,button{background:#173340;color:#eef6fa}}
button,input{font:inherit;border:1px solid #599086;padding:.4em .65em;border-radius:.2em}
button{cursor:pointer}input{width:100%;box-sizing:border-box}
summary{cursor:pointer;color:inherit;font-weight:bold}
details{margin:1rem 0;padding:.8rem 0;border-block:1px solid #8eaaa9}
#registry,#results ol{max-height:55vh;overflow:auto;overflow-wrap:anywhere}
#results li{padding:.75rem .4rem;border-block-end:1px solid #8eaaa9}
#results small{display:block;font:normal .85rem/1.5 system-ui}
#result-kind{font:inherit;max-width:100%;margin:.5rem}
#result-count{display:block;font:600 1rem/1.5 system-ui}
#results ol{padding-inline-start:2rem}
main,header{overflow-wrap:anywhere}
figure{margin-inline:0}figure svg{max-width:100%;height:auto}
section{padding:.3rem 0 1.2rem}
</style></head><body><header>""" + opening + """
<aside><a href="../../read/">Library</a><a href="../../MathBooks/Forcing/">Verso</a>
<a href="Forcing.pdf">PDF</a><a href="Forcing.epub">EPUB</a>
<a href="Forcing.lean">Lean 4</a></aside></header><main>
<nav aria-label="Contents" id="contents">""" + toc + "</nav>" + registry + body.replace(
        "</section>", '<a href="#contents">Back to contents</a></section>')
    html += """</main><script>
document.querySelector('input[aria-label="Filter declarations"]').addEventListener('input', event => {
  const term = event.target.value.toLowerCase();
  for (const link of document.querySelectorAll('#registry a'))
    link.hidden = !link.textContent.toLowerCase().includes(term);
});
const query = document.getElementById('result-query');
const kind = document.getElementById('result-kind');
const results = Array.from(document.querySelectorAll('#results li'), item =>
  ({ item, text: item.textContent.toLowerCase() }));
function filterResults() {
  const words = query.value.toLowerCase().trim().split(/\\s+/);
  let count = 0;
  for (const { item, text } of results) {
    item.hidden = (kind.value !== '' && item.dataset.kind !== kind.value)
      || !words.every(word => text.includes(word));
    if (!item.hidden) count++;
  }
  document.getElementById('result-count').textContent =
    count === 0 ? 'No matching entries' : count + (count === 1 ? ' entry' : ' entries');
}
query.addEventListener('input', filterResults);
kind.addEventListener('change', filterResults);
filterResults();
for (const pre of document.querySelectorAll('pre')) {
  const copy = document.createElement('button');
  copy.textContent = 'Copy Lean 4';
  copy.onclick = async () => {
    try { await navigator.clipboard.writeText(pre.textContent); copy.textContent = 'Copied'; }
    catch { window.getSelection().selectAllChildren(pre); copy.textContent = 'Selected for copying'; }
  };
  pre.before(copy);
}
</script></body></html>
"""
    (OUT / "index.html").write_text(html, encoding="utf-8")
    with tempfile.TemporaryDirectory() as temp:
        css = Path(temp) / "reader.css"
        css.write_text("body{line-height:1.45} pre {white-space:pre-wrap;"
                       "overflow-wrap:anywhere;font-size:0.8em} h2,h3{break-after:avoid}")
        subprocess.run(["pandoc", "-f", "html", "-t", "epub3", "--toc", "--toc-depth=3",
                        "--split-level=2", "--css", str(css), "-M", "title=Forcing",
                        "-M", "subtitle=" + SUBTITLE, "-M", "lang=en",
                        "-M", "author=AItoBit", "-M", "date=2026-12-30",
                        "-M", "identifier=urn:aitobit:math-books:f9:working",
                        "-o", str(OUT / "Forcing.epub")], input=opening + body,
                       text=True, check=True, env={**os.environ, "SOURCE_DATE_EPOCH": "1798588800"})
    with zipfile.ZipFile(OUT / "Forcing.epub") as z:
        listings = ["".join(el.itertext()).strip() for f in sorted(z.namelist())
                    if f.endswith(".xhtml") for el in ET.fromstring(z.read(f)).iter()
                    if el.tag.endswith("}pre")]
        if listings != [item["code"] for item in items]:
            raise ValueError("EPUB changed a Lean listing")


def tex(s):
    safe = "".join(("\\char" + str(ord(c)) + "{}") if c in "#$%&_{}~^\\" else c for c in s)
    safe = safe.replace("★", r"\textsf{★}")
    safe = re.sub(r"\*\*(.+?)\*\*", r"\\textbf{\1}", safe)
    safe = re.sub(r"\*(.+?)\*", r"\\emph{\1}", safe)
    return re.sub(r"`([^`]+)`", r"\\texttt{\1}", safe)


# Facing spreads hold three sections. The middle section has its
# explanation at the foot of the left page and its Lean listing at the
# top of the right page. Long final sections occupy an individual spread.
SPREADS = [
    ('2.4', '2.5', '2.6'),
    ('3.1', '3.2', '3.3'),
    ('4.2', '4.3', '4.4'),
    ('5.2', '5.3', '5.4'),
    ('5.5', '5.6', '5.7'),
    ('5.8', '5.9', '5.10'),
    ('5.17', '5.18', '5.19'),
    ('5.20', '5.21', '5.22'),
    ('5.23', '5.24', '5.25'),
    ('6.1', '6.2', '6.3'),
    ('6.6', '6.7', '6.8'),
    ('6.17', '6.18', '6.19'),
    ('8.5', '8.6', '8.7'),
    ('8.20', '8.21', '8.22'),
    ('8.25', '8.26', '8.27'),
    ('8.28', '8.29', '8.30'),
    ('8.33', '8.34', '8.35'),
    ('8.36', '8.37', '8.38'),
    ('8.39', '8.40', '8.41'),
    ('9.6', '9.7', '9.8'),
    ('9.41', '9.42', '9.43'),
    ('10.22', '10.23', '10.23a'),
    ('10.23b', '10.23c', '10.23d'),
    ('10.24', '10.25', '10.26'),
    ('10.27', '10.28', '10.29'),
    ('10.34', '10.35', '10.36'),
    ('10.43', '10.44', '10.45'),
    ('10.48', '10.49', '10.50'),
    ('10.69', '10.70', '10.71'),
    ('10.88', '10.89', '10.90'),
    ('13.13', '13.14', '13.15'),
    ('14.2', '14.3', '14.4'),
    ('14.27', '14.28', '14.29'),
    ('15.2', '15.3', '15.4'),
    ('15.7', '15.8', '15.9'),
    ('15.14', '15.15', '15.16'),
    ('16.9', '16.10', '16.11'),
    ('16.26', '16.26a', '16.26b'),
    ('16.26g', '16.26h', '16.26i'),
    ('6.22', '6.23', '6.24'),
    ('7.7', '7.8', '7.9'),
    ('9.13', '9.14', '9.15'),
    ('9.18', '9.19', '9.20'),
    ('10.57', '10.58', '10.59'),
    ('10.60', '10.61', '10.62'),
    ('1.1', '1.2', '1.3'),
    ('1.4', '1.5', '1.6'),
    ('12.11', '12.12', '12.13'),
    ('13.8', '13.9', '13.10'),
    ('8.8', '8.9', '8.10'),
    ('8.13', '8.14', '8.15'),
    ('10.4', '10.5', '10.6'),
    ('10.17', '10.18', '10.19'),
    ('10.82', '10.83', '10.84'),
    ('10.85', '10.86', '10.87'),
    ('12.14', '12.15', '12.16'),
    ('13.3', '13.4', '13.5'),
    ('14.7', '14.8', '14.9'),
    ('14.16', '14.17', '14.18'),
    ('6.9', '6.10', '6.11'),
    ('6.14', '6.15', '6.16'),
    ('7.1', '7.2', '7.3'),
    ('7.4', '7.5', '7.6'),
    ('10.51', '10.52', '10.53'),
    ('10.54', '10.55', '10.56'),
    ('13.18', '13.19', '13.20'),
    ('13.21', '13.22', '13.23'),
    ('10.9', '10.10', '10.11'),
    ('10.14', '10.15', '10.16'),
    ('10.63', '10.64', '10.65'),
    ('10.66', '10.67', '10.68'),
    ('10.74', '10.75', '10.76'),
    ('10.77', '10.78', '10.79'),
    ('16.1', '16.2', '16.3'),
    ('16.6', '16.7', '16.8'),
    ('16.12', '16.13', '16.14'),
    ('16.15', '16.16', '16.17'),
    ('1.7', '1.8', '1.9'),
    ('2.1', '2.2', '2.3'),
    ('9.31', '9.32', '9.33'),
    ('9.34', '9.35', '9.36'),
    ('10.37', '10.38', '10.39'),
    ('10.40', '10.41', '10.42'),
    ('10.91', '10.92', '10.93'),
    ('10.102', '10.103', '10.104'),
    ('14.21', '14.22', '14.23'),
    ('14.24', '14.25', '14.26'),
    ('15.17', '15.18', '15.19'),
    ('15.20', '15.21', '15.22'),
    ('5.11', '5.12', '5.13'),
    ('5.14', '5.15', '5.16'),
    ('7.10', '7.11', '7.12'),
    ('7.13', '7.14', '7.15'),
    ('10.94', '10.95', '10.96'),
    ('10.99', '10.100', '10.101'),
    ('11.17', '11.18', '11.19'),
    ('11.20', '11.21', '11.22'),
    ('12.3', '12.4', '12.5'),
    ('12.8', '12.9', '12.10'),
    ('12.23', '12.24', '12.25'),
    ('12.26', '12.27', '12.28'),
    ('14.10', '14.11', '14.12'),
    ('14.13', '14.14', '14.15'),
    ('16.26k', '16.26l', '16.26m'),
    ('4.5', '4.6', '4.7'),
    ('4.8', '4.9', '4.10'),
    ('9.23', '9.24', '9.25'),
    ('9.26', '9.27', '9.28'),
    ('11.7', '11.8', '11.9'),
    ('11.14', '11.15', '11.16'),
    ('16.18', '16.19', '16.20'),
    ('16.21', '16.22', '16.23'),
    ('16.29', '16.30', '16.31'),
    ('10.105', '10.106', '10.107'),
    ('10.108', '10.109', '10.110'),
    ('11.1', '11.2', '11.3'),
    ('11.4', '11.5', '11.6'),
    ('16.80', '16.81', '16.82'),
    ('16.92', '16.93', '16.94'),
    ('16.97', '16.98', '16.99'),
    ('16.100', '16.101', '16.102'),
    ('9.44', '9.45', '9.46'),
    ('12.20', '12.21', '12.22'),
    ('16.26x', '16.27', '16.28'),
    ('16.34', '16.35', '16.36'),
    ('16.37', '16.38', '16.39'),
    ('16.40', '16.41', '16.42'),
    ('16.57', '16.58', '16.59'),
    ('16.64', '16.65', '16.66'),
    ('16.70', '16.71', '16.72'),
    ('16.103', '16.104', '16.105'),
    ('16.107', '16.108', '16.109'),
    ('16.112', '16.113', '16.114'),
    ('16.129', '16.130', '16.131'),
    ('16.143', '16.144', '16.145'),
    ('16.146', '16.147', '16.148'),
    ('16.155', '16.156', '16.157'),
]
extra = set([])
lead, middle, last = map(set, zip(*SPREADS))
PAIRS = [('16.84', '16.85'), ('2.7', '2.8'), ('2.9', '2.10'), ('3.7', '3.8'), ('3.9', '3.10'), ('5.26', '5.27'), ('5.28', '5.29'), ('6.25', '6.26'), ('6.27', '6.28'), ('8.16', '8.17'), ('8.18', '8.19'), ('9.1', '9.2'), ('9.3', '9.4'), ('9.9', '9.10'), ('9.11', '9.12'), ('10.1', '10.2'), ('10.30', '10.31'), ('10.32', '10.33'), ('12.18', '12.19'), ('16.26s', '16.26t'), ('16.47', '16.48'), ('16.52', '16.53'), ('8.1', '8.2'), ('8.3', '8.4'), ('15.10', '15.11'), ('15.12', '15.13'), ('16.117', '16.118'), ('16.119', '16.120'), ('9.37', '9.38'), ('9.39', '9.40'), ('11.25', '11.26'), ('12.1', '12.2'), ('12.29', '12.30'), ('13.1', '13.2'), ('16.136', '16.137'), ('15.23', '15.24'), ('15.25', '15.26'), ('16.158', '16.159'), ('16.175', '16.176'), ('16.183', '16.184'), ('16.186', '16.187'), ('11.10', '11.11'), ('11.12', '11.13'), ('16.26v', '16.26w'), ('16.78', '16.79'), ('16.88', '16.89'), ('16.90', '16.91'), ('16.161', '16.162'), ('16.172', '16.173'), ('16.178', '16.179'), ('16.181', '16.182'), ('16.199', '16.200'), ('16.26c', '16.26d'), ('16.26e', '16.26f'), ('16.150', '16.151'), ('16.153', '16.154'), ('16.188', '16.189'), ('16.190', '16.191'), ('16.192', '16.193'), ('16.202', '16.203'), ('16.204', '16.205'), ('16.211', '16.212'), ('16.53a', '16.54'), ('16.55', '16.55a'), ('16.68', '16.69'), ('16.115', '16.116'), ('16.125', '16.126'), ('16.133', '16.134'), ('16.140', '16.141'), ('16.165', '16.166'), ('16.169', '16.170'), ('16.197a', '16.198'), ('16.208', '16.209'), ('16.216', '16.217'), ('16.218', '16.219'), ('16.222', '16.223'), ('16.226', '16.227'), ('9.16', '9.17'), ('9.21', '9.22'), ('13.6', '13.7'), ('13.11', '13.12'), ('16.26p', '16.26q'), ('16.110', '16.111'), ('16.213', '16.214'), ('16.230', '16.231'), ('16.232', '16.233'), ('16.239', '16.240'), ('16.241', '16.242'), ('6.4', '6.5'), ('6.12', '6.13'), ('8.23', '8.24'), ('8.31', '8.32'), ('10.20', '10.21'), ('10.23e', '10.23f'), ('10.72', '10.73'), ('10.80', '10.81'), ('14.5', '14.6'), ('14.19', '14.20'), ('16.243', '16.244'), ('16.245', '16.246'), ('16.247', '16.248'), ('16.249', '16.250'), ('3.5', '3.6'), ('6.20', '6.21'), ('8.11', '8.12'), ('10.7', '10.8'), ('10.46', '10.47'), ('16.4', '16.5'), ('16.257', '16.258'), ('16.263', '16.264')]
pair_lead = {a for a, _ in PAIRS}
pair_last = {b for _, b in PAIRS}
TIGHT_START = {'1.7', '10.102', '10.37', '10.40', '10.91', '14.21', '14.24', '15.17', '15.20', '2.1', '9.31', '9.34'}
TIGHT_END = {'1.9', '10.104', '10.39', '10.42', '10.93', '14.23', '14.26', '15.19', '15.22', '2.3', '9.33', '9.36'}


PACKED_START = ['10.94', '10.99', '11.17', '11.20', '12.23', '12.26', '12.3', '12.8', '14.10', '14.13', '16.26k', '5.11', '5.14', '7.10', '7.13', '16.84', '4.5', '4.8', '9.23', '9.26', '11.7', '11.14', '16.18', '16.21', '16.29', '10.105', '10.108', '11.1', '11.4', '16.80', '16.92', '16.97', '16.100', '2.7', '2.9', '3.7', '3.9', '5.26', '5.28', '6.25', '6.27', '8.16', '8.18', '9.1', '9.3', '9.9', '9.11', '10.1', '10.30', '10.32', '12.18', '16.26s', '16.47', '16.52', '9.44', '12.20', '16.26x', '16.34', '16.37', '16.40', '16.57', '16.64', '16.70', '16.103', '16.107', '8.1', '8.3', '15.10', '15.12', '16.117', '16.119', '16.112', '16.129', '9.37', '9.39', '11.25', '12.1', '12.29', '13.1', '16.136', '16.143', '16.146', '15.23', '15.25', '16.158', '16.155', '16.175', '16.123', '16.127', '16.183', '16.186', '16.44', '16.50', '11.10', '11.12', '16.26v', '16.78', '16.88', '16.90', '16.161', '16.172', '16.178', '16.181', '16.149', '16.152', '16.26o', '16.60', '16.62', '16.76', '16.199', '16.26c', '16.26e', '16.150', '16.153', '16.188', '16.190', '16.192', '16.202', '16.204', '16.211', '16.194', '16.197', '16.53a', '16.55', '16.68', '16.115', '16.125', '16.133', '16.140', '16.165', '16.169', '16.197a', '16.208', '16.216', '16.218', '16.222', '16.226', '16.67', '9.16', '9.21', '13.6', '13.11', '16.26p', '16.110', '16.213', '16.230', '16.232', '16.239', '16.241', '16.106', '16.26j', '6.4', '6.12', '8.23', '8.31', '10.20', '10.23e', '10.72', '10.80', '14.5', '14.19', '16.243', '16.245', '16.247', '16.249', '3.5', '6.20', '8.11', '10.7', '10.46', '16.4', '16.257', '16.263']
PACKED_END = ['10.101', '10.96', '11.19', '11.22', '12.10', '12.25', '12.28', '12.5', '14.12', '14.15', '16.26m', '5.13', '5.16', '7.12', '7.15', '16.85', '4.7', '4.10', '9.25', '9.28', '11.9', '11.16', '16.20', '16.23', '16.31', '10.107', '10.110', '11.3', '11.6', '16.82', '16.94', '16.99', '16.102', '2.8', '2.10', '3.8', '3.10', '5.27', '5.29', '6.26', '6.28', '8.17', '8.19', '9.2', '9.4', '9.10', '9.12', '10.2', '10.31', '10.33', '12.19', '16.26t', '16.48', '16.53', '9.46', '12.22', '16.28', '16.36', '16.39', '16.42', '16.59', '16.66', '16.72', '16.105', '16.109', '8.2', '8.4', '15.11', '15.13', '16.118', '16.120', '16.114', '16.131', '9.38', '9.40', '11.26', '12.2', '12.30', '13.2', '16.137', '16.145', '16.148', '15.24', '15.26', '16.159', '16.157', '16.176', '16.123', '16.127', '16.184', '16.187', '16.44', '16.50', '11.11', '11.13', '16.26w', '16.79', '16.89', '16.91', '16.162', '16.173', '16.179', '16.182', '16.149', '16.152', '16.26o', '16.60', '16.62', '16.76', '16.200', '16.26d', '16.26f', '16.151', '16.154', '16.189', '16.191', '16.193', '16.203', '16.205', '16.212', '16.194', '16.197', '16.54', '16.55a', '16.69', '16.116', '16.126', '16.134', '16.141', '16.166', '16.170', '16.198', '16.209', '16.217', '16.219', '16.223', '16.227', '16.67', '9.17', '9.22', '13.7', '13.12', '16.26q', '16.111', '16.214', '16.231', '16.233', '16.240', '16.242', '16.106', '16.26j', '6.5', '6.13', '8.24', '8.32', '10.21', '10.23f', '10.73', '10.81', '14.6', '14.20', '16.244', '16.246', '16.248', '16.250', '3.6', '6.21', '8.12', '10.8', '10.47', '16.5', '16.258', '16.264']


def pagination():
    order = [item["number"] for item in sections()]
    for a, b, c in SPREADS:
        if order[order.index(a):order.index(a) + 3] != [a, b, c]:
            raise ValueError(f"Stale spread at section {a}")
    for a, b in PAIRS:
        if order[order.index(a):order.index(a) + 2] != [a, b]:
            raise ValueError(f"Stale shared page at section {a}")
    starts, listings = {}, {}
    current = 8
    for number in order:
        if number in lead and current % 2 and number not in ('4.2', '4.5', '4.8', '5.2', '5.5', '5.8', '5.11', '5.14', '5.17', '5.20', '5.23', '6.1', '6.14', '6.17', '8.13', '8.20', '8.33', '8.36', '8.39', '9.6', '9.13', '9.23', '9.26', '9.31', '9.34', '9.41', '9.44', '10.4', '10.22', '10.23b', '10.48', '10.51', '10.54', '10.57', '10.60', '10.63', '10.66', '10.69', '10.82', '10.85', '10.88', '10.91', '10.94', '10.99', '10.102', '10.105', '10.108', '11.1', '11.4', '11.7', '11.14', '11.17', '11.20', '12.3', '12.8', '12.11', '12.14', '12.20', '12.23', '12.26', '13.3', '13.13', '13.18', '13.21', '14.2', '14.21', '14.24', '14.27', '15.2', '15.7', '15.14', '15.17', '15.20', '16.1', '16.26k', '16.107'):
            raise ValueError(f"Spread {number} should start on an even page")
        starts[number] = current
        if number in middle or number in extra:
            current += 1
        listings[number] = current
        if number not in lead | middle | pair_lead:
            current += 1
    return starts, listings, current


starts, listings, guide_start = pagination()
GUIDE_OFFSETS = (0, 0, 0, 1, 1, 1, 2, 3, 3)


def typeset(items, tex_engine="tectonic"):
    head = r"""\documentclass[11pt]{article}
\usepackage[paperwidth=8.5in,paperheight=14in,inner=19mm,outer=17mm,top=12mm,bottom=11mm]{geometry}
\usepackage{fontspec,xcolor,fancyvrb}
\usepackage[unicode,hidelinks]{hyperref}
\usepackage{multicol}
\hypersetup{pdftitle={Forcing — Names, generic filters and relative consistency},pdfauthor={AItoBit}}
\setmainfont{DejaVu Serif}
\setsansfont{DejaVu Sans}
\setmonofont[Ligatures=NoCommon]{DejaVu Sans Mono}
\definecolor{ink}{HTML}{142E40}
\definecolor{sea}{HTML}{006E62}
\definecolor{edge}{HTML}{B1CFC8}
\setlength\parindent{0pt}
\setlength\parskip{6pt}
\pagestyle{empty}
\raggedright
\newcommand{\topline}[1]{{\sffamily\small\bfseries\color{sea} F9\quad / \quad FORCING\hfill #1}\par
\vspace{-12pt}{\color{edge}\rule{\linewidth}{0.6pt}}\par}
\newcommand{\ForcingCompactListing}{\fontsize{8.8pt}{10.0pt}\selectfont}
\setlength{\footskip}{18pt}
\makeatletter
\def\ps@forcing{\let\@oddhead\@empty\let\@evenhead\@empty
\def\@oddfoot{\vbox{\offinterlineskip
\hbox to\textwidth{{\color{edge}\rule{\textwidth}{0.6pt}}}
\vskip 3pt
\hbox to\textwidth{\sffamily\small\color{sea}\hyperlink{contents}{Contents}\hfill
Working draft\quad / \quad Graduate foundations\hfill\thepage}}}
\let\@evenfoot\@oddfoot}
\makeatother
\pagestyle{forcing}
\newcommand{\bottomline}{\clearpage}
\begin{document}
\color{ink}
\topline{GRADUATE FOUNDATIONS}
\vspace{7mm}
{\fontsize{44}{52}\selectfont\bfseries Forcing\par}
{\Large\color{sea} Names, generic filters and relative consistency\par}
{\sffamily Chapters 1–16 \quad / \quad Working draft \quad / \quad English and Lean 4\par}
\vspace{4mm}
{\Large\bfseries How much can a finite record tell us?\par}
The first two bits of a sequence are 0 and 1. The next bit can still go either way. By keeping track of which decisions survive further observations, we can build a single infinite object that answers an entire list of requests.
\begin{center}
\setlength{\unitlength}{1pt}
\begin{picture}(280,95)
\put(140,80){\makebox(0,0){\ttfamily 01}}
\put(140,68){\line(-2,-1){80}}
\put(140,68){\line(2,-1){80}}
\put(60,15){\makebox(0,0){\ttfamily 010}}
\put(220,15){\makebox(0,0){\ttfamily 011}}
\end{picture}

{\small\sffamily Figure 1. The two one-bit extensions of 01 disagree at position two.\\
Sections 1.2 and 1.7 verify the example and the general splitting rule.}
\end{center}
{\large\bfseries Reading paths\par}
This graduate text assumes logic and elementary topology. Read Chapters 1 and 2 in order to construct a generic branch. Chapter 3 recovers a branch from a filter. Chapter 4 tests which lists of requirements suffice. Chapter 5 moves tests between orders. Chapters 6 and 7 evaluate names. Chapter 8 proves atomic truth. Chapter 9 proves the forcing theorem. Chapter 10 tests axioms. Chapters 11–15 study examples and Boolean values. Chapter 16 tests relative consistency.\par
For each exercise, pause at the question before trying the hints. Compare your proof with the solution and then trace how the Lean proof uses each hypothesis. The stars indicate increasing difficulty on a six-point scale.\par
{\large\bfseries Replaying the proofs\par}
Use Lean 4.36.0 with the repository's pinned Mathlib. Copy the imports at the top of the accompanying Lean file and open \texttt{namespace MathBooks.Forcing}. Read the code blocks in order and close with \texttt{end MathBooks.Forcing}.
\bottomline
\hypertarget{contents}{}\pdfbookmark[0]{Contents}{toc}
\topline{CHAPTERS AND EXERCISES}
{\Large\bfseries Contents\par}
\begingroup\fontsize{9.0pt}{9.6pt}\selectfont\setlength\parskip{0pt}\setlength\columnsep{18pt}\setlength\multicolsep{0pt}\begin{multicols}{2}\raggedcolumns
"""
    index, pages = [], []
    prev = ""
    breaks = {'7.13', '10.21', '11.16', '15.17', '16.106'}
    first = 3 + sum(d["number"] in breaks for d in items)
    for d in items:
        n = starts[d["number"]]
        if d["number"] in breaks:
            index.append(r"\end{multicols}\endgroup\bottomline\topline{CHAPTERS AND EXERCISES}\begingroup\fontsize{9.0pt}{9.6pt}\selectfont\setlength\parskip{0pt}\setlength\columnsep{18pt}\setlength\multicolsep{0pt}\begin{multicols}{2}\raggedcolumns")
        if d["number"] == "16.106":
            index[-1] = index[-1].replace(r"\begin{multicols}{2}", r"\begin{multicols}{3}")
            index[-1] = index[-1].replace(r"\begin{multicols}", r"\begin{multicols}")
            index.append(r"\fontsize{7.9pt}{7.35pt}\selectfont\setlength\columnsep{12pt}")
        num, title, chapter = d["number"], tex(d["title"]), tex(d["chapter"])
        if chapter != prev:
            index.append(r"\vspace{5pt}{\sffamily\bfseries\color{sea}" + chapter + r"}\par\vspace{3pt}")
            prev = chapter
        number_width = 28 if chapter == "16. Relative consistency" and re.fullmatch(r"16\.\d+", num) and int(num.split(".")[-1]) >= 92 else 37
        index.append(rf"\hyperlink{{sec{num}}}{{\makebox[{number_width}pt][l]{{{num}}}{title}\hfill {n}}}\par")
        pages.append(rf"\hypertarget{{sec{num}}}{{}}\pdfbookmark[1]{{{num} {title}}}{{s{num}}}")
        if num in ['16.143', '16.146']:
            pages.append(r"\begingroup\linespread{0.89}\selectfont\setlength\parskip{2.5pt}")
        elif num in ['11.10', '11.12', '16.149', '16.152', '16.161', '16.172', '16.178', '16.181', '16.26o', '16.26v', '16.60', '16.62', '16.76', '16.78', '16.88', '16.90']:
            pages.append(r"\begingroup\linespread{0.95}\fontsize{10pt}{11.4pt}\selectfont\setlength\parskip{2.8pt}")
        elif num == "16.199":
            pages.append(r"\begingroup\linespread{0.95}\fontsize{10pt}{11.2pt}\selectfont\setlength\parskip{2.8pt}")
        elif num in ['16.150', '16.153', '16.188', '16.190', '16.192', '16.194', '16.197', '16.202', '16.204', '16.211', '16.26c', '16.26e']:
            pages.append(r"\begingroup\linespread{0.93}\fontsize{10pt}{11.1pt}\selectfont\setlength\parskip{2.7pt}")
        elif num in ['16.115', '16.125', '16.133', '16.140', '16.165', '16.169', '16.197a', '16.208', '16.216', '16.218', '16.222', '16.226', '16.53a', '16.55', '16.67', '16.68']:
            pages.append(r"\begingroup\linespread{0.93}\fontsize{10pt}{11.1pt}\selectfont\setlength\parskip{2.7pt}")
        elif num in ['13.11', '13.6', '16.106', '16.110', '16.213', '16.230', '16.232', '16.239', '16.241', '16.26j', '16.26p', '9.16', '9.21']:
            pages.append(r"\begingroup\linespread{0.93}\fontsize{10pt}{11.1pt}\selectfont\setlength\parskip{2.7pt}")
        elif num in ['10.20', '10.23e', '10.72', '10.80', '14.19', '14.5', '16.243', '16.245', '16.247', '16.249', '6.12', '6.4', '8.23', '8.31']:
            pages.append(r"\begingroup\linespread{0.93}\fontsize{10pt}{11.1pt}\selectfont\setlength\parskip{2.7pt}")
        elif num in ['10.46', '10.7', '16.257', '16.263', '16.4', '3.5', '6.20', '8.11']:
            pages.append(r"\begingroup\linespread{0.93}\fontsize{10pt}{11.1pt}\selectfont\setlength\parskip{2.7pt}")
        elif num in PACKED_START:
            pages.append(r"\begingroup\linespread{0.92}\selectfont\setlength\parskip{3pt}")
        if num in TIGHT_START:
            pages.append(r"\begingroup\linespread{0.96}\selectfont\setlength\parskip{4pt}")
        if num not in middle | last | pair_last:
            pages.append(rf"\topline{{{chapter}}}")
        else:
            pages.append(r"\par\smallskip{\color{edge}\hrule}\smallskip")
        heading_size = r"\large" if num in ['16.150', '16.151', '16.153', '16.154', '16.188', '16.189', '16.190', '16.191', '16.192', '16.193', '16.194', '16.197', '16.202', '16.203', '16.204', '16.205', '16.211', '16.212', '16.26c', '16.26d', '16.26e', '16.26f', '16.199', '16.200', '16.115', '16.116', '16.125', '16.126', '16.133', '16.134', '16.140', '16.141', '16.165', '16.166', '16.169', '16.170', '16.197a', '16.198', '16.208', '16.209', '16.216', '16.217', '16.218', '16.219', '16.222', '16.223', '16.226', '16.227', '16.53a', '16.54', '16.55', '16.55a', '16.67', '16.68', '16.69', '13.11', '13.12', '13.6', '13.7', '16.106', '16.110', '16.111', '16.213', '16.214', '16.230', '16.231', '16.232', '16.233', '16.239', '16.240', '16.241', '16.242', '16.26j', '16.26p', '16.26q', '9.16', '9.17', '9.21', '9.22', '10.20', '10.21', '10.23e', '10.23f', '10.72', '10.73', '10.80', '10.81', '14.19', '14.20', '14.5', '14.6', '16.243', '16.244', '16.245', '16.246', '16.247', '16.248', '16.249', '16.250', '6.12', '6.13', '6.4', '6.5', '8.23', '8.24', '8.31', '8.32', '10.46', '10.47', '10.7', '10.8', '16.257', '16.258', '16.263', '16.264', '16.4', '16.5', '3.5', '3.6', '6.20', '6.21', '8.11', '8.12'] else r"\Large"
        pages.append("{" + heading_size + r"\bfseries{\sffamily\color{sea} " + num + r"}\quad " + title + r"\par}")
        if num in {"16.164", "16.165"}:
            pages.append(r"\begingroup\setlength\columnsep{18pt}\setlength\multicolsep{0pt}"
                         r"\begin{multicols}{2}\raggedcolumns")
            pages.append(r"\fontsize{10.2pt}{11.8pt}\selectfont\setlength\parskip{3pt}")
        for para in d["paragraphs"]:
            text = re.sub(r"Section (\d+\.\d+[a-z]?)",
                          r"\\hyperlink{sec\1}{Section \1}", tex(para))
            if para.startswith("**Problem.**"):
                text += rf" {{\small\color{{sea}}\hyperlink{{sol{num}}}{{See solution}}}}"
            if para.startswith("**Solution.**"):
                text = rf"\hypertarget{{sol{num}}}{{}}" + text
            pages.append(text + r"\par")
        if num in {"16.164", "16.165"}:
            pages.append(r"\end{multicols}\endgroup")
        if num == "6.26":
            pages.append(r"""\begin{center}\small\sffamily\color{sea}
\setlength{\unitlength}{1pt}
\begin{picture}(300,82)
\put(24,62){\makebox(0,0){(A, t)}}
\put(46,62){\vector(1,0){212}}
\put(151,72){\makebox(0,0){evaluate}}
\put(275,62){\makebox(0,0){z}}
\put(24,52){\vector(0,-1){32}}
\put(32,32){change labels}
\put(275,52){\vector(0,-1){32}}
\put(220,32){identity}
\put(0,6){(lift A, relabel t)}
\put(96,10){\vector(1,0){162}}
\put(177,19){\makebox(0,0){evaluate}}
\put(275,10){\makebox(0,0){z}}
\end{picture}\\
Figure 2. Both paths give the same set z.
\end{center}""")
        if num in middle or num in extra:
            pages.append(r"\bottomline")
            pages.append(rf"\topline{{{chapter}}}")
            pages.append(rf"{{\sffamily\small\bfseries\color{{sea}} LEAN 4\quad / \quad Section {num}\par}}")
        else:
            pages.append(r"{\sffamily\small\bfseries\color{sea} LEAN 4\par}")
        code = d["code"]
        if num == "16.44":
            code = code.replace(
                "      (search_omit_iff truth closed ht (search_member_is_listed truth closed ht hJ yes)).mpr",
                "      (search_omit_iff truth closed ht\n"
                "        (search_member_is_listed truth closed ht hJ yes)).mpr",
            ).replace(
                "      apply (search_unavoidable_iff truth closed ht (search_member_is_listed truth closed ht eq hz)).mpr",
                "      apply (search_unavoidable_iff truth closed ht\n"
                "        (search_member_is_listed truth closed ht eq hz)).mpr",
            )
            if len(code.splitlines()) != len(d["code"].splitlines()) + 2:
                raise ValueError("Check both print line breaks in Section 16.44")
        if num in {"16.48", "16.49", "16.50", "16.51", "16.52", "16.53", "16.53a", "16.54", "16.55", "16.55a", "16.56", "16.57", "16.58", "16.59", "16.60", "16.61", "16.62", "16.63", "16.64", "16.65", "16.66", "16.67", "16.68", "16.69", "16.70", "16.71", "16.72", "16.73", "16.74", "16.75", "16.76", "16.77", "16.78", "16.79", "16.80", "16.81", "16.82", "16.83", "16.84", "16.85", "16.86", "16.87", "16.88", "16.89", "16.90", "16.91", "16.92", "16.93", "16.94", "16.95", "16.96", "16.97", "16.98", "16.99", "16.100", "16.101", "16.102", "16.103", "16.104", "16.105", "16.106", "16.107", "16.108", "16.109", "16.110", "16.111", "16.112", "16.113", "16.114", "16.115", "16.116", "16.117", "16.118", "16.119", "16.120", "16.121", "16.122", "16.123", "16.124", "16.125", "16.126", "16.127", "16.128", "16.129", "16.130", "16.131", "16.132", "16.133", "16.134", "16.135", "16.136", "16.137", "16.138", "16.139", "16.140", "16.141", "16.142", "16.143", "16.144", "16.145", "16.146", "16.147", "16.148", "16.149", "16.150", "16.151", "16.152", "16.153", "16.154", "16.155", "16.156", "16.157", "16.158", "16.159", "16.160", "16.161", "16.162", "16.163", "16.164", "16.165", "16.166", "16.167", "16.168", "16.169", "16.170", "16.171", "16.172", "16.173", "16.174", "16.175", "16.176", "16.177", "16.178", "16.179", "16.180", "16.181", "16.182", "16.183", "16.184", "16.185", "16.186", "16.187"} or re.fullmatch(r"16\.\d+", num) and int(num.split(".")[-1]) >= 188:
            from textwrap import wrap

            limit = 82 if len(d["code"].splitlines()) > 21 else 76
            lines = []
            for line in code.splitlines():
                if len(line) > limit:
                    indent = len(line) - len(line.lstrip())
                    wrapped = wrap(line.lstrip(), width=limit,
                                   initial_indent=" " * indent,
                                   subsequent_indent=" " * (indent + 2),
                                   replace_whitespace=False, break_long_words=False,
                                   break_on_hyphens=False)
                    lines.extend(wrapped)
                else:
                    lines.append(line)
            code = "\n".join(lines)
        size = r"\footnotesize" if len(d["code"].splitlines()) > 21 else r"\small"
        if num in {"16.164", "16.165", '16.44', '16.50', '11.10', '11.11', '11.12', '11.13', '16.149', '16.152', '16.161', '16.162', '16.172', '16.173', '16.178', '16.179', '16.181', '16.182', '16.26o', '16.26v', '16.26w', '16.60', '16.62', '16.76', '16.78', '16.79', '16.88', '16.89', '16.90', '16.91'}:
            size = r"\ForcingCompactListing"
        if num in {"16.152", "16.161", "16.162", "16.172", "16.173", "16.181", "16.182"}:
            size = r"\fontsize{8.5pt}{9.4pt}\selectfont"
        if num in {"16.181", "16.182", "16.199", "16.200"}:
            size = r"\fontsize{8.4pt}{9.0pt}\selectfont"
        if num in ['16.150', '16.151', '16.153', '16.154', '16.188', '16.189', '16.190', '16.191', '16.192', '16.193', '16.194', '16.197', '16.202', '16.203', '16.204', '16.205', '16.211', '16.212', '16.26c', '16.26d', '16.26e', '16.26f']:
            size = r"\fontsize{8.5pt}{9.3pt}\selectfont"
        if num in {"16.153", "16.154", "16.204", "16.205"}:
            size = r"\fontsize{8.5pt}{8.8pt}\selectfont"
        if num == "16.206":
            size = r"\fontsize{8.8pt}{10.1pt}\selectfont"
        if num in ['16.115', '16.116', '16.125', '16.126', '16.133', '16.134', '16.140', '16.141', '16.165', '16.166', '16.169', '16.170', '16.197a', '16.198', '16.208', '16.209', '16.215', '16.216', '16.217', '16.218', '16.219', '16.221', '16.222', '16.223', '16.225', '16.226', '16.227', '16.229', '16.53a', '16.54', '16.55', '16.55a', '16.67', '16.68', '16.69']:
            size = r"\fontsize{8.5pt}{9.3pt}\selectfont"
        listing_options = (r",frame=leftline,framesep=5pt,rulecolor=\color{sea},"
                           r"framerule=1pt,xleftmargin=7pt]")
        if num in ['10.23f', '10.80', '13.6', '14.20', '16.106', '16.116', '16.141', '16.165', '16.170', '16.198', '16.208', '16.214', '16.215', '16.222', '16.223', '16.229', '16.230', '16.231', '16.232', '16.234', '16.235', '16.236', '16.237', '16.239', '16.240', '16.245', '16.246', '16.248', '16.249', '16.251', '16.252', '16.254', '16.255', '16.258', '16.259', '16.260', '16.261', '16.264', '16.26j', '16.26q', '16.54', '16.55', '16.55a', '16.67', '16.68', '16.69', '3.5', '8.12', '8.23', '9.16', '9.21']:
            from textwrap import wrap

            narrow = []
            for line in d["code"].splitlines():
                indent = min(len(line) - len(line.lstrip()), 16)
                narrow.extend(wrap(line.lstrip(), width=43, initial_indent=" " * indent,
                                   subsequent_indent=" " * (indent + 2), replace_whitespace=False,
                                   break_long_words=False, break_on_hyphens=False) or [""])
            middle_line = (len(narrow) + 1) // 2
            start_code = r"\begin{Verbatim}[fontsize=\fontsize{8.2pt}{8.9pt}\selectfont" + listing_options
            pages.extend([r"\noindent\begin{minipage}[t]{0.49\linewidth}",
                          start_code, "\n".join(narrow[:middle_line]), r"\end{Verbatim}",
                          r"\end{minipage}\hfill\begin{minipage}[t]{0.49\linewidth}",
                          start_code, "\n".join(narrow[middle_line:]), r"\end{Verbatim}",
                          r"\end{minipage}\par"])
        else:
            pages.extend([r"\begin{Verbatim}[fontsize=" + size + listing_options,
                          code, r"\end{Verbatim}"])
        if num not in lead | middle | pair_lead:
            pages.append(r"\bottomline")
        if num in TIGHT_END or num in PACKED_END:
            pages.append(r"\endgroup")
    index.append(r"\vspace{5pt}{\sffamily\bfseries\color{sea}Study guide and indexes}\par\vspace{3pt}")
    for i, (title, entries) in enumerate(study_guide(), 1):
        page = guide_start + GUIDE_OFFSETS[i - 1]
        index.append(rf"\hyperlink{{guide{i}}}{{{tex(title)}\hfill {page}}}\par")
        if i in (1, 4, 7, 8):
            pages.append(r"\topline{STUDY GUIDE AND INDEXES}")
            pages.append(r"\begingroup")
            pages.append(r"\setlength\columnsep{13pt}\setlength\multicolsep{0pt}"
                         r"\begin{multicols}{2}\raggedcolumns")
        pages.append(rf"\hypertarget{{guide{i}}}{{}}\pdfbookmark[1]{{{tex(title)}}}{{g{i}}}")
        pages.append(r"{\normalsize\bfseries " + tex(title) + r"\par}")
        if i <= 3:
            pages.append(r"\fontsize{9.8pt}{10.8pt}\selectfont\setlength\parskip{1.1pt}")
        elif i <= 6:
            pages.append(r"\fontsize{9pt}{10.1pt}\selectfont\setlength\parskip{0.25pt}")
        else:
            pages.append(r"\fontsize{8.8pt}{9.8pt}\selectfont\setlength\parskip{0.4pt}")
        for para in entries:
            rendered = re.sub(r"Section (\d+\.\d+[a-z]?)",
                              r"\\hyperlink{sec\1}{Section \1}", tex(para))
            rendered = re.sub(r"^Solution (\d+\.\d+[a-z]?)",
                              r"\\hyperlink{sol\1}{\\textcolor{sea}{Solution \1}}", rendered)
            pages.append(rendered + r"\par")
        if i in (3, 6, 7, 9):
            pages.append(r"\end{multicols}")
            pages.append(r"\endgroup\bottomline")
        else:
            pages.append(r"\medskip")
    appendix = r"""\topline{REFERENCES AND NOTATION}
{\Large\bfseries Reading the formal arguments\par}
{\large\bfseries Conventions\par}
An index starts at zero. A natural number is written \texttt{Nat}, a bit \texttt{Bool}, a finite record \texttt{Condition} and an infinite record \texttt{Branch}. The notation \texttt{p[i]?} denotes optional lookup. In \texttt{p[i]}, Lean checks a proof that the index is in range.\par
The order points toward weaker information. In \texttt{Extends q p}, the stronger condition comes first. The expression \texttt{Fits x p} says that branch x agrees with the finite observations p. When reading \texttt{Hits x U}, look for one fitting prefix in U.\par
{\large\bfseries Proof routes\par}
\textbf{Decisions.} Sections 1.4 and 1.5 give restriction and tail completion. These lead to the test in 1.6 and the incompatible extensions in 1.7.\par
\textbf{Existence.} Sections 2.3–2.6 choose responses and read their limit. Section 2.7 explains why the family of requirements must be specified. Section 2.10 turns the branch into a filter.\par
\textbf{Reconstruction.} Sections 3.1–3.4 use directedness, unbounded lengths and weakening separately. The stopped filter in 3.5 tests the length hypothesis. Sections 3.8–3.10 translate the order convention to Mathlib.\par
\textbf{External lists.} Sections 4.2–4.5 distinguish coverage and accuracy. Section 4.8 encodes the requests and Section 4.13 combines existence with avoidance. For the limits of the model analogy, compare the diagonal argument in 4.11 with the two-branch example in 4.12.\par
\textbf{Local tests.} Use 5.2 to lift a local request, 5.6 for predensity and 5.11 for changing the order. The bounded quantifiers of 5.25–5.29 need separate interpretation.\par
\textbf{Names.} Follow the display in 6.4 to its quotient in 6.22. Read the branch in 7.13. Use 8.31 for truth in a fixed filter and 8.35–8.36 to test a fixed condition.\par
{\large\bfseries Further reading\par}
\href{https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/W/Basic.lean}{\textbf{Mathlib, W types.}} The tree eliminator used in Section 6.4 recurses on children. \href{https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/PSet.lean}{\textbf{Mathlib, pre-sets.}} Compare the equivalence test with membership and extensionality in Sections 6.2 and 6.6.\par
\href{https://karagila.org/files/Forcing-2023.pdf}{\textbf{Asaf Karagila, \emph{Lecture Notes: Forcing \& Symmetric Extensions}.}} Sections 2.1–2.2 address names and generic models. Section 3.1 places Cohen forcing in that setting. Compare the external test families in Chapters 8 and 9.\par
\href{https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Ideal.lean}{\textbf{Mathlib, \texttt{Mathlib.Order.Ideal}.}} The section on cofinal families supplies the ideal construction and the two membership results used in Section 3.10. \par
\href{https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Basic.lean}{\textbf{Mathlib, \texttt{Mathlib.SetTheory.ZFC.Basic}.}} See 6.22 for quotient membership and 7.1 for the presentation of a family.
\bottomline
\end{document}
"""
    source = "\n".join([head, *index, r"\end{multicols}\endgroup\bottomline", *pages, appendix])
    path = OUT / "Forcing.tex"
    path.write_text(source, encoding="utf-8")
    with tempfile.TemporaryDirectory() as work:
        env = {**os.environ, "SOURCE_DATE_EPOCH": "1798588800"}
        if tex_engine == "xelatex":
            command = ["xelatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
                       f"-output-directory={work}", str(path)]
            env["FORCE_SOURCE_DATE"] = "1"
            for _ in range(2):
                run = subprocess.run(command, capture_output=True, text=True, env=env)
                if run.returncode:
                    raise RuntimeError(run.stdout + run.stderr)
        else:
            run = subprocess.run(["tectonic", str(path), "--outdir", work, "--keep-logs"],
                                 capture_output=True, text=True, env=env)
            if run.returncode:
                raise RuntimeError(run.stdout + run.stderr)
        log = (Path(work) / "Forcing.log").read_text(encoding="utf-8", errors="replace")
        for line in log.splitlines():
            if "Overfull" in line or "Missing character" in line or "undefined references" in line:
                raise ValueError(line)
        from pypdf import PdfReader
        pdf = Path(work) / "Forcing.pdf"
        reader = PdfReader(str(pdf))
        if len(reader.pages) != guide_start + max(GUIDE_OFFSETS) + 1 or first != 8:
            dest = reader.named_destinations
            for number, expected in [*starts.items(),
                                     *((f"guide{i}", guide_start+GUIDE_OFFSETS[i-1])
                                       for i, _ in enumerate(study_guide(), 1))]:
                key = number if number.startswith("guide") else "sec" + number
                if key in dest:
                    seen = reader.get_destination_page_number(dest[key]) + 1
                    if seen != expected:
                        print(f"First shifted print anchor: {key}, expected {expected}, got {seen}")
                        break
            for label, page in (*starts.items(), *((f"guide{i}", guide_start+GUIDE_OFFSETS[i-1])
                                                        for i, _ in enumerate(study_guide(), 1))):
                if not (label.startswith("guide") or label.startswith("16.16")):
                    continue
                key = label if label.startswith("guide") else "sec" + label
                if key in dest:
                    print(f"Tail anchor {key}: wanted {page}, observed {reader.get_destination_page_number(dest[key]) + 1}")
            for i, leaf in enumerate(reader.pages[guide_start-1:], guide_start):
                tail = leaf.extract_text().splitlines()
                print(f"Guide page {i}: {len(tail)} lines, first {tail[:3]}, last {tail[-3:]}")
            for i, leaf in enumerate(reader.pages[:15], 1):
                words = leaf.extract_text().splitlines()
                print(f"Print page {i}: {len(words)} lines, {words[:4]}")
            raise ValueError(f"Unexpected print pagination: {len(reader.pages)}")
        for d in items:
            page = reader.pages[listings[d["number"]] - 1]
            if "".join(d["code"].split()) not in "".join(page.extract_text().split()):
                raise ValueError(f"Check print listing {d['number']}")
        (OUT / pdf.name).write_bytes(pdf.read_bytes())
        return len(reader.pages)

def evidence(items):
    names = [name for row in items for name in row["names"]]
    if names != [n for _, n in re.findall(PATTERN, SOURCE, re.M)] or len(set(names)) != len(names):
        raise ValueError("Check section and declaration boundaries")
    if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide)\b", SOURCE):
        raise ValueError("Unexpected proof dependency")
    checks = "import MathBooks.Forcing\n\nopen MathBooks.Forcing\n\n"
    checks += "".join(f"#print axioms MathBooks.Forcing.{name}\n" for name in names)
    AUDIT.write_text(checks, encoding="utf-8")
    subprocess.run(["lake", "build", "MathBooks.Forcing"], cwd=ROOT, check=True)
    lines = subprocess.check_output(["lake", "env", "lean", str(AUDIT)], cwd=ROOT, text=True)
    deps = {}
    reports = re.sub(r"\[[^\[\]]*\]", lambda m: " ".join(m[0].split()), lines)
    for line in reports.splitlines():
        match = re.fullmatch(r"'MathBooks.Forcing\.(\w+)' (?:does not depend on any axioms|"
                             r"depends on axioms: \[(.*?)\])", line)
        if not match:
            raise ValueError(line)
        used = match[2].split(", ") if match[2] else []
        if set(used) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(line)
        deps[match[1]] = used
    if list(deps) != names:
        raise ValueError("Incomplete axiom report")
    return deps


def inventory(items, deps):
    with (DRAFT / "obligations.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    scope = {item["number"]: set(item["names"]) for item in items}
    counts = {}
    seen = set()
    for row in rows:
        number = row["section"]
        names = row["declarations"].split()
        if not names or not set(names) <= scope[number]:
            raise ValueError(f"Unmatched obligation in {number}: {names}")
        if not row["statement"] or row["statement"] in seen:
            raise ValueError(f"Missing or duplicated obligation in {number}")
        seen.add(row["statement"])
        counts[number] = counts.get(number, 0) + 1
        row.update(id=f"F9.{number}.{counts[number]}", declarations=names)
    mapped = {name for row in rows for name in row["declarations"]}
    if mapped != set(deps):
        raise ValueError(f"Unmapped declarations: {set(deps) ^ mapped}")
    for item in items:
        if item["title"].startswith("Exercise."):
            for key in ["Problem", "Difficulty", "Conceptual hint", "Strategy", "Solution"]:
                if not any(p.startswith(f"**{key}.**") for p in item["paragraphs"]):
                    raise ValueError(f"Missing {key} in {item['number']}")
    return rows



def check_links(items):
    from pypdf import PdfReader

    html = (OUT / "index.html").read_text(encoding="utf-8")
    targets = re.findall(r'href="#([^"]+)"', html)
    ids = Counter(re.findall(r'\bid="([^"]+)"', html))
    for target in targets:
        if ids[target] != 1:
            raise ValueError(f"Unresolved reader anchor {target}")
    expected = [entry["number"] for entry in items if entry["title"].startswith("Exercise.")]
    indexed = [para.split()[1] for _, paras in study_guide()
               for para in paras if para.startswith("Solution ")]
    if indexed != expected:
        raise ValueError("Check solution index order and coverage")
    pdf = PdfReader(OUT / "Forcing.pdf")
    dest = pdf.named_destinations
    for row in items:
        index = starts[row["number"]] - 1
        number = row["number"]
        keys = ["sec" + number]
        if row["title"].startswith("Exercise."):
            keys.append("sol" + number)
        for key in keys:
            if pdf.get_destination_page_number(dest[key]) != index:
                raise ValueError(f"Wrong PDF target for {key}")
    for i, _ in enumerate(study_guide(), 1):
        expected = guide_start + GUIDE_OFFSETS[i-1] - 1
        if pdf.get_destination_page_number(dest[f"guide{i}"]) != expected:
            raise ValueError(f"Wrong guide destination {i}")
    links = [annotation.get_object()["/A"] for page in pdf.pages
             for annotation in (page["/Annots"] if "/Annots" in page else [])]
    if any(link["/D"] not in dest for link in links if link["/S"] == "/GoTo"):
        raise ValueError("Unresolved PDF link")
    print(f"{len(targets)} reader anchors and {len(links)} PDF links inspected")


def export(items, deps, tex_engine="tectonic"):
    OUT.mkdir(exist_ok=True)
    obligations = inventory(items, deps)
    digital(items, obligations, deps)
    page_count = typeset(items, tex_engine)
    check_links(items)
    write_audit(items, deps, obligations, page_count)


def write_audit(items, deps, obligations, page_count):
    files = [MODULE, OUT / "Forcing.pdf", OUT / "Forcing.epub", OUT / "index.html", OUT / "Forcing.tex"]
    kinds = {n: k for k, n in re.findall(PATTERN, SOURCE, re.M)}
    audit = dict(code="F9", title=BOOK, status="Chapter draft", pages=page_count,
                 target=510, mathlib=next(p["rev"] for p in json.loads(
                     (ROOT / "lake-manifest.json").read_text())["packages"] if p["name"] == "mathlib"),
                 toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                 sha256={p.name: sha256(p.read_bytes()).hexdigest() for p in files},
                 coverage=dict(scope="Explicitly inventoried obligations in this draft",
                               linked=len(obligations), inventoried=len(obligations),
                               independent_review=False, whole_volume_percent=None),
                 obligations=obligations,
                 sections=[dict(number=d["number"], title=d["title"], page=starts[d["number"]], listing_page=listings[d["number"]],
                                declarations={n: dict(kind=kinds[n], axioms=deps[n])
                                              for n in d["names"]})
                           for d in items])
    (OUT / "audit.json").write_text(json.dumps(audit, indent=2, ensure_ascii=False) + "\n",
                                    encoding="utf-8")
    print(f"{audit['pages']} pages, {len(kinds)} declarations, "
          f"{list(kinds.values()).count('theorem')} theorems")


def check_existing(items):
    """Check the stored editions. A fresh Lean replay is a separate build step."""
    from html import unescape
    from pypdf import PdfReader

    audit = json.loads((OUT / "audit.json").read_text(encoding="utf-8"))
    editions = [MODULE, *(OUT / name for name in
                ("Forcing.pdf", "Forcing.epub", "Forcing.tex", "index.html"))]
    if audit["sha256"] != {f.name: sha256(f.read_bytes()).hexdigest() for f in editions}:
        raise ValueError("An edition differs from its recorded digest")

    deps = {name: data["axioms"] for section in audit["sections"]
            for name, data in section["declarations"].items()}
    if list(deps) != [name for item in items for name in item["names"]]:
        raise ValueError("Check declaration order and coverage")
    if inventory(items, deps) != audit["obligations"]:
        raise ValueError("The audit does not match the obligation ledger")
    if any(set(used) - {"propext", "Classical.choice", "Quot.sound"} for used in deps.values()):
        raise ValueError("Unexpected recorded axiom")

    check_links(items)
    web = (OUT / "index.html").read_text(encoding="utf-8")
    if result_index(audit["obligations"], deps) not in web:
        raise ValueError("The mathematical index differs from the ledger")
    expected = [item["code"] for item in items]
    blocks = re.findall(r"<pre><code>(.*?)</code></pre>", web, re.S)
    if [unescape(block) for block in blocks] != expected:
        raise ValueError("A reader listing differs from the manuscript")
    with zipfile.ZipFile(OUT / "Forcing.epub") as book:
        blocks = ["".join(el.itertext()).strip() for f in sorted(book.namelist())
                  if f.endswith(".xhtml") for el in ET.fromstring(book.read(f)).iter()
                  if el.tag.endswith("}pre")]
        if blocks != expected:
            raise ValueError("An EPUB listing differs from the manuscript")

    pdf = PdfReader(OUT / "Forcing.pdf")
    if len(pdf.pages) != audit["pages"] or len(items) != len(audit["sections"]):
        raise ValueError("Pagination or section count differs from the audit")
    for row, item in zip(audit["sections"], items):
        i = starts[item["number"]]
        if row["listing_page"] != listings[item["number"]]:
            raise ValueError(f"Incorrect code page in {row}")
        if row["page"] != i or row["number"] != item["number"] or row["title"] != item["title"]:
            raise ValueError(f"Incorrect section metadata on page {i}")
        page = "".join(pdf.pages[row["listing_page"] - 1].extract_text().split())
        if "".join(item["code"].split()) not in page:
            raise ValueError(f"Check the printed proof on page {i}")
    print(f"Checked {len(items)} listings in HTML, EPUB and PDF, "
          f"{len(audit['obligations'])} links to the mathematical inventory "
          f"and {len(deps)} recorded declarations. Run the full build to replay Lean.")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="Verify existing artifacts without overwriting them or running Lean")
    parser.add_argument("--tex-engine", choices=("tectonic", "xelatex"), default="tectonic",
                        help="Use Tectonic or an installed XeLaTeX toolchain to render the same LaTeX")
    args = parser.parse_args()
    lessons = list(sections())
    if args.check:
        check_existing(lessons)
    else:
        export(lessons, evidence(lessons), args.tex_engine)
