"""Cross-link the checked fourth-year module, reader, PDF and EPUB."""
from html import escape
import json
from pathlib import Path
import shutil
import xml.etree.ElementTree as ET

import year4

BOOK = "ComplexAnalysis"
SOURCE = "https://github.com/AItoBit/math-books/blob/main/MathBooks/ComplexAnalysis.lean"
ROUTES = [
    ("First pass", [1, 2, 3, 4, 9, 10, 11]),
    ("Rigidity", [4, 6, 7, 8, 12, 13]),
    ("Series", [2, 4, 5, 8, 11]),
]


def routes(titles):
    rows = []
    for label, sequence in ROUTES:
        stops = "".join(f'<li><a href="{i}/">{i}. {escape(titles[i-1])}</a></li>'
                        for i in sequence)
        rows.append(f'<details><summary>{label}</summary><ol>{stops}</ol></details>')
    return '<section class="study-paths"><h2>Reading routes</h2>' + "".join(rows) + '</section>'


def illustrate(out, chapters):
    """Use the print figure titles as captions. Both web and EPUB consume the result."""
    result = list(chapters)
    for n in (1, 4, 6, 7, 9, 11):
        name = BOOK + (f"-{n}" if n > 1 else "") + ".svg"
        dst = out / "books" / name
        shutil.copyfile(year4.SEMESTER / "figures" / name, dst)
        cap = ET.parse(dst).getroot().findtext("{http://www.w3.org/2000/svg}title")
        if not cap:
            raise ValueError(f"Missing caption for {name}")
        figure = (f'<figure><img src="books/{name}" alt="{escape(cap)}">'
                  f'<figcaption>{escape(cap)}</figcaption></figure>')
        body = result[n-1]
        anchor = '<p class="workshop">' if n in (4, 6) else '<p class="exercise">' if n == 7 else '<p class="theorem">'
        cut = body.find(anchor) if n != 1 else -1
        if cut < 0:
            cut = 0
        result[n-1] = body[:cut] + figure + body[cut:]
    return result


def stage(out: Path, reports):
    """Fail on missing, stale or reordered entries. Use only actual Lean audit output."""
    target = out / "verification" / BOOK
    target.mkdir(parents=True, exist_ok=True)
    src = year4.source(BOOK)
    shutil.copyfile(src, target / src.name)
    s = src.read_text(encoding="utf-8")
    meta = json.loads((year4.SEMESTER / "edition.json").read_text(encoding="utf-8"))[BOOK]
    pages = meta["declarations"]
    rows = list(year4.DECL.finditer(s))
    names = [m[2] for m in rows]
    if names != list(pages) or set(names) != set(reports) or meta["source"] != year4.digest(src):
        raise ValueError("Check Complex Analysis source, PDF and Lean audit coverage")
    proofs = sum(m[1] in ("lemma", "theorem") for m in rows)
    html = [f"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Complex Analysis · Proof index</title>
<style>
body{{max-width:65rem;margin:3rem auto;padding:0 5%;font:1.04rem/1.6 system-ui;color:#162f43}}
h1,h2{{font:normal 2.45rem/1.15 Georgia,serif}}h2{{font-size:1.7rem;margin:2.5rem 0 .7rem}}
a{{color:#006d68;text-underline-offset:.18em}}p{{max-width:46rem}}
li{{padding:.72rem 0;border-bottom:1px solid #c4d7dc}}ul{{list-style:none;padding:0}}
small{{display:block;color:#425967}}code{{overflow-wrap:anywhere}}nav{{margin:1em 0}}
</style><main><nav><a href="../../read/complex-analysis/">Complex Analysis</a> ·
<a href="../../MathBooks/{BOOK}/">Verso</a> · <a href="{BOOK}.lean" download>Lean source</a> ·
<a href="../../year4-axioms.json">Axiom reports</a></nav>
<h1>Proof index</h1>
<p>{proofs} named proofs and {len(names)-proofs} definitions. Each entry links to the declaration
and its first printed page. The dependencies below come from Lean's transitive axiom report.
The check covers the formal statement. Read the chapter for the mathematical assumptions and scope.</p>
<small>Source SHA-256 <code>{meta['source']}</code></small>"""]
    for i, heading in enumerate(year4.HEADER.finditer(s), 1):
        first, end = meta["chapters"][i-1:i+1] if i < len(meta["chapters"]) else (meta["chapters"][-1], meta["verification"])
        html.append(f'<h2 id="chapter-{i}"><a href="../../read/complex-analysis/{i}/">{i}. {escape(heading[2])}</a></h2><ul>')
        for m in rows:
            kind, name = m.groups()
            page = pages[name]
            if not first <= page < end:
                continue
            line = s.count("\n", 0, m.start()) + 1
            if len(list(year4.HEADER.finditer(s, 0, m.start()))) != i:
                raise ValueError(f"Incorrect PDF chapter for {name}")
            axioms = escape(", ".join(reports[name]) or "none")
            html.append(f'<li id="{name}">{kind} <a href="{SOURCE}#L{line}"><code>{name}</code></a> · '
                        f'<a href="../../books/{BOOK}.pdf#page={page}">p. {page}</a>'
                        f'<small>Axioms · {axioms}</small></li>')
        html.append("</ul>")
    if sum(t.startswith("<li ") for t in html) != len(names):
        raise ValueError("Incomplete Complex Analysis index")
    (target / "index.html").write_text("\n".join(html) + "</main></html>\n", encoding="utf-8")
