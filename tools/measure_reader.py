"""Link the printed Lean index, source declarations and current axiom report."""

from html import escape
import json
from pathlib import Path
import re
import shutil

from year4 import DECL, HEADER, SEMESTER, ALLOWED, source

MODULE = "MeasureIntegration"


def annotate(out: Path, chapters: list[str]):
    for n in (1, 2, 3, 5, 8):
        name = MODULE + (f"-{n}" if n > 1 else "") + ".svg"
        src = SEMESTER / "figures" / name
        shutil.copyfile(src, out / "books" / name)
        title = re.search(r"<title>(.*?)</title>", src.read_text(encoding="utf-8"))[1]
        chapters[n-1] = (f'<figure><img src="books/{name}" alt="{title}">'
                         f'<figcaption>{title}</figcaption></figure>' + chapters[n-1])


def publish(out: Path):
    report = json.loads((out / "year4-axioms.json").read_text(encoding="utf-8"))[MODULE]
    raw = source(MODULE).read_text(encoding="utf-8")
    index = json.loads((SEMESTER / "measure-index.json").read_text(encoding="utf-8"))
    chapter = 0
    proofs = 0
    records = []
    sections = []
    # Keep offsets and line numbers when dropping comments.
    code = re.sub(r"/-.*?-/|--[^\n]*", lambda m: "\n" * m[0].count("\n"), raw, flags=re.S)
    locations = {m[2]: (m[1], code.count("\n", 0, m.start()) + 1) for m in DECL.finditer(code)}
    if set(locations) != set(report) or list(locations) != [row[2] for row in index]:
        raise ValueError("The print and Lean declaration lists for Measure and Integration differ")
    titles = dict(HEADER.findall(raw))
    for n, kind, name, page in index:
        actual, line = locations[name]
        if kind != actual or set(report[name]) - ALLOWED:
            raise ValueError(f"Check declaration {name}")
        if chapter != n:
            chapter = n
            if sections:
                records.append("</tbody></table></section>")
            title = escape(titles[str(n)])
            sections.append(f'<a href="#chapter-{n}">{n}</a>')
            records.append(f'<section id="chapter-{n}"><h2>{n}. {title}</h2>'
                           f'<a href="../../read/measure-integration/{n}/">Read chapter {n}</a>'
                           f' · <a href="../../MathBooks/{MODULE}/?chapter={n}">Verso</a>'
                           '<table><thead><tr><th>Kind</th><th>Lean source</th><th>PDF</th>'
                           '<th>Axiom dependencies</th></tr></thead><tbody>')
        proofs += kind in ("theorem", "lemma")
        axioms = escape(", ".join(report[name]) or "None")
        records.append(f'<tr><td>{kind}</td><td><a href="https://github.com/AItoBit/math-books/'
                       f'blob/main/MathBooks/{MODULE}.lean#L{line}"><code>{escape(name)}</code></a></td>'
                       f'<td><a href="../../books/{MODULE}.pdf#page={page}">{page}</a></td>'
                       f'<td>{axioms}</td></tr>')
    records.append("</tbody></table></section>")
    dest = out / "verification" / MODULE
    dest.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source(MODULE), dest / f"{MODULE}.lean")
    (dest / "index.html").write_text(f"""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Measure and Integration · Proof index</title>
<style>
:root{{color-scheme:light dark;--accent:light-dark(#00675d,#8cdbca)}}
body{{margin:3rem auto;max-width:65rem;padding:0 1rem;font:1rem/1.5 system-ui}}
h1,h2{{font:normal 2.4rem Georgia,serif}} h2{{font-size:1.55rem;margin:2.5rem 0 .4rem}}
table{{width:100%;margin:1rem 0;border-collapse:collapse;font-size:.95rem}}
a{{color:var(--accent);text-underline-offset:.18em}}
th,td{{padding:.5rem;text-align:left;border-bottom:1px solid #88999988}}
nav{{display:flex;gap:.45rem;flex-wrap:wrap}} nav a{{padding:.25rem .55rem;border:1px solid #8997;border-radius:.2rem}}
section{{overflow-x:auto}}code{{overflow-wrap:anywhere}}section:target h2{{color:var(--accent)}}
</style>
<a href="../../read/measure-integration/">Measure and Integration</a> ·
<a href="{MODULE}.lean" download>Lean source</a> · <a href="../../year4-axioms.json">Axiom report</a>
<h1>Proof index</h1>
<p>{proofs} named proofs and {len(index)-proofs} supporting declarations. Select a name to open its
source line or a page number to open the corresponding PDF listing.</p>
<p>The build checks the type and transitive axiom dependencies of each declaration. To repeat the
checks with the pinned toolchain, run <code>python3 tools/year4.py</code> from the project root.
The check covers the formal statements. Read the English proofs alongside each chapter’s scope note.</p>
<nav aria-label="Jump to chapter">{' '.join(sections)}</nav>
{''.join(records)}</html>
""", encoding="utf-8")
