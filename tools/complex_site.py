"""Stage the complex-plane proof index and check that every result reaches the reader."""
from collections import Counter
from html import escape, unescape
from pathlib import Path
import re

from complex_index import guide
from complex_figures import NOTES, illustrate
from year2 import HEADING, inspect, read

MODULE = "ComplexPlane"
SOURCE = "https://github.com/AItoBit/math-books/blob/main/MathBooks/ComplexPlane.lean"


def stage(out: Path, deps):
    src = read(MODULE)
    entries = inspect(MODULE, src)
    chapters = list(HEADING.finditer(src))
    target = out / "verification" / MODULE
    target.mkdir(exist_ok=True, parents=True)
    (target / "ComplexPlane.lean").write_text(src, encoding="utf-8")
    page = ['''<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>The Complex Plane · Proof index</title>
<style>body{font:1.04rem/1.6 system-ui;color:#153547;background:#f9fbfc;max-width:56rem;
margin:2rem auto;padding:0 1.25rem 5rem}a{color:#304ba0;text-underline-offset:.2em}
h1,h2{font-family:Georgia,serif;line-height:1.2}h2{margin-top:2em}li{padding:.35em 0}
small{display:block;color:#385663}code{overflow-wrap:anywhere}
nav{display:flex;flex-wrap:wrap;gap:.8em}section{border-bottom:1px solid #c6d4d8}
</style></head><body><main>
<nav><a href="../../read/complex-plane/">Contents</a>
<a href="../../MathBooks/ComplexPlane/">Verso</a>
<a href="../../books/ComplexPlane.pdf">PDF</a>
<a href="ComplexPlane.lean" download>Lean source</a></nav>
<h1>The Complex Plane</h1>''',
            f'<p>{len(entries)} results in {len(chapters)} lessons. Each name opens its declaration. '
            'The line below it gives the transitive dependencies reported by '
            '<code>#print axioms</code>. Lean checks the formal statements. '
            'Read each scope note before applying a result.</p>',
            '<p>To reproduce the checks with Lean 4.36.0, run '
            '<code>python tools/year2.py</code> from the repository root.</p><nav>']
    page.extend(f'<a href="#chapter-{h[1]}">{h[1]}</a>' for h in chapters)
    page.extend(['</nav>', guide(entries)])
    for h in chapters:
        n = int(h[1])
        page.append(f'<section id="chapter-{n}"><h2>{n}. {escape(h[2])}</h2>'
                    f'<nav><a href="../../read/complex-plane/{n}/">Read lesson</a>'
                    f'<a href="../../MathBooks/ComplexPlane/?chapter={n}">Verso</a></nav><ul>')
        for e in entries:
            if e.lesson != n:
                continue
            axioms = ", ".join(deps[f"MathBooks.ComplexPlane.{e.name}"]) or "none"
            page.append(f'<li id="{e.name}">{e.kind} · <a href="{SOURCE}#L{e.line}">'
                        f'<code>{escape(e.name)}</code></a><small>{escape(axioms)}</small></li>')
        page.append('</ul><a href="#">Back to top</a></section>')
    page.append('</main></body></html>')
    (target / "index.html").write_text("\n".join(page), encoding="utf-8")
    illustrate(out)


def check(chapters):
    entries = inspect(MODULE, read(MODULE))
    for n, chapter in enumerate(chapters, 1):
        wanted = [e for e in entries if e.lesson == n]
        found = re.findall(r'<pre><code>theorem\s+([\w]+)', unescape(chapter))
        if found != [e.name for e in wanted]:
            raise ValueError(f"Check theorem order in complex lesson {n}: {found}")
        practice = sum(e.kind in {"Workshop", "Exercise"} for e in wanted)
        counts = Counter(re.findall(r'<details class="(solution|hint|proof)">', chapter))
        if (counts["solution"] != practice or counts["hint"] != practice
                or counts["proof"] + practice != len(wanted)
                or chapter.count('class="plane-figure"') != int(n in NOTES)):
            raise ValueError(f"Check reader content in complex lesson {n}: {counts}")
