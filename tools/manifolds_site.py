"""Publish the Manifolds declaration index from the live Year 2 axiom audit."""
from collections import defaultdict
from html import escape
from pathlib import Path
import json
import re
import shutil

from year2 import ROOT, qualified, read

MAP = ROOT / "tools/print-map/Manifolds.json"
MANUSCRIPT = ROOT / "MathBooks/Manifolds.lean"


def stage(out, results):
    courses, audit = results
    info = json.loads(MAP.read_text(encoding="utf-8"))
    index = out / "verification/Manifolds"
    index.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(MANUSCRIPT, index / MANUSCRIPT.name)
    source = read("Manifolds")
    heads = re.findall(r"^## [0-9]+\. (.*)", source, re.M)
    pages = [int(p) for p in re.findall(r"books/Manifolds.pdf#page=(\d+)", source)]
    if pages != [1, 2, *info["chapters"], info["pages"]]:
        raise ValueError("Check Manifolds PDF links against the typeset edition")
    chapters = defaultdict(list)
    checked = {}
    for entry in courses["Manifolds"]:
        name = qualified("Manifolds", entry)
        page = info["results"][name]
        ch = entry.lesson
        if not pages[ch+1] <= page < pages[ch+2]:
            raise ValueError(f"{name} printed outside its lesson")
        checked[name] = dict(page=page, line=entry.line, kind=entry.kind,
                             lesson=ch, axioms=audit[name])
        src = f"https://github.com/AItoBit/math-books/blob/main/MathBooks/Manifolds.lean#L{entry.line}"
        axioms = escape(", ".join(audit[name]) or "none")
        chapters[ch].append(f'<tr><td>{entry.kind}</td><td><a href="{src}">'
                            f'<code>{escape(name)}</code></a></td><td><a href="../../books/'
                            f'Manifolds.pdf#page={page}">{page}</a></td><td>{axioms}</td></tr>')
    if checked.keys() != info["results"].keys() or len(chapters) != len(heads):
        raise ValueError("Stale Manifolds result list")
    (index / "proofs.json").write_text(json.dumps(checked, indent=2) + "\n", encoding="utf-8")
    html = ['''<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Analysis on Manifolds · Proof index</title>
<style>body{font:1rem/1.6 system-ui;color:#162f42;max-width:70rem;margin:3vw auto;padding:1rem}
a{color:#00685b} h1,h2{font-family:Georgia,serif}h2{margin:2em 0 0}
table{width:100%;border-collapse:collapse;font-size:.95rem}th,td{text-align:left;padding:.6em;border-bottom:1px solid #cedbdd}
div{overflow:auto}td:nth-child(2){min-width:16em}code{overflow-wrap:anywhere}nav{margin-bottom:1em}
</style><main><nav><a href="../../read/manifolds/">Book</a> ·
<a href="../../MathBooks/Manifolds/">Verso</a> · <a href="Manifolds.lean" download>Lean source</a> ·
<a href="proofs.json">Audit data</a></nav><h1>Analysis on Manifolds</h1>''',
            f'<p>{len(checked)} named results checked with Lean 4.36.0. Select a declaration to read its '
            'hypotheses and proof. The final column lists the transitive axiom dependencies returned '
            'by Lean. The check covers the formal statements. Prose and diagrams require separate review.</p>',
            '<ol>']
    html.extend(f'<li><a href="#chapter-{i}">{escape(h)}</a></li>' for i, h in enumerate(heads, 1))
    html.append('</ol>')
    for i, h in enumerate(heads, 1):
        html.append(f'<section id="chapter-{i}"><h2>{i}. {escape(h)}</h2>'
                    f'<nav><a href="../../read/manifolds/{i}/">Read</a> · '
                    f'<a href="../../MathBooks/Manifolds/?chapter={i}">Inspect in Verso</a></nav>'
                    '<div><table><thead><tr><th>Kind</th><th>Declaration</th><th>Page</th>'
                    '<th>Axioms</th></tr></thead><tbody>')
        html.extend(chapters[i])
        html.append('</tbody></table></div></section>')
    (index / "index.html").write_text("\n".join(html) + "</main></html>\n", encoding="utf-8")

