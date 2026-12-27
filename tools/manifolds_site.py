"""Publish the Manifolds declaration index from the live Year 2 axiom audit."""
from collections import defaultdict
from html import escape
from zipfile import ZipFile, ZIP_DEFLATED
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
    # Keep the manuscript at its original module path to preserve namespaces.
    with ZipFile(index / "Manifolds.zip", "w", ZIP_DEFLATED) as z:
        for path in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "MathBooks/Manifolds.lean"]:
            z.write(ROOT / path, "Manifolds/" + path)
        z.write(index / "proofs.json", "Manifolds/proofs.json")
        z.writestr("Manifolds/MathBooks.lean", "import MathBooks.Manifolds\n")
        z.writestr("Manifolds/Audit.lean", "import MathBooks.Manifolds\n\n" +
                   "".join(f"#print axioms {name}\n" for name in checked))
        z.writestr("Manifolds/README.md", """# Analysis on Manifolds

Install Lean via elan. The first build needs an internet connection to fetch the
toolchain and the dependencies pinned in the manifest. Run these commands in
the extracted Manifolds directory.

~~~sh
lake exe cache get
lake build MathBooks.Manifolds
lake env lean Audit.lean
~~~

Compare the reported dependencies with proofs.json. The file maps each result
to its lesson, source line and page in the printed edition. See the [reader](https://aitobit.github.io/math-books/read/manifolds/) for the English lessons.
""")
    html = ['''<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Analysis on Manifolds · Proof index</title>
<style>body{font:1rem/1.6 system-ui;color:#162f42;max-width:70rem;margin:3vw auto;padding:1rem}
a{color:#00685b} h1,h2{font-family:Georgia,serif}h2{margin:2em 0 0}
table{width:100%;border-collapse:collapse;font-size:.95rem}th,td{text-align:left;padding:.6em;border-bottom:1px solid #cedbdd}
div{overflow:auto}td:nth-child(2){min-width:16em}code{overflow-wrap:anywhere}nav{margin-bottom:1em}
</style><main><nav><a href="../../read/manifolds/">Book</a> ·
<a href="../../MathBooks/Manifolds/">Verso</a> · <a href="Manifolds.lean" download>Lean source</a> ·
<a href="Manifolds.zip">Lean project</a> · <a href="proofs.json">Audit data</a></nav><h1>Analysis on Manifolds</h1>''',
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
    # Insert the same vector diagrams before the reader and EPUB extracts
    # are made. The regular reader resolves links relative to the site root.
    artwork = ROOT / "web/manifolds"
    captions = json.loads((artwork / "captions.json").read_text(encoding="utf-8"))
    article = out / "MathBooks/Manifolds/index.html"
    markup = article.read_text(encoding="utf-8")
    (out / "books").mkdir(exist_ok=True)
    for n, caption in enumerate(captions, 1):
        figure = f"Manifolds-{n}.svg"
        shutil.copyfile(artwork / f"f{n}.svg", out / "books" / figure)
        alt = escape(caption, quote=True)
        block = (f'<figure><img src="books/{figure}" alt="{alt}" '
                 'style="max-width:100%;height:auto">'
                 f'<figcaption>{escape(caption)}</figcaption></figure>')
        marker = f'books/Manifolds.pdf#page={pages[15+n]}'
        # Match the page paragraph, avoiding the repeated chapter navigation.
        pattern = r'(<p>\s*<a\b[^>]*href="' + re.escape(marker) + r'"[^>]*>[^<]+</a>\s*</p>)'
        markup, count = re.subn(pattern, lambda m: m[0] + block, markup, count=1)
        if count != 1:
            raise ValueError(f"Missing printed page marker {marker}")
    article.write_text(markup, encoding="utf-8")
