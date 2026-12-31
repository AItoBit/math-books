"""Stage the geometry pilots beside their Verso pages in the reading site."""
import html
import json
import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / '.lake/build/literate-html'
BOOKS = json.loads((ROOT / 'geometry-editions.json').read_text())
dest = OUT / 'geometry-editions'
dest.mkdir(parents=True, exist_ok=True)
rows = []
for code, book in sorted(BOOKS.items(), key=lambda item: int(item[0][1:])):
    folder = ROOT / book['path'] / 'draft'
    target = dest / code
    target.mkdir(exist_ok=True)
    for source, name in [(folder / 'print' / f'{code}.pdf', f'{code}.pdf'),
                         (folder / f'{code}.epub', f'{code}.epub'),
                         (ROOT / (book['module'] + '.lean'), f'{code}.lean')]:
        shutil.copyfile(source, target / name)
    verso = '../' + book['module'] + '/'
    rows.append(f'<li><strong>{code} · {html.escape(book["title"])}</strong> '
                f'<a href="../{book["module"]}/">Verso</a> · '
                f'<a href="{code}/{code}.pdf">PDF</a> · '
                f'<a href="{code}/{code}.epub">EPUB</a> · '
                f'<a href="{code}/{code}.lean">Lean</a></li>')
page = """<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Geometry study editions</title>
<style>body{max-width:52rem;margin:3rem auto;padding:0 1rem;font:1.1rem/1.6 Georgia,serif}li{margin:.8rem 0}a{color:#176580}</style>
<h1>Geometry study editions</h1>
<p>Introductory pilots with selected Lean proofs. Full formalization remains in progress.</p>
<p>Based on topics in Duc-Tam Nguyen’s Math 3.0 (2026), under
<a href="https://creativecommons.org/licenses/by-nc-sa/4.0/">CC BY-NC-SA 4.0</a>.</p>
<ul>""" + ''.join(rows) + '</ul></html>'
(dest / 'index.html').write_text(page)
