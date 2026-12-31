"""Rebuild pilot PDF and EPUB editions. Requires pandoc and weasyprint."""
import json
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
books = json.loads((ROOT / 'geometry-editions.json').read_text())
for code, book in books.items():
    draft = ROOT / book['path'] / 'draft'
    chapter = (draft / 'chapters/01.md').read_text()
    lean = (ROOT / (book['module'] + '.lean')).read_text()
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        source = tmp / 'edition.md'
        source.write_text(chapter + '\n## Lean 4 source\n\n```\n' + lean + '\n```\n')
        args = ['pandoc', str(source), '--standalone', '--metadata',
                'title=' + book['title'] + ' — Lean study edition', '--metadata',
                'author=AItoBit Mathematics Study Editions', '--metadata', 'lang=en']
        subprocess.run(args + ['-o', str(tmp / 'edition.html')], check=True)
        subprocess.run(['weasyprint', str(tmp / 'edition.html'),
                        str(draft / 'print' / f'{code}.pdf')], check=True)
        subprocess.run(args + ['-o', str(draft / f'{code}.epub')], check=True)
