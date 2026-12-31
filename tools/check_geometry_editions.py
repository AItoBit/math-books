"""Audit the transitive axioms of every named pilot theorem after lake build."""
import json
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
books = json.loads((ROOT / 'geometry-editions.json').read_text())
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
lines, names = [], []
for code, book in books.items():
    source = (ROOT / (book['module'] + '.lean')).read_text()
    if re.search(r'\b(sorry|admit|axiom)\b', source):
        raise SystemExit(f'Unfinished declaration in {code}')
    lines.append('import ' + book['module'].replace('/', '.'))
    for name in re.findall(r'^theorem (\w+)', source, re.M):
        names.append(f'MathBooks.Graduate.{code}.{name}')
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / 'Audit.lean'
    path.write_text('\n'.join(lines + ['#print axioms ' + n for n in names]) + '\n')
    result = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=ROOT,
                            text=True, capture_output=True, check=True)
    found = set()
    for line in result.stdout.splitlines():
        match = re.match(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if match:
            found.add(match[1])
            axioms = set(filter(None, (match[2] or '').split(', ')))
            if axioms - allowed:
                raise SystemExit(f'{match[1]} uses {axioms - allowed}')
    if found != set(names):
        raise SystemExit(f'Missing audit results: {set(names) - found}')
print(f'Audited {len(names)} theorems')
