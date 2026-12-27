"""Synchronize chapter links and proof pages after two passes of XeLaTeX."""
import json
import re
from pathlib import Path
from parse import src, source, ROOT, allitems, entries, HERE
from year2 import qualified

tex = Path('assets/Calculus.tex').read_text(encoding="utf-8")
slots = re.split(r'\\slot\{(\w+)\}', tex)
pages = dict(zip(slots[1::2], range(2, 2+len(slots)//2)))
if len(pages) != len(slots)//2:
    raise ValueError("Duplicate print label")
pages['cover'] = 1
assert pages['Verify'] == len(pages)
labels = ['M'+str(i) for i in range(1,15)] + ['Ch'+str(i) for i in range(1,11)] + ['U43','U44']
starts = [pages[k] for k in labels]
proofs = {}
for k, body in zip(slots[1::2], slots[2::2]):
    for name in re.findall(r'\\textcolor\{red\}\{(?:theorem|lemma)\}\\ ([\w]+)', body):
        lesson = sum(p <= pages[k] for p in starts)
        entry, = [e for e in entries if e.lesson == lesson and e.name == name]
        proofs[qualified('Manifolds', entry)] = pages[k]
assert len(proofs)==len(entries), (len(proofs),len(entries))
manifest = dict(pages=pages['Verify'],chapters=starts,results=proofs)
(ROOT/'tools/print-map/Manifolds.json').write_text(json.dumps(manifest,indent=2)+'\n')
it = iter(starts)
def change(m):
    p=next(it)
    return f'[Page {p}](books/Manifolds.pdf#page={p})'
body = re.sub(r'\[Page \d+\]\(books/Manifolds.pdf#page=\d+\)', change, src)
body = re.sub(r'(\[Verification and proof index\]\(books/Manifolds.pdf#page=)\d+',lambda m:m[1]+str(pages['Verify']),body)
source.write_text(body,encoding='utf-8')
url='https://aitobit.github.io/math-books/'
heads = list(re.finditer(r'^## (\d+)\. (.*)$',body,re.M))
links = [f"[{pages['Verify']} pages](Manifolds.pdf) · [Lean source](../../MathBooks/Manifolds.lean) · [Proof index]({url}verification/Manifolds/) · [Print instructions](manifolds/README.md)",'',
         '| Lesson | Reader | Verso | Printed page | Lean |','| --- | --- | --- | --- | --- |']
for h, pg in zip(heads, starts, strict=True):
    n=h[1]
    line=body[:h.start()].count('\n')+1
    links.append(f'| {n}. {h[2]} | [Read]({url}read/manifolds/{n}/) | [Verso]({url}MathBooks/Manifolds/?chapter={n}) | [p. {pg}](Manifolds.pdf#page={pg}) | [Source](../../MathBooks/Manifolds.lean#L{line}) |')
r=HERE.parent/'README.md'
s=r.read_text()
a=s.index('\n',s.index('## [Analysis on Manifolds]'))
b=s.index('\n## ',a)
r.write_text(s[:a]+'\n\n'+'\n'.join(links)+'\n'+s[b:])
aux=Path('assets/Calculus.aux')
if aux.exists() and aux.stat().st_size:
    real=dict(re.findall(r'\\newlabel{(\w+)}\{\{[^}]*\}\{(\d+)\}',aux.read_text()))
    assert all(int(real[k])==p for k,p in pages.items() if k!='cover'),"Typeset page numbers changed"
print(len(proofs), 'proofs across', len(pages), 'pages', starts)
