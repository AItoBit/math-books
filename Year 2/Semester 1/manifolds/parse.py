"""Read the print edition from the executable Verso manuscript."""
from pathlib import Path
import re, json, os, sys
HERE = Path(__file__).resolve().parent
os.chdir(HERE)
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
from print_year2 import sections
from year2 import inspect
source = ROOT / 'MathBooks/Manifolds.lean'
src = source.read_text(encoding="utf-8")
entries = inspect("Manifolds", src)
models, chapters = src.split("end MathBooks.Manifolds", 1)
lessons = sections(models)[2]
keys = json.loads(Path('terms.json').read_text())
units, pre, works, allitems = {}, {}, {}, []
def unpack(t):
    return re.sub(r'\$(\x60)(.*?)\x60',lambda m:'$'+m[2]+'$',
           re.sub(r'\$\$\x60(.*?)\x60',lambda m:r'\['+m[1]+r'\]',t))

for n, ch in enumerate(re.split(r'(?=/-!\n## \d+\. )',chapters)[1:],1):
    lead, *segments = ch.strip().split('/-!')[1:]
    pre[n] = lead.split('-/',1)[1].strip()
    for block in segments:
        text, code = block.split('-/',1)
        if 'Verification and proof index' in text:
            continue
        code = code.split('end Atlas.')[0].strip()
        parts = [unpack(x) for x in text.strip().split('\n\n')]
        meta = {}
        if parts[0].startswith('### Unit '):
            u, title = parts.pop(0)[9:].split('. ',1)
            u = int(u)
            units[u] = dict(c=n,title=title,key=keys[u-1],intro=parts.pop(0),items=[])
        if not re.match(r'^(Lemma|Theorem|Exercise|Example|Workshop)\. ', parts[0]):
            meta['intro'] = parts.pop(0)
        kind, name = parts.pop(0).split('. ',1)
        meta.update(kind=kind,title=name,claim=parts.pop(0),u=u,c=n,code=code)
        if parts[0].startswith("Hint. "):
            meta['hint'] = parts.pop(0)[6:]
        assert len(parts)==2 and parts[-1].startswith('Scope. '),parts
        meta.update(proof=parts[0].split('. ',1)[1],scope=parts[1][7:],
                    name=re.search(r'^(?:theorem|lemma) (\S+)',code,re.M)[1])
        allitems.append(meta)
        if kind=='Workshop':
            works[n] = meta
        else:
            units[u]['items'].append(meta)
assert [v['name'] for v in allitems]==[e.name for e in entries if e.lesson>14]
assert len(units)==44 and len(works)==9
