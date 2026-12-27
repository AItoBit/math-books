"""Parse the shared English/Lean manuscripts and audit their named declarations."""
import json
from pathlib import Path
import re
from year4 import ROOT, source

COURSES = {
    "Discrete": (1, "Discrete_Mathematics_with_Lean_4.pdf", 15, 94, 188),
}
ITEM = re.compile(r'^(Theorem|Exercise|Example|Lemma|Definition) ([\d.]+)\. (.+)')
DECL = re.compile(r'^(def|abbrev|structure|inductive|theorem|lemma) +(\w+)', re.M)
DIR = ROOT / 'Year 1' / 'Semester 1' / 'discrete'


def pdf(m):
    sem, name, *_ = COURSES[m]
    return ROOT / 'Year 1' / f'Semester {sem}' / name


def info(m):
    return json.loads((DIR / (m + '.json')).read_text(encoding='utf-8'))


def manuscript(m):
    """Match the complete code after each item to its prose in source order."""
    src = source(m).read_text(encoding='utf-8')
    chapters = [{'title':m, 'text':[], 'units':[]}]
    names = {}
    ns = ''
    item = None
    section = None
    for part in re.finditer(r'(/-!.*?-/)|((?:(?!/-!).)+)', src, re.S):
        if part[1]:
            for para in part[1][3:-2].strip().split('\n\n'):
                p = ' '.join(para.split()).replace('\\','')
                if not p or p.startswith(('# ', '[')):
                    continue
                if p.startswith('## '):
                    num, t = p[3:].split('. ',1)
                    assert int(num) == len(chapters)
                    chapters.append(dict(title=t, text=[], units=[]))
                    section = item = None
                elif p.startswith('### '):
                    section = dict(title=p[4:], blocks=[])
                    chapters[-1]['units'].append(section)
                    item = None
                elif p.startswith('Scope. '):
                    chapters[-1]['scope'] = p[7:]
                elif section is None:
                    chapters[-1]['text'].append(p)
                elif hit := ITEM.match(p):
                    item = dict(kind=hit[1], number=hit[2], prompt=hit[3], paragraphs=[], code=[])
                    section['blocks'].append(item)
                elif item is not None and not item['code']:
                    item['paragraphs'].append(p)
                else:
                    section['blocks'].append(p)
                    item = None
        else:
            body = part[2]
            if re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|opaque|example)\b',body):
                raise ValueError(f'Untrusted or anonymous proof in {m}')
            starts = list(re.finditer(r'^(?:namespace |end |def |theorem |abbrev |lemma |structure |inductive )',body,re.M))
            for i, marker in enumerate(starts):
                chunk = body[marker.start():starts[i+1].start() if i+1<len(starts) else len(body)].strip()
                if chunk.startswith('namespace '):
                    ns = chunk.split()[1]
                    continue
                if chunk.startswith('end '):
                    ns = ''
                    continue
                t, name = DECL.match(chunk).groups()
                full = ns + '.' + name
                if not ns or full in names:
                    raise ValueError(full)
                line = src.count('\n',0,part.start()+marker.start()) + 1
                entry = dict(chapter=len(chapters)-1, line=line, category=t,
                             role=item['kind'] if item else 'Definition',
                             item=item['number'] if item else '', text=chunk)
                names[full] = entry
                if item:
                    item['code'].append(full)
                elif t == 'theorem':
                    raise ValueError(f'{full} needs a numbered statement')
                else:
                    chapters[-1].setdefault('definitions',[]).append(full)
                    if section:
                        section['blocks'].append(dict(declaration=full))
    _,_,nc,nu,ne = COURSES[m]
    units = [u for c in chapters for u in c['units']]
    items = [b for u in units for b in u['blocks'] if isinstance(b,dict) and 'kind' in b]
    assert len(chapters)==nc+1 and len(units)==nu
    assert len({b['number'] for b in items})==len(items)
    hints = []
    for b in items:
        assert len(b['code'])==1 and b['paragraphs'], b
        if b['kind'] != 'Definition':
            assert names[b['code'][0]]['category']=='theorem'
        if b['kind']=='Exercise':
            assert [s.split()[0] for s in b['paragraphs']]==['Hint.', 'Solution.'],b
            hints.append(b['paragraphs'][0])
        if b['kind'] in ('Theorem','Lemma'):
            assert b['paragraphs'][0].startswith('Proof. '),b
        if b['kind']=='Example':
            assert b['paragraphs'][0].startswith('Solution. '),b
    assert len(set(hints))==len(hints)==ne
    assert len(DECL.findall(src))==len(names)
    return chapters,names

