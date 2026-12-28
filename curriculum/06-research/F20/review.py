"""Check book structure, cross-references, and fixed finite examples of F20.

Run with the standard library and PyMuPDF. Does not invoke EPUBCheck or Lean.
"""
from pathlib import Path
from html.parser import HTMLParser
from zipfile import ZipFile, ZIP_STORED
from xml.etree import ElementTree as ET
from fractions import Fraction
from itertools import product
from hashlib import sha256
from collections import Counter
import json, re, sys

import fitz

base = Path(__file__).resolve().parent


def unique(values):
    counts = Counter(values)
    duplicates = [x for x in counts if counts[x] > 1]
    assert not duplicates, duplicates[:4]


def epub():
    with ZipFile(base/'F20.epub') as z:
        assert z.testzip() is None
        unique(z.namelist())
        assert z.namelist()[0] == 'mimetype'
        assert z.getinfo('mimetype').compress_type == ZIP_STORED
        assert z.read('mimetype') == b'application/epub+zip'
        container = ET.fromstring(z.read('META-INF/container.xml'))
        path = container.find('.//{*}rootfile').get('full-path')
        opf = ET.fromstring(z.read(path))
        items = opf.findall('.//{*}item')
        unique(e.get('id') for e in items)
        unique(e.get('href') for e in items)
        by_id = {e.get('id'): e.get('href') for e in items}
        package = set(by_id.values())
        assert {'EPUB/'+n for n in package} == set(z.namelist())-{
            'mimetype', path, 'META-INF/container.xml'}
        spine = [by_id[s.get('idref')] for s in opf.findall('.//{*}itemref')]
        unique(spine)
        assert set(spine) == {n for n in package if n.endswith('.xhtml')}
        assert len([e for e in items if e.get('properties') == 'nav']) == 1
        docs = {n: ET.fromstring(z.read('EPUB/'+n)) for n in package
                if n.endswith(('.svg','.xhtml'))}
        ids = {}
        for n, doc in docs.items():
            anchors = [e.get('id') for e in doc.iter() if e.get('id')]
            unique(anchors)
            ids[n] = set(anchors)
        refs = 0
        for n in spine:
            for e in docs[n].iter():
                u = e.get('href') or e.get('src')
                if not u or u.startswith('https://'):
                    continue
                file, _, anchor = u.partition('#')
                file = file or n
                assert file in package and (not anchor or anchor in ids[file]), (n,u)
                refs += 1
                if e.tag.endswith('}img'):
                    assert e.get('alt', '').strip()
        print('EPUB spine documents, internal references:',len(spine),refs)
        return set().union(*(ids[n] for n in spine))


class Reader(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids, self.targets, self.code = [], [], []
        self.inside = False

    def handle_starttag(self,tag,attrs):
        fields = dict(attrs)
        if 'id' in fields:
            self.ids.append(fields['id'])
        if tag=='a' and fields.get('href','').startswith('#'):
            self.targets.append(fields['href'][1:])
        if tag=='img':
            assert fields.get('alt') and fields['src'].startswith('data:image/svg+xml;')
        if tag=='code':
            self.inside=True

    def handle_endtag(self,tag):
        if tag=='code':
            self.inside=False

    def handle_data(self,data):
        if self.inside:
            self.code.append(data)


def review():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    source = (base/'F20.lean').read_text(encoding='utf-8')
    m = json.loads((base/'edition.json').read_text())
    for n, digest in m['sha256'].items():
        assert sha256((base/n).read_bytes()).hexdigest() == digest, n
    reg = json.loads((base/'results.json').read_text())
    assert reg['sha256'] == m['sha256']['F20.lean']
    assert m['chapters']+1 == len(reg['chapters'])
    assert len(reg['proofs']) == m['named_proofs']
    unique(d['name'] for d in reg['proofs']+reg['definitions'])
    unique(d['id'] for d in reg['results'])
    unique(d['statement'] for d in reg['results'])
    ids = epub()
    h = Reader()
    h.feed((base/'F20.html').read_text(encoding='utf-8'))
    unique(h.ids)
    html_ids = set(h.ids)
    assert set(h.targets) <= html_ids
    print('HTML static internal links:', len(h.targets))
    strip = lambda s: ''.join(s.split())
    assert strip(''.join(h.code)) == strip(re.sub(r'/-!.*?-/', '',source,flags=re.S))
    items = {d['id']: d['category'] for d in reg['results']}
    problems = [d for d in reg['results'] if d['category']=='Exercise']
    assert len(problems)==m['exercises']==m['solutions']
    lines = source.splitlines()
    for d in reg['results']:
        ident = d['id']
        assert 'r'+ident in ids & html_ids
        assert lines[d['line']-1].startswith(d['category']+' '+ident+'.')
    for d in problems:
        assert d['line'] < d['hint'] < d['solution']
        assert lines[d['hint']-1].startswith('Hint.')
        assert lines[d['solution']-1].startswith('Solution.')
        assert d['related_lean'] and 'a'+d['id'] in ids & html_ids
    for tag, key in re.findall(
            r'\b(Lemma|Theorem|Corollary|Proposition|Exercise|Example|Definition) (\d+\.\d+)',source):
        assert items[key]==tag, (tag,key,items[key])
    assert re.findall(r'^Figure (\d+)\.',source,re.M)==['1','2','3','4','5']
    with fitz.open(base/'F20.pdf') as pdf:
        assert len(pdf)==m['pdf_pages']
        named=pdf.resolve_names()
        links = 0
        for page in pdf:
            txt = page.get_text()
            assert txt.strip() and '\ufffd' not in txt, page.number
            for lnk in page.get_links():
                if lnk['kind'] in (fitz.LINK_GOTO,fitz.LINK_NAMED):
                    assert 0 <= lnk['page'] < len(pdf)
                    if 'nameddest' in lnk:
                        assert named[lnk['nameddest']]['page']==lnk['page']
                    links+=1
        print('PDF pages, internal links:',len(pdf),links)
    sys.path.insert(0,str(base.parents[2]/'tools'))
    from research_proofs import proof_index
    assert proof_index(base)==m['named_proofs']
    print('Indexed full proofs:', m['named_proofs'])


def examples():
    # Diagonal indexing and the numeric trace from Chapter 11.
    def pos(i,s):
        d=i+s
        return d*(d+1)//2+i
    i=s=0
    ledger={(1,0),(1,1),(0,2)}
    trace=[]
    for t in range(10_000):
        assert pos(i,s)==t and i+s<=t
        first = (i,s) in ledger and all((i,u) not in ledger for u in range(s))
        trace.append(2*i if first else 2*t+1)
        i,s = (i+1,s-1) if s else (0,i+1)
    unique(trace)
    assert trace[:6]==[1,3,2,0,9,11]
    assert {a//2 for a in trace if a%2==0}=={0,1}
    # Enumerate all red/blue/blank two-by-three ledgers with no conflict.
    tested=0
    for z in product(range(3),repeat=6):
        if any(1 in z[i:i+3] and 2 in z[i:i+3] for i in (0,3)):
            continue
        tested+=1
        for n in range(36):
            reds = {i for i in range(2) for s in range(3)
                    if i<=2*n and s<=2*n and z[3*i+s]==1}
            def color(v):
                return int(v//3 not in reds) if v%3==1 else int(v%3==2)
            for k,b in enumerate(z):
                if not b:
                    continue
                i,s=divmod(k,3)
                u=3*pos(i,s)+2
                path=[0,u,3*i+1] if b==1 else [0,u,u+1,3*i+1]
                for a,c in zip(path,path[1:]):
                    assert i+s<=a+c
                    if max(a,c)<n:
                        assert color(a)!=color(c)
    assert tested==225
    # A finite grid of all possible first report times or absence in five rows.
    weights=[Fraction(1,2**(i+1)) for i in range(5)]
    assert sum(weights)==1-Fraction(1,32)
    for days in product([0,1,2,3,4,None],repeat=5):
        total=sum(w for d,w in zip(days,weights) if d is not None)
        for s in range(5):
            partial=sum(w for i,(w,d) in enumerate(zip(weights,days))
                        if i<=s and d is not None and d<=s)
            for i in range(s+1):
                if total<partial+weights[i]:
                    assert days[i] is None or days[i]<=s
    assert Fraction(45+1,64)<Fraction(5,8)+Fraction(1,8)==Fraction(48,64)
    print('Finite tests: 10000 positions, 225 compatible ledgers, 7776 weighted tables')


if __name__=='__main__':
    review()
    examples()
