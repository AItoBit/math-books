"""Check book structure, cross-references, and fixed finite examples of F22.

Run with the standard library and PyMuPDF. Does not invoke EPUBCheck or Lean.
"""
from pathlib import Path
from html.parser import HTMLParser
from zipfile import ZipFile, ZIP_STORED
from xml.etree import ElementTree as ET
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
    with ZipFile(base/'F22.epub') as z:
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
    source = (base/'F22.lean').read_text(encoding='utf-8')
    m = json.loads((base/'edition.json').read_text())
    for n, digest in m['sha256'].items():
        assert sha256((base/n).read_bytes()).hexdigest() == digest, n
    reg = json.loads((base/'results.json').read_text())
    assert reg['sha256'] == m['sha256']['F22.lean']
    assert m['chapters']+1 == len(reg['chapters'])
    assert len(reg['proofs']) == m['named_proofs']
    unique(d['name'] for d in reg['proofs']+reg['definitions'])
    unique(d['id'] for d in reg['results'])
    unique(d['statement'] for d in reg['results'])
    ids = epub()
    h = Reader()
    h.feed((base/'F22.html').read_text(encoding='utf-8'))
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
            r'\b(Lemma|Theorem|Corollary|Proposition|Exercise|Example|Counterexample|Definition) (\d+\.\d+)',source):
        assert items[key]==tag, (tag,key,items[key])
    assert re.findall(r'^Figure (\d+)\.',source,re.M)==list(map(str,range(1,m['figures']+1)))
    with fitz.open(base/'F22.pdf') as pdf:
        assert len(pdf)==m['pdf_pages']==m['target_pdf_pages']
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
    # Check the adversarial construction under varying positive durations.
    tested=0
    for ds in product(range(1,5),repeat=5):
        addresses=[0]
        for d in ds:
            addresses.append(addresses[-1]+d)
        readings=[sum(n<=i for i in addresses[:-1]) for n in addresses]
        assert readings==[5,4,3,2,1,0]
        tested+=1
    # Chapter 18. Two independent early successes need not intersect.
    q=lambda t,n,d:(n<=t)==(n+d<=t)
    assert [n for n in range(3) if q(0,n,1) and q(1,n,1)]==[2]
    # Chapters 24, 25 and 28. Recompute both schedules from raw requests.
    def stages(req,hit,s):
        b=0
        for _ in range(s):
            l=max(req(n) for n in range(b+1))
            b=max(b+1,hit(l,b+1))
        return b
    assert stages(lambda n:n+1,lambda l,a:l+a,3)==14
    assert stages(lambda n:n+1,lambda l,a:l+a,4)==30
    assert stages(lambda n:2,max,7)==8
    # Seven switches. Exhaust all label pairs and agreement lengths.
    streams=list(product([0,1],repeat=7))
    for k in range(8):
        codes={x:sum(t<<i for i,t in enumerate(reversed(x[:k]))) for x in streams}
        assert set(codes.values())==set(range(2**k))
        for x,y in product(streams,repeat=2):
            assert (codes[x]==codes[y])==(x[:k]==y[:k])
    # The sharp price of a duration rule for all one-drop records.
    # Delays beyond the largest tested endpoint are indistinguishable here.
    games=0
    for g in product(range(5),repeat=5):
        optimum=min(n+d for n,d in enumerate(g))
        actual=next(b for b in range(5)
            if all(any(q(t,n,g[n]) for n in range(b+1)) for t in range(10)))
        assert actual==optimum
        games+=1
    print('Runs, stream comparisons and timing games:',tested,8*len(streams)**2,games)


if __name__=='__main__':
    review()
    examples()
