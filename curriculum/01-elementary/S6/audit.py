"""Check the exact manuscript, all proof dependencies and the reading copies."""
from publish import *
from collections import Counter
from urllib.parse import unquote
import posixpath
lean=os.environ.get("LEAN","lean")
theorems=[]
cat=None
for i,l in enumerate(src.splitlines(),1):
    if l.startswith('namespace S6.'):cat=l.split()[1]
    if l.startswith('theorem '):theorems.append((cat+'.'+l.split()[1],i))
def coverage():
    """Check both directions of the map between the prose and the formal declarations."""
    seq=[]
    chapter=0
    scope=None
    active=None
    state=None
    declarations={}
    for i,line in enumerate(src.splitlines(),1):
        l=line.replace(r'\_', '_')
        if m:=re.match(r'^# (\d+)\. ',l):
            assert active is None,active
            chapter=int(m[1])
        if l.startswith('namespace S6.'):scope=l.split()[1]
        if l.startswith('theorem '):
            declarations[scope+'.'+l.split()[1]]=chapter
        if m:=re.match(r'^\*(Theorem|Lemma|Proposition|Corollary|Example|Exercise) (\d+)\.(\d+)\.\*',l):
            assert active is None and chapter==int(m[2]),(i,l,active)
            active=m[1]+' '+m[2]+'.'+m[3]
            begin=i
            state='hint' if m[1]=='Exercise' else 'proof'
        if l.startswith('*Hint.*'):
            assert state=='hint',(i,l)
            state='solution'
        if l.startswith('*Proof.*'):
            assert state=='proof',(i,l)
            state='names'
        if m:=re.match(r'^\*Solution (\d+\.\d+)\.\*',l):
            assert state=='solution' and active=='Exercise '+m[1],(i,l)
            state='names'
        if l.startswith('*Lean.* '):
            assert state=='names' and l.endswith('.'),(i,l)
            names=[scope+'.'+x for x in l[8:-1].split(', ')]
            seq.append((chapter,active,begin,names))
            state=active=None
    assert active is None
    labels=[label for _,label,_,_ in seq]
    assert len(set(labels))==len(seq)==src.count('*Proof.*')+src.count('*Solution ')
    assert {c for c,_,_,_ in seq}=={int(i) for i,t in chaps}
    names=[n for _,_,_,ns in seq for n in ns]
    mismatch=Counter(n for n,_ in theorems)
    use=Counter(names)
    assert mismatch==use,(mismatch-use,use-mismatch)
    assert len(set(names))==len(names)
    for c,label,_,ns in seq:
        assert all(declarations[n]==c for n in ns),label
    return seq
records=coverage()

def check():
    version=sp.check_output([lean,'--version'],encoding='utf-8').strip()
    assert 'version 4.36.0,' in version
    commands=re.sub(r'/-!.*?-/','',src,flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx|implemented_by|admitAx|ofReduceBool)\b',commands)
    cmd=[lean,'-j3','-Ddoc.verso=true','-DwarningAsError=true']
    sp.run(cmd+['S6.lean'],check=True)
    queries='\n'.join('#print axioms '+n for n,_ in theorems)
    proc=sp.run(cmd+['--stdin'],input=src+'\n'+queries+'\n',encoding='utf-8',stdout=sp.PIPE)
    if proc.returncode: print(proc.stdout[-2000:]);proc.check_returncode()
    result=proc.stdout.strip()
    report=re.findall(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",result,re.M)
    assert [r[0] for r in report]==[n for n,_ in theorems],result[:900]
    used={a.strip() for _,ax in report for a in ax.split(',') if a}
    assert used <= {'propext','Classical.choice','Quot.sound'}
    put('axioms.txt',f"{version}\nS6.lean   SHA256 {digest('S6.lean')}\nLean documentation mode: Verso\nChecked declarations: {len(report)}\nObserved dependencies: {', '.join(sorted(used)) or 'none'}\n\n{result}")
    print(version,len(report),sorted(used))
def verify():
    assert digest('S6.lean') in get('axioms.txt')
    ex,solutions=[re.findall(r'^\*'+k+r' (\d+\.\d+)',src,re.M) for k in ('Exercise','Solution')]
    assert Counter(ex)==Counter(solutions) and len(ex)==len(set(ex))==src.count('*Hint.*')
    with pymupdf.open('S6.pdf') as pdf:
        pages=len(pdf)
        assert pages==200,pages
        toc=[(t,p) for depth,t,p in pdf.get_toc() if depth==1]
        texts=[p.get_text() for p in pdf]
        assert all(len(t.strip())>25 and '??' not in t and '\ufffd' not in t for t in texts)
        assert all(0<=a['page']<pages for p in pdf for a in p.get_links() if a['kind']==1)
        origins={s:n for s,n in toc}
        assert all(t in origins for _,t in chaps)
        print('PDF',pages,len(toc),'top-level entries')
        proofs=['# S6 · Declaration index','','Every theorem in the manuscript is assigned to one [mathematical argument or worked solution](coverage.md). The axiom report records the dependencies returned by Lean for each name.','','| Checked declaration | Source | PDF |','| --- | ---: | ---: |']
        earliest=1
        pagesAt={}
        linesAt=dict(theorems)
        candidates=[(k,name) for k,t in enumerate(texts,1) for name in re.findall(r'\btheorem\s+([A-Za-z][a-zA-Z0-9_]*)(?=\s|:|$)',t)]
        for n,l in theorems:
            key=n.split('.')[-1]
            k=next((i for i,name in candidates if i>=earliest and name==key),None)
            assert k,(earliest,key)
            pagesAt[n]=earliest=k
            proofs.append(f'| '+chr(96)+n+chr(96)+f' | [L{l}](S6.lean#L{l}) | [{k}](S6.pdf#page={k}) |')
        put('proofs.md','\n'.join(proofs))
        mapped=['# S6 · Proof coverage','',f'{len(records)} arguments including {len(solutions)} worked solutions. All {len(theorems)} Lean theorem declarations appear exactly once. The first link goes to the statement. The remaining links give the formal declarations and the pages where their code begins.','','The audit checks the structure and completeness of this map and the Lean dependencies. Correspondence between natural language and a formal specification is a matter for mathematical review.','','| Argument | Lean 4 declarations and PDF pages |','| --- | --- |']
        for c,label,l,ns in records:
            links=', '.join(f'[{n.split(".")[-1]}](S6.lean#L{linesAt[n]}) ([{pagesAt[n]}](S6.pdf#page={pagesAt[n]}))' for n in ns)
            mapped.append(f'| [{label}](S6.lean#L{l}) | {links} |')
        put('coverage.md','\n'.join(mapped))
        # Inspect each printed reference, including names reused across chapters.
        marked=[(no,name) for t in texts for no,name in
                re.findall(r'Notebook, p\.\s*(\d+)\s+(\w+)',t)]
        assert len(marked)==len(records),len(marked)
        for (no,name),(_,label,_,ns) in zip(marked,records):
            assert ns[-1].split('.')[-1]==name and pagesAt[ns[-1]]==int(no),(label,name,no)
    with zipfile.ZipFile('S6.epub') as z:
        ids={}
        links=[]
        maths=0
        for p in z.namelist():
            if p.endswith('.xhtml'):
                doc=ET.fromstring(z.read(p))
                ids[p]={e.attrib['id'] for e in doc.iter() if 'id' in e.attrib}
                maths+=len(list(doc.iter('{http://www.w3.org/1998/Math/MathML}math')))
                for e in doc.iter('{http://www.w3.org/1999/xhtml}a'):
                    u=e.get('href','')
                    if u and not u.startswith(('https:','http:')):
                        file,_,anchor=u.partition('#')
                        dest=posixpath.normpath(posixpath.join(posixpath.dirname(p),unquote(file))) if file else p
                        links.append((dest,anchor))
        bad=[(p,x) for p,x in links if p not in ids or x and x not in ids[p]]
        assert not bad,bad[:6]
    html=get('S6.html')
    assert all('id="r'+i+'"' in html for i,t in chaps)
    assert html.count('<math ')==maths==src.count('$'+chr(96))
    assert html.count('data:image/png;base64,')==src.count('*Figure ')
    assert len(re.findall(r'(?m)^theorem ',src))==len(theorems)
    from html import unescape
    def codeNames(s):
        blocks=re.findall(r'<pre[^>]*>(.*?)</pre>',s,re.S)
        raw='\n'.join(unescape(re.sub('<[^>]+>', '',a)) for a in blocks)
        return re.findall(r'(?m)^theorem (\w+)',raw)
    names=[n.rsplit('.',1)[-1] for n,_ in theorems]
    assert codeNames(html)==names
    with zipfile.ZipFile('S6.epub') as z:
        contents='\n'.join(z.read(k).decode() for k in sorted(z.namelist()) if k.endswith('.xhtml'))
        assert codeNames(contents)==names
    ids=set(re.findall(' id="([^"]+)"',html))
    anchors=set(re.findall('href="#([^"]+)"',html))
    assert anchors<=ids,anchors-ids
    assert html.count('<details class="answer">')==html.count('<details class="hint">')==len(ex)
    from html import unescape as decode
    assert all(a in decode(html) for a in ART)
    assert get('tank.html') in html
    assert html.count('href="#check-')==len(records)
    assert len([a for a in links if a[1].startswith('check-')])==len(records)
    for _,_,_,ns in records:
        assert ns[-1].split('.')[-1] in names
    info={'publisher':'school-v1','code':'S6','title':'Decimals and Percent','status':'draft','language':'en','prerequisites':['S5'],'target_pdf_pages':200,'pdf_pages':pages,'chapters':len(chaps),'exercises':len(ex),'solutions':len(solutions),'arguments':len(records),'figures':src.count('*Figure '),'checked_declarations':len(theorems),'references':len(re.findall(r' \[Source\]\(https://',src)),'epub_mathml':maths,'epub_links':len(links),'sha256':{f:digest(f) for f in ['S6.lean','S6.pdf','S6.epub','S6.html','proofs.md','axioms.txt','coverage.md','audit.py','layout.tex','figures.py','artA.py','artB.py','artC.py','artD.py','reader.css','reading.py','tank.html','publish.py','jacket.py']}}
    put('edition.json',json.dumps(info,indent=2))
    print(info)
    return origins
if __name__=='__main__':
    if 'lean' in sys.argv:check()
    if 'formats' in sys.argv:verify()
