"""Check the exact manuscript, all proof dependencies and the reading copies."""
from publish import *
from collections import Counter
from urllib.parse import unquote
import posixpath
lean=os.environ.get("LEAN","lean")
theorems=[]
cat=None
for i,l in enumerate(src.splitlines(),1):
    if l.startswith('namespace C26.'):cat=l.split()[1]
    if l.startswith('theorem '):theorems.append((cat+'.'+l.split()[1],i))
def check():
    version=sp.check_output([lean,'--version'],encoding='utf-8').strip()
    assert 'version 4.36.0,' in version
    commands=re.sub(r'/-!.*?-/','',src,flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b',commands)
    cmd=[lean,'-Ddoc.verso=true','-DwarningAsError=true']
    sp.run(cmd+['C26.lean'],check=True)
    queries='\n'.join('#print axioms '+n for n,_ in theorems)
    proc=sp.run(cmd+['--stdin'],input=src+'\n'+queries+'\n',encoding='utf-8',stdout=sp.PIPE)
    if proc.returncode: print(proc.stdout[-2000:]);proc.check_returncode()
    result=proc.stdout.strip()
    report=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",result,re.M)
    assert [r[0] for r in report]==[n for n,_ in theorems],result[:900]
    used={a.strip() for _,ax in report for a in ax.split(',') if a}
    assert used <= {'propext','Classical.choice','Quot.sound'}
    put('axioms.txt',f"{version}\nC26.lean   SHA256 {digest('C26.lean')}\nLean documentation mode: Verso\nChecked declarations: {len(report)}\nObserved dependencies: {', '.join(sorted(used)) or 'none'}\n\n{result}")
    print(version,len(report),sorted(used))
def verify():
    assert digest('C26.lean') in get('axioms.txt')
    ex,solutions=[re.findall(r'^\*'+k+r' (\d+\.\d+)',src,re.M) for k in ('Exercise','Solution')]
    assert Counter(ex)==Counter(solutions) and len(ex)==len(set(ex))==src.count('*Hint.*')
    with pymupdf.open('C26.pdf') as pdf:
        pages=len(pdf)
        assert pages==350,pages
        toc=[(t,p) for depth,t,p in pdf.get_toc() if depth==1]
        texts=[p.get_text() for p in pdf]
        assert all(len(t.strip())>25 and '??' not in t and '\ufffd' not in t for t in texts)
        assert all(0<=a['page']<pages for p in pdf for a in p.get_links() if a['kind']==1)
        origins={s:n for s,n in toc}
        assert all(t in origins for _,t in chaps)
        print('PDF',pages,len(toc),'top-level entries')
        proofs=['# C26 · Proof index','','The Lean chapters check the claims in the declarations at the indicated lines. Chapters 1–24 also use mathematical arguments and imported results outside these checks. See [the complete axiom report](axioms.txt).','','| Checked declaration | Source | PDF |','| --- | ---: | ---: |']
        earliest=1
        for n,l in theorems:
            key=n.split('.')[-1]
            k=next(i for i,t in enumerate(texts,1) if i>=earliest and 'theorem '+key+' ' in t.replace('\n',' '))
            earliest=k
            proofs.append(f'| '+chr(96)+n+chr(96)+f' | [L{l}](C26.lean#L{l}) | [{k}](C26.pdf#page={k}) |')
        put('proofs.md','\n'.join(proofs))
    with zipfile.ZipFile('C26.epub') as z:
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
    html=get('C26.html')
    assert all('id="r'+i+'"' in html for i,t in chaps)
    assert html.count('<math ')==maths
    info={'code':'C26','title':'Randomized Numerical Linear Algebra','status':'draft','language':'en','prerequisites':['C3','P8'],'target_pdf_pages':350,'pdf_pages':pages,'chapters':len(chaps),'exercises':len(ex),'solutions':len(solutions),'checked_declarations':len(theorems),'references':len(re.findall(r' \[Source\]\(https://',src)),'epub_mathml':maths,'epub_links':len(links),'sha256':{f:digest(f) for f in ['C26.lean','C26.pdf','C26.epub','C26.html','proofs.md','axioms.txt','experiments.py','results.json']}}
    put('edition.json',json.dumps(info,indent=2))
    print(info)
    return origins
if __name__=='__main__':
    if 'lean' in sys.argv:check()
    if 'formats' in sys.argv:verify()
