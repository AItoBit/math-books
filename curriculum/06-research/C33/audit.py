"""Compile the book, query Lean, then validate editions and generate the proof inventory."""
import hashlib,json,re,subprocess,sys,zipfile,html
from pathlib import Path
from xml.etree import ElementTree as ET
import pymupdf

folder=Path(__file__).resolve().parent
root=folder.parents[2]
b=folder.name
master=root/'MathBooks/Research'/f'{b}.lean'
s=master.read_text(encoding='utf8')
assert s==(folder/f'{b}.lean').read_text(encoding='utf8')
assert master.read_bytes()==(folder/f'{b}.lean').read_bytes()
assert b=='C33'
chaps,span,npages=24,7,400
def save(name,t):(folder/name).write_bytes(t.encode('utf8'))
def cmd(*args):
 p=subprocess.run(['lake','env','lean','-j','2',*args],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 out=p.stdout.decode('utf8').replace('\r\n','\n')
 if p.returncode or re.search(r'\b(error|warning)\b',out):raise RuntimeError(out)
 return out
compiled=re.sub(r'(?s)/-!.*?-/', '',s)
assert not re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b',compiled)
names=re.findall(r'(?m)^(?:theorem|lemma) (\w+)',s)
assert len(names)==len(set(names))==span*chaps
a=(folder/'Audit.lean').read_text(encoding='utf8')
assert names==re.findall(r'(?m)^#print axioms '+b+r'\.(\w+)',a)
assert names==re.findall(r'(?m)^#check '+b+r'\.(\w+)',a)
if '--reports-only' in sys.argv:
 out=(folder/'checks.txt').read_text(encoding='utf8')
else:
 target=f'.lake/build/lib/lean/MathBooks/Research/{b}.olean'
 (root/target).parent.mkdir(parents=True,exist_ok=True)
 cmd('-o',target,f'MathBooks/Research/{b}.lean')
 out=cmd(f'curriculum/06-research/{b}/Audit.lean')
 save('checks.txt',out)
assert not re.search(r'\b(error|warning|sorryAx)\b',out)
lines=[t for t in out.splitlines() if 'depends on axioms' in t or 'does not depend on any axioms' in t]
assert len(lines)==len(names),(len(lines),len(names))
deps={}
for n,t in zip(names,lines):
 assert f"'{b}.{n}'" in t,t
 assert re.search(r'(?m)^'+b+r'\.'+n+r'\b',out),n
 if '[' in t:deps[n]=t.split('[')[1].split(']')[0].split(', ')
 else:
  assert 'does not depend on any axioms' in t
  deps[n]=[]
used=sorted(set(sum(deps.values(),[])))
assert set(used)<={'propext','Classical.choice','Quot.sound'}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
tc=(root/'lean-toolchain').read_text().strip()
save('axioms.txt',f"{tc}\n{b}.lean   SHA256 {sha(master)}\nLean documentation mode: Verso\nChecked declarations: {len(names)}\nObserved dependencies: {', '.join(used)}\n\n"+'\n'.join(lines)+'\n')
with zipfile.ZipFile(folder/f'{b}.epub') as z:
 assert z.testzip() is None
 assert z.namelist()[0]=='mimetype' and z.read('mimetype')==b'application/epub+zip'
 for f in z.namelist():
  if f.endswith(('.xhtml','.svg','.opf','.xml')): ET.fromstring(z.read(f))
 epub=''.join(z.read(f).decode() for f in z.namelist() if f.endswith('.xhtml'))
 assert all(f'id="p{i}"' in epub for i in range(1,npages+1))
web=(folder/f'{b}.html').read_text(encoding='utf8')
assert web.count('<math ')==epub.count('<math ')
assert all(f'id="p{i}"' in web for i in range(1,npages+1))
doc=pymupdf.open(folder/f'{b}.pdf')
assert len(doc)==npages and len(doc.get_toc())>=chaps
for i,p in enumerate(doc,1):
 t=p.get_text()
 assert t.strip() and '�' not in t,i
 if i>1:assert str(i) in t.split()[-4:],(i,t[-60:])
def line(pos):return s.count('\n',0,pos)+1
registry=[]
table=[f'# {b} · Proof index','',
 'Every numbered result is paired with its proof in Lean. The first page of each pair presents the statement and mathematical argument. The next page prints the corresponding declarations in source order. The [registry](proofs.json) records locations, direct references to earlier book theorems and transitive axiom dependencies. The [compiler output](checks.txt) gives the elaborated types.','',
 '| Result | Topic | Text | Lean | Source |','| --- | --- | ---: | ---: | --- |']
sections=list(re.finditer(r'(?m)^## (\d+)\.(\d+) (.+)$',s))
assert len(sections)==len(names)
for pos,(n,m) in enumerate(zip(names,sections)):
 c,k=map(int,m.groups()[:2])
 assert (c,k)==(1+pos//span,1+pos%span)
 t=m[3]; start=m.start()
 limit=sections[pos+1].start() if pos+1<len(names) else len(s)
 piece=s[start:limit]
 kind='Exercise' if k==span else 'Theorem'
 label='Solution' if k==span else 'Proof'
 assert piece.count(f'**{kind}.**')==piece.count(f'**{label}.**')==1,(c,k,kind,t)
 loc=s.index('theorem '+n+' ',start,limit) if 'theorem '+n+' ' in piece else s.index('lemma '+n+' ',start,limit)
 block=piece.split('-/',1)[1].split('/-!',1)[0].strip()
 assert html.escape(block) in web and html.escape(block) in epub,n
 mathpage=11+(c-1)*(2+2*span)+2*k
 leanpage=mathpage+1
 assert n in re.sub(r'\s+','',doc[leanpage-1].get_text()),(leanpage,n)
 assert label in doc[mathpage-1].get_text(),(mathpage,label)
 import unicodedata
 def plain(t):return ''.join(unicodedata.normalize('NFKC',t).split())
 assert plain(block) in plain(doc[leanpage-1].get_text()),('code transcription',leanpage,n)
 if k==1:
  assert 'FIGURE' in doc[mathpage-2].get_text().upper(),mathpage
 deps_here=[b+'.'+q for q in names[:pos] if re.search(r'\b'+q+r'\b',block)]
 registry.append(dict(id=f'{c}.{k}',chapter=c,section=k,category=kind,title=t,mathematical_page=mathpage,lean_page=leanpage,
  source=f'MathBooks/Research/{b}.lean',statement_line=line(s.index(f'**{kind}.**',start)),argument_line=line(s.index(f'**{label}.**',start)),
  declaration=f'{b}.{n}',declaration_line=line(loc),earlier_theorems_referenced=deps_here,axioms=deps[n],kernel_checked=True,
  correspondence='Paired in source. No independent certification of prose equivalence.'))
 table.append(f'| {c}.{k} | {t} | [{mathpage}]({b}.pdf#page={mathpage}) | [{leanpage}]({b}.pdf#page={leanpage}) | [`{b}.{n}`](../../../MathBooks/Research/{b}.lean#L{line(loc)}) |')
assert s.count('**Exercise.**')==s.count('**Solution.**')==chaps
assert s.count('**Theorem.**')==s.count('**Proof.**')==len(names)-chaps
save('proofs.md','\n'.join(table)+'\n')
save('proofs.json',json.dumps(registry,indent=2,ensure_ascii=False)+'\n')
links=set(re.findall(r'\]\((https?://[^)]+)\)',s))
visible={q['uri'] for p in doc for q in p.get_links() if q.get('uri')}
assert links<=visible,links-visible
assert web.count('<svg ')==25 and epub.count('<svg ')==24
assert s.count('## Plate ')==chaps
data=dict(code=b,figures=chaps,reading_links=len(links),language='en',status='draft',target_pdf_pages=npages,chapters=chaps,
 mathematical_proofs=len(names)-chaps,exercise_solutions=chaps,checked_lean_theorems=len(names),
 scope='All numbered proofs and solutions. Excludes research context, references, and interpretations.',
 pdf_pages=len(doc),mathml_expressions=web.count('<math '),pdf_bookmarks=len(doc.get_toc()),axioms=used,
 toolchain=tc,libraries={x['name']:x['rev'] for x in json.loads((root/'lake-manifest.json').read_text())['packages'] if x['name'] in ['mathlib','verso']},
 sha256={f.name:sha(f) for f in sorted(folder.iterdir()) if f.is_file() and f.name not in ('edition.json','README.md')})
save('edition.json',json.dumps(data,indent=2)+'\n')
print(b,'verified',len(names),'proofs and solutions,',len(doc),'pages,',len(used),'standard foundations.')
