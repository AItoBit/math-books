"""Print the English course, its teaching proofs and a line-numbered Mathlib reader."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from fontTools.ttLib import TTFont as ReadFont
import json, math, re, textwrap, sys
from functools import lru_cache
from itertools import groupby
from collections import Counter
root=Path('/usr/share/fonts/truetype')
cm={}
for name,where in [('Serif','artifacts/lora/Lora_400Regular'),('Title','artifacts/lora/Lora_700Bold'),('Sans','artifacts/ibm-plex-sans/IBMPlexSans_400Regular'),('Bold','artifacts/ibm-plex-sans/IBMPlexSans_700Bold'),('Mono','dejavu/DejaVuSansMono'),('Extra','dejavu/DejaVuSans'),('Math','dejavu/DejaVuMathTeXGyre'),('Symbol','noto/NotoSansSymbols2-Regular')]:
    path=str(root/(where+'.ttf'))
    cm[name]=ReadFont(path).getBestCmap()
    pm.registerFont(TTFont(name,path))
W,H=566.93,748.35
ink='#132E41';teal='#00695F';rust='#A34522';light='#EAF5F3';gray='#456372'
chap=json.load(open('chapters.json'))
modules=[m for m,t,b in chap if m]
assert len(modules)==len(set(modules))==34
idx={m:i for i,(m,_,_) in enumerate(chap) if m}
texts={m:Path('mathlib/'+m+'.lean').read_text() for m in modules}
symbols=Counter()
@lru_cache(None)
def variant(f,x):
    for fs in [f,'Extra','Math','Symbol','Mono']:
        if ord(x) in cm[fs]:return fs
    symbols[x]+=1
    return f
def span(f,t):
    for ft,g in groupby(t,lambda x:variant(f,x)):
        yield ft,''.join(g)
@lru_cache(120000)
def width(t,f,size):
    return sum(pm.stringWidth(p,ft,size) for ft,p in span(f,t))
def wrap(t,f,s,w):
    rows=[];line=''
    for word in t.split():
        if line and width(line+' '+word,f,s)>w:
            rows.append(line);line=''
        while width(word,f,s)>w:
            k=len(word)
            while width(word[:k],f,s)>w:k-=1
            cut=max(word.rfind('_',2,k),word.rfind('.',2,k))
            if cut>k/2:k=cut+1
            rows.append(word[:k]);word=word[k:]
        line=(line+' '+word).strip()
    if line:rows.append(line)
    return rows
def printtext(x,y,t,f='Serif',s=12,col=ink,right=False,lim=None):
    if lim and width(t,f,s)>lim:s*=lim/width(t,f,s)
    if right:x-=width(t,f,s)
    assert x>=1 and x+width(t,f,s)<W-1 and 5<y<H-5,(C.getPageNumber(),x,y,t)
    C.setFillColor(HexColor(col))
    for ft,p in span(f,t):
        C.setFont(ft,s);C.drawString(x,y,p);x+=pm.stringWidth(p,ft,s)
def rule(x,y,x2,y2,col=teal,lw=.5):
    C.setStrokeColor(HexColor(col));C.setLineWidth(lw);C.line(x,y,x2,y2)
def target(n):return 'p'+str(n)
def link(x,y,x2,y2,n):
    C.linkRect('',target(n),(x,y,x2,y2),relative=0,thickness=0)
def page(title='',sub='',book=None):
    n=C.getPageNumber()
    C.bookmarkPage(target(n))
    if book:C.addOutlineEntry(book,target(n),0)
    if n>1:
        printtext(40,H-33,title,'Bold',9,teal,lim=330)
        printtext(W-40,H-33,sub,'Sans',9,gray,True,142)
        rule(40,H-43,W-40,H-43,'#ADCBC6')
        printtext(40,28,'F8    /    MODEL THEORY      •      CONTENTS','Bold',8.5,teal)
        link(37,20,218,41,3)
        printtext(W-40,26,str(n),'Bold',12,ink,True)
def rawlines(code,k=94):
    lines=[]
    for j,line in enumerate(code.expandtabs(2).splitlines(),1):
        while len(line)>k:
            cut=line.rfind(' ',0,k+1)
            if cut<k*.45:cut=k
            lines.append((j,line[:cut]))
            line='    '+line[cut:].lstrip()
            j=0
        lines.append((j,line.rstrip()))
    return lines
def chapter(title,blocks):
    rows=[]
    for l in wrap(title,'Title',22,438):
        rows.append(('title',l,29))
    rows.append(('gap','',10))
    for kind,t in blocks:
        if kind=='code':
            for _,l in rawlines(t,85):
                rows.append((kind,l,12.2 if l else 6))
        else:
            f,s,lead=('Bold',14,19) if kind=='head' else ('Serif',12.65,18.6)
            for l in wrap(t,f,s,435):
                rows.append((kind,l,lead))
        rows.append(('gap','',9 if kind!='head' else 4))
    # Balance pages and prefer paragraph and declaration boundaries.
    capacity=620
    cum=[0]
    for k,t,h in rows:cum.append(cum[-1]+h)
    n=max(1,math.ceil(cum[-1]/(capacity-14)))
    while True:
        split=[0]
        for i in range(1,n):
            j=split[-1]
            aim=(cum[-1]-cum[j])/(n-i+1)
            def cost(p):
                d=cum[p]-cum[j]
                if d>capacity or cum[-1]-cum[p]>(n-i)*capacity:return 1e6
                penalty=0 if (not rows[p-1][1] or not rows[p][1]) else 34
                if rows[p-1][0]=='head' or (p>1 and rows[p-2][0]=='head'):penalty+=160
                if p>1 and rows[p-1][0]=='text' and rows[p-2][0]=='gap':penalty+=50
                if p+1<len(rows) and rows[p][0]=='text' and rows[p+1][0]=='gap':penalty+=50
                return abs(d-aim)+penalty
            pos=min(range(j+1,len(rows)),key=cost)
            if cost(pos)>=1e6:break
            split.append(pos)
        if len(split)==n and cum[-1]-cum[split[-1]]<=capacity:break
        n+=1
    return [rows[k:j] for k,j in zip(split,split[1:]+[len(rows)])]
front=5
course=[chapter(t,b) for m,t,b in chap]
starts=[];start=front+1
for pages in course: starts.append(start);start+=len(pages)
lic=Path('LICENSE-Mathlib.txt').read_text().splitlines()
licensePages=5
remaining=451-start-licensePages
# The original listing order and every line are preserved. Allocate by visual height.
listings={m:rawlines(texts[m],96) for m in modules}
weight=lambda l: 1 if l[1] else .55
counts={m:sum(map(weight,v)) for m,v in listings.items()}
alloc={m:1 for m in modules}
for _ in range(remaining-len(modules)):
    m=max(modules,key=lambda m:counts[m]/(alloc[m]+.45))
    alloc[m]+=1
def segment(lines,N):
    total=sum(map(weight,lines))
    start=0;pages=[]
    for n in range(N,1,-1):
        aim=total/n
        candidates=[];h=0
        for k in range(start,len(lines)-1):
            h+=weight(lines[k])
            if h<aim-2:continue
            if h>aim+2:break
            penalty=0 if not lines[k][1] else (2 if lines[k+1][1].startswith(' ') else .8)
            candidates.append((abs(aim-h)+penalty,k+1,h))
        _,stop,h=min(candidates)
        pages.append(lines[start:stop]);total-=h;start=stop
    pages.append(lines[start:])
    assert len(pages)==N and sum(map(len,pages))==len(lines)
    return pages
archive={m:segment(listings[m],alloc[m]) for m in modules}
asec={};pg=start
for m in modules:asec[m]=pg;pg+=alloc[m]
assert pg==451-licensePages
print('Course ends',start-1,'source pages',remaining,'peak lines',max(sum(map(weight,p)) for ps in archive.values() for p in ps))
print('Chapter sizes',list(map(len,course)), 'missing',symbols)
if '--plan' in sys.argv:sys.exit(0)
C=canvas.Canvas('ModelTheory.pdf',pagesize=(W,H),invariant=True,pageCompression=True)
C.setTitle('Model Theory • F8');C.setAuthor('Math Books');C.setSubject('First-order structures, examples and Lean 4 proofs')
page(book='Model Theory')
C.setFillColor(HexColor(ink));C.rect(0,0,W,H,fill=1,stroke=0)
mint='#86E2C8';cream='#FFF9E8';peach='#F2AE7B'
printtext(42,H-54,'F8    /    FOUNDATIONS','Bold',12,mint)
printtext(W-42,H-54,'GRADUATE SERIES','Bold',12,mint,True)
rule(42,H-69,W-42,H-69,mint)
printtext(39,H-157,'Model Theory','Title',59,cream)
printtext(43,H-201,'Structures, formulas and elementary maps','Sans',20,mint)
printtext(43,H-233,'An English course with a Lean 4 proof companion','Sans',14,cream)
# An induced path of length two in a six-vertex graph.
verts=[(89,288),(211,399),(316,276),(470,389),(442,164),(183,148)]
for i,j in [(0,1),(1,2),(2,3),(2,5),(4,5),(0,5),(3,4),(1,3)]:
    x,y=verts[i];u,v=verts[j];rule(x,y,u,v,peach if j<=2 else mint,3 if j<=2 else 1.3)
for i,(x,y) in enumerate(verts):
    C.setFillColor(HexColor(peach if i<3 else mint));C.circle(x,y,9,fill=1,stroke=0)
    C.setFillColor(HexColor(ink));C.circle(x,y,4,fill=1,stroke=0)
rule(42,81,W-42,81,mint)
printtext(42,54,'RELATIONS     /     COMPACTNESS     /     TYPES     /     APPLICATIONS','Bold',11,cream)
C.showPage()
page('Reading guide','GRADUATE  /  F8','Routes through the book')
printtext(56,H-91,'Two ways through the book','Title',25)
y=H-138
for heading,txt in [('Read the argument',f'Pages {front+1}–{start-1} develop the mathematics. We start with a graph that can acquire a new witness. The chapters then pass from a single relation to arbitrary signatures and finish with applications and worked arguments. The contents link to each chapter in the left column.'),
 ('Follow a proof',f'Pages {start}–445 reproduce the 34 first-order model theory modules of Mathlib at v4.36.0. Choose a number in the Proofs column or follow the link in a chapter heading. A return link on every listing page brings you back to its mathematical introduction. The listings are optional for a first reading.'),
 ('Check the scope','The graph chapters and final workshop include executable teaching proofs. In the other chapters a declaration name identifies the library result behind an argument. A worked example or a prose explanation can have a narrower scope than the general theorem in the library.'),
 ('Credits and conventions','The Mathlib contributors retain authorship of the library code and its documentation. Each file opens with its copyright and author lines. Long lines wrap and show a continuation mark. Original source numbers remain in the margin. Pages 446–450 reproduce the Apache 2.0 license. The new prose and exercises are separate from these listings.')]:
    printtext(56,y,heading,'Bold',14,teal);y-=23
    for l in wrap(txt,'Serif',12.6,443):printtext(56,y,l,'Serif',12.6);y-=18.2
    y-=17
assert y>5,y
C.showPage()
for k in range(3):
    page('Contents','PART '+str(k+1)+' OF 3','Contents '+str(k+1))
    lo,hi=round(len(chap)*k/3),round(len(chap)*(k+1)/3)
    printtext(41,H-93,'Chapters and proofs','Title',24)
    printtext(W-103,H-92,'TEXT','Bold',9,teal,True)
    printtext(W-42,H-92,'PROOFS','Bold',9,teal,True)
    y=H-137
    for j in range(lo,hi):
        m,t,b=chap[j]
        printtext(42,y,f'{j:02}','Bold',11,rust)
        printtext(70,y,t,'Sans',12.6,ink,lim=353)
        printtext(W-104,y,str(starts[j]),'Bold',11,teal,True)
        link(39,y-7,W-88,y+18,starts[j])
        if m:
            printtext(W-43,y,str(asec[m]),'Bold',11,teal,True)
            link(W-82,y-7,W-39,y+18,asec[m])
        else:printtext(W-43,y,'inline','Sans',10,teal,True)
        rule(42,y-13,W-43,y-13,'#C6DCD8');y-=min(40,538/(hi-lo))
    C.showPage()
def style(s):
    t=s.lstrip()
    if t.startswith(('/-','--','-/','Authors','Copyright')):return gray
    if t.startswith(('theorem ','lemma ','def ','class ','structure ','inductive ','abbrev ')):return teal
    if t.startswith(('open ','namespace ','end ','import ','public import')):return rust
    return ink
for j,(m,title,blocks) in enumerate(chap):
    assert C.getPageNumber()==starts[j]
    for k,rows in enumerate(course[j]):
        page(f'{j:02}    /    '+title,'COURSE' if not m else 'PROOFS     →     '+str(asec[m]),None if k else f'{j:02}  '+title)
        if m:link(W-183,H-42,W-36,H-18,asec[m])
        y=H-70
        for kind,t,h in rows:
            if kind=='title':printtext(60,y-12,t,'Title',22)
            if kind=='head':printtext(60,y-5,t,'Bold',14,teal)
            if kind=='text':printtext(60,y-5,t,'Serif',12.65)
            if kind=='code':
                C.setFillColor(HexColor(light));C.rect(52,y-h+5,W-104,h+.2,fill=1,stroke=0)
                printtext(61,y-4,t,'Mono',8.55,style(t),lim=W-124)
            y-=h
        C.showPage()
for m in modules:
    assert C.getPageNumber()==asec[m]
    for k,lines in enumerate(archive[m]):
        page('Mathlib.ModelTheory.'+m,'←     CHAPTER     '+str(idx[m]),None if k else 'Proofs  /  '+m)
        link(W-183,H-42,W-36,H-18,starts[idx[m]])
        step=min(17.2,625/sum(map(weight,lines)))
        y=H-69
        rule(56,57,56,H-57,'#C6DCD8')
        for no,line in lines:
            if line:
                printtext(49,y,str(no) if no else '↳','Sans',7.45,gray,True)
                printtext(64,y,line,'Mono',min(8.25,step*.78),style(line),lim=W-92)
            y-=weight((no,line))*step
        C.showPage()
for k in range(licensePages):
    page('Apache License 2.0','MATHLIB    /    '+str(k+1),None if k else 'Apache License 2.0')
    y=H-73
    for l in lic[round(len(lic)*k/licensePages):round(len(lic)*(k+1)/licensePages)]:
        printtext(51,y,l,'Mono',9.45,ink,lim=W-100);y-=15.2
    C.showPage()
assert C.getPageNumber()==451
C.save()
Path('pages.json').write_text(json.dumps(dict(chapters=starts,proofs=asec,course_end=start-1),indent=2))
print('Missing glyphs',symbols)
