"""Make the print edition from the parsed Verso paragraphs and Lean declarations."""
import os
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
from fontTools.ttLib import TTFont as ReadFont
import math, re
from functools import lru_cache
from itertools import groupby
from collections import Counter
root=Path(os.environ.get('F16_FONTS','/usr/share/fonts/truetype'))
cm={}
for name,where in [('Serif','artifacts/lora/Lora_400Regular'),('Title','artifacts/lora/Lora_700Bold'),('Sans','artifacts/ibm-plex-sans/IBMPlexSans_400Regular'),('Bold','artifacts/ibm-plex-sans/IBMPlexSans_700Bold'),('Mono','dejavu/DejaVuSansMono'),('Extra','dejavu/DejaVuSans'),('Math','dejavu/DejaVuMathTeXGyre')]:
    path=str(root/(where+'.ttf'))
    cm[name]=ReadFont(path).getBestCmap()
    pm.registerFont(TTFont(name,path))
W,H=540,746
ink='#132E41';teal='#00695F';rust='#A34522';light='#EAF5F3';gray='#456372'
symbols=Counter()
@lru_cache(None)
def variant(f,x):
    for fs in [f,'Extra','Math','Mono']:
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
        printtext(40,H-33,title,'Bold',9,teal,lim=314)
        printtext(W-40,H-33,sub,'Sans',9,gray,True,142)
        rule(40,H-43,W-40,H-43,'#ADCBC6')
        printtext(40,28,'F16    /    LARGE CARDINALS      •      CONTENTS','Bold',8.5,teal)
        link(37,20,252,41,2)
        printtext(W-40,26,str(n),'Bold',12,ink,True)
def style(s):
    t=s.lstrip()
    if t.startswith(('/-','--','-/','Authors','Copyright')):return gray
    if t.startswith(('theorem ','lemma ','def ','class ','structure ','inductive ','abbrev ')):return teal
    if t.startswith(('open ','namespace ','end ','import ','public import')):return rust
    return ink

def styled(t):
    # Use the actual typeface widths for a lead-in even when it wraps.
    label=re.match(r'^\*\*(.*?)\*\*',t)
    if label:
        words=[(w,'Bold',12.05,teal if label[1].startswith(('Solution','Proof','Hint')) else rust)
               for w in label[1].split()]
        t=t[label.end():]
    else:
        words=[]
    t=re.sub(r'\[(.*?)\]\((.*?)\)',r'\1',t).replace('**','')
    words.extend((w,'Serif',12.45,ink) for w in t.split())
    line=[]; x=0
    for w,f,s,c in words:
        advance=width(w,f,s)
        if x+advance>430:
            yield line
            x=0;line=[]
        line.append((x,w,f,s,c))
        x+=advance+width(' ',f,s)
    if line:yield line

def pages(title,blocks):
    rows=[]
    for l in wrap(title,'Title',22,430):
        rows.append(('title',l,29))
    rows.append(('gap','',10))
    for kind,t in blocks:
        if kind=='code':
            for line in t.splitlines():
                assert width(line,'Mono',8.45)<435, line
                rows.append((kind,line,12.5 if line else 6.5))
        elif kind=='head':
            for l in wrap(t,'Bold',14,430):
                rows.append((kind,l,20))
        else:
            for line in styled(t):
                rows.append(('text',line,18.5))
            for url in re.findall(r'\]\((https?://.*?)\)',t):
                rows.append(('url',url,17))
        rows.append(('gap','',9 if kind!='head' else 5))
    # Aim for similar depths. Prefer breaks that keep a short theorem intact.
    capacity=620
    cum=[0]
    for k,t,h in rows:cum.append(cum[-1]+h)
    n=max(1, math.ceil(cum[-1]/(capacity-14)))
    while True:
        split=[0]
        for i in range(1,n):
            j=split[-1]
            aim=(cum[-1]-cum[j])/(n-i+1)
            def cost(p):
                d=cum[p]-cum[j]
                if d>capacity or cum[-1]-cum[p]>(n-i)*capacity:return 1e6
                before,after=rows[p-1],rows[p]
                penalty=0 if (not before[1] or not after[1]) else 35
                if before[0]=='head' or (p>1 and rows[p-2][0]=='head'):penalty+=220
                if p>1 and before[0]=='text' and rows[p-2][0]=='gap':penalty+=80
                if p+1<len(rows) and after[0]=='text' and rows[p+1][0]=='gap':penalty+=80
                if after[0]=='url':penalty+=120
                if any(r[0]=='code' and r[1].startswith("namespace ") for r in rows[max(0,p-2):p]):penalty+=150
                if p>1 and rows[p-2][0]=='text' and not before[1] and after[0]=='text':penalty=0
                if before[0]=='code' and before[1].endswith((' by','where','→',':=')): penalty+=95
                if after[0]=='code' and after[1].startswith(' '):penalty+=32
                return abs(d-aim)+penalty
            pos=min(range(j+1,len(rows)),key=cost)
            if cost(pos)>=1e6:break
            split.append(pos)
        if len(split)==n and cum[-1]-cum[split[-1]]<=capacity:break
        n+=1
    return [rows[k:j] for k,j in zip(split,split[1:]+[len(rows)])]

def cover():
    page(book="Cover")
    pale='#B4E7DE'; paper='#FFF7EA'; gold='#F4B476'
    C.setFillColor(HexColor('#0C2939'));C.rect(0,0,W,H,fill=1,stroke=0)
    printtext(49,H-50,"RESEARCH MATHEMATICS     /     FOUNDATIONS",'Bold',10,pale)
    printtext(W-49,H-50,'F16','Bold',15,gold,True)
    rule(49,H-66,W-49,H-66,'#518482')
    printtext(47,H-143,'Large Cardinals','Title',44,paper)
    printtext(47,H-197,'and Inner Models','Title',44,paper)
    printtext(50,H-237,'Measures, elementary embeddings and constructibility','Sans',16,pale)
    # The constant rows and the distinguished identity function.
    for row in range(9):
        y=157+row*29
        rule(53,y,W-53,y,'#22525E',.6)
        for col in range(9):
            x=60+col*(W-120)/8
            C.setFillColor(HexColor('#87CEC6' if row!=col else gold))
            C.circle(x,y,2.45 if row!=col else 5.3,fill=1,stroke=0)
    rule(60,157,W-60,389,gold,1.05)
    printtext(49,106,'The identity function agrees with each constant at just one index.','Sans',11.5,pale)
    rule(49,74,W-49,74,'#518482')
    printtext(49,45,'ENGLISH     /     WORKING DRAFT','Bold',10,paper)
    printtext(W-49,45,'LEAN 4     +     VERSO','Bold',10,paper,True)
    C.showPage()

parts=[
  (0, "Measures and constructibility",
   "Why does the first ordinal moved by an ultrapower prevent every set from being constructible?"),
  (15, "Normality and reflection",
   "Change the index set of a measure. Which parts of the original ultrapower can the new one still see?"),
  (25, "Fine measures and compactness",
   "Can a collection of small, mutually inconsistent choices still determine a global solution by voting?"),
  (37, "Iterations and their limits",
   "Every stage can be well founded while the direct limit has an infinite descending chain. Which hypotheses prevent this?"),
  (49, "Ideals and generic ultrapowers",
   "How does choosing a cell from each old partition control the functions that enter a generic ultrapower?"),
  (61, "Partitions and indiscernibles",
   "When does shifting a sequence of parameters preserve the truth of formulas with arbitrary quantifiers?"),
  (73, "Extenders, hulls and ideal games",
   "Compare three ways to recover missing information from small supports, a countable list of names or an infinite play."),
]

def render(chapters):
    global C
    course=[pages(t,b) for t,b in chapters]
    starts=[];start=2+len(parts)
    for group in course:
        starts.append(start);start+=len(group)
    Path('print').mkdir(exist_ok=True)
    C=canvas.Canvas('print/F16.pdf',pagesize=(W,H),pageCompression=1,invariant=1)
    C.setTitle('Large Cardinals and Inner Models • F16 • Working draft')
    C.setAuthor('AItoBit / Mathematics Library')
    cover()
    for j,(lo,heading,question) in enumerate(parts):
        hi=parts[j+1][0] if j+1<len(parts) else len(chapters)
        page('CONTENTS     /     '+str(j+1)+' OF '+str(len(parts)),
             'SELECT A PART',book='Contents' if j==0 else None)
        for k,(_,_,_) in enumerate(parts):
            x=48+k*61.5
            C.setFillColor(HexColor(teal if k==j else light))
            C.rect(x,H-85,55,24,fill=1,stroke=0)
            printtext(x+11,H-77,'PART '+str(k+1),'Bold',10,
                      '#FFFFFF' if k==j else teal)
            link(x,H-85,x+55,H-61,k+2)
        printtext(49,H-126,heading,'Title',22,lim=W-95)
        for n,line in enumerate(wrap(question,'Serif',12,W-104)):
            printtext(50,H-154-17*n,line,'Serif',12,gray)
        for i in range(lo,hi):
            y=H-221-(i-lo)*min(38,425/max(1,hi-lo-1))
            label='Introduction' if not i else chapters[i][0]
            printtext(50,y,label,'Serif',12.7,ink,lim=W-143)
            printtext(W-50,y,str(starts[i]),'Bold',12,teal,True)
            rule(50,y-9,W-50,y-9,'#D1DFDC',.4)
            link(47,y-9,W-48,y+17,starts[i])
        C.showPage()
    for j,((title,_),group) in enumerate(zip(chapters,course)):
        assert C.getPageNumber()==starts[j]
        for k,rows in enumerate(group):
            page(title,'F16     /     WORKING DRAFT',None if k else title)
            y=H-70
            for kind,t,h in rows:
                if kind=='title':printtext(55,y-12,t,'Title',22)
                elif kind=='head':printtext(55,y-5,t,'Bold',14,teal)
                elif kind=='text':
                    for x,w,ft,sz,col in t:printtext(55+x,y-5,w,ft,sz,col)
                elif kind=='url':
                    printtext(55,y-3,t,'Sans',10,teal)
                    C.linkURL(t,(55,y-7,55+width(t,'Sans',10),y+8),thickness=0)
                elif kind=='code':
                    C.setFillColor(HexColor(light));C.rect(47,y-h+5,446,h+.2,fill=1,stroke=0)
                    printtext(55,y-4,t,'Mono',8.45,style(t))
                y-=h
            C.showPage()
    C.save()
    assert not symbols, symbols
    return starts, start-1
