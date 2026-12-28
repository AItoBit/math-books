"""Make the print edition from the parsed Verso paragraphs and Lean declarations."""
import os
from config import code, title as book_title, art, area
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
root=Path(os.environ.get('RESEARCH_FONTS','/usr/share/fonts/truetype'))
cm={}
for name,where in [('Serif','artifacts/lora/Lora_400Regular'),('Title','artifacts/lora/Lora_700Bold'),('Sans','artifacts/ibm-plex-sans/IBMPlexSans_400Regular'),('Bold','artifacts/ibm-plex-sans/IBMPlexSans_700Bold'),('Mono','dejavu/DejaVuSansMono'),('Extra','dejavu/DejaVuSans'),('Math','dejavu/DejaVuMathTeXGyre')]:
    path=str(root/(where+'.ttf'))
    cm[name]=ReadFont(path).getBestCmap()
    pm.registerFont(TTFont(name,path))
W,H=566.93,748.35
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
        printtext(40,H-33,title,'Bold',9,teal,lim=330)
        printtext(W-40,H-33,sub,'Sans',9,gray,True,142)
        rule(40,H-43,W-40,H-43,'#ADCBC6')
        printtext(40,28,f'{code}    /    RESEARCH MATHEMATICS    •    CONTENTS','Bold',8.5,teal)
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
        if x+advance>445:
            yield line
            x=0;line=[]
        line.append((x,w,f,s,c))
        x+=advance+width(' ',f,s)
    if line:yield line

def pages(title,blocks):
    rows=[]
    for l in wrap(title,'Title',22,445):
        rows.append(('title',l,29))
    rows.append(('gap','',10))
    for kind,t in blocks:
        if kind=='code':
            for line in t.splitlines():
                assert width(line,'Mono',8.7)<449, line
                rows.append((kind,line,12.5 if line else 6.5))
        elif kind=='head':
            for l in wrap(t,'Bold',14,442):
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
    printtext(49,H-50,f"RESEARCH MATHEMATICS     /     {area}",'Bold',10,pale)
    printtext(W-49,H-50,code,'Bold',15,gold,True)
    rule(49,H-66,W-49,H-66,'#518482')
    label,second,subtitle = art[code]
    printtext(47,H-143,label,'Title',46,paper,lim=W-96)
    if second:printtext(47,H-197,second,'Title',46,paper,lim=W-96)
    printtext(50,H-237,subtitle,'Sans',16,pale,lim=W-100)
    def dot(x,y,color=gold,size=5):
        C.setFillColor(HexColor(color))
        C.circle(x,y,size,fill=1,stroke=0)
    def edge(a,b,color=pale):
        rule(*a,*b,color,1.4)
    def name(x,y,t):
        printtext(x-width(t,'Sans',13)/2,y,t,'Sans',13,pale)
    if code=='F22':
        pts=[(65,397),(138,350),(211,303),(284,303),(357,256),(430,209),(503,209)]
        for (x,y),(a,b) in zip(pts,pts[1:]):
            edge((x,y),(a,y),gold if y==b else pale)
            edge((a,y),(a,b))
        for x,y in pts:dot(x,y)
        caption='A staircase of readings  /  Equal endpoints mark a quiet step'
    elif code=='F23':
        for y in (205,375):
            edge((95,y),(231,y))
            edge((335,y),(471,580-y),gold)
            for x in (95,231,335,471):dot(x,y)
        name(163,160,'Identity')
        name(403,160,'Interchange')
        caption='Two possible assignments on a pair of labeled points'
    elif code=='F24':
        pts=[(92,284),(220,385),(220,190),(350,385),(350,190),(480,284)]
        for a,b in [(0,1),(0,2),(1,3),(2,4),(3,5),(4,5),(1,4)]:
            edge(pts[a],pts[b],gold if a in (1,3,4) else pale)
        for i,p in enumerate(pts):dot(*p,gold if i in (1,3,4,5) else pale,9)
        caption='Prerequisites on the left  /  A single edit and its downstream users'
    elif code=='F25':
        pts=[(283,418),(463,320),(394,175),(172,175),(103,320)]
        for i,p in enumerate(pts):edge(p,pts[(i+1)%5],gold if i<2 else pale)
        for p,t in zip(pts,['((ab)c)d','(ab)(cd)','a(b(cd))','a((bc)d)','(a(bc))d']):
            dot(*p)
            name(p[0],p[1]+14 if p[1]>300 else p[1]-24,t)
        caption='The pentagon  /  Two routes between opposite associations'
    elif code == 'A22':
        pts = [(113,184),(283,408),(453,184)]
        for i, point in enumerate(pts):
            edge(point, pts[(i+1)%3])
            dot(*point, gold, 8)
        caption = 'Three incompatible pairs  /  Local support on a triangle'
    elif code == 'A23':
        edge((70,267),(496,267))
        for i in range(7):
            x = 91+64*i
            dot(x,267,gold if i>3 else pale)
            name(x,228,str(i-3))
        caption = 'The positive cone of the integers with their usual order'
    elif code == 'A24':
        edge((82,274),(484,274))
        edge((82,320),(484,320),gold)
        for i in range(9):
            x = 82+i*50
            dot(x,274,pale,3.5)
            name(x,236,str(i-4))
        caption = 'The integer line  /  The radius-four ball for unit steps'
    elif code == 'A25':
        pts = [(158,172),(408,172),(408,408),(158,408)]
        for i, point in enumerate(pts):
            edge(point, pts[(i+1)%4],gold if i<2 else pale)
            dot(*point,gold,8)
        caption = 'A grid square  /  Different geodesics between opposite corners'
    elif code == 'A26':
        pts = [(95,178),(230,392),(365,178)]
        for i, point in enumerate(pts):
            edge(point, pts[(i+1)%3])
            dot(*point,gold,7)
            name(point[0],point[1]-27,str(i))
        dot(478,277,gold,7)
        name(478,248,'Infinity')
        caption = 'Three affine points in a cycle  /  Infinity is fixed'
    else:
        for i in range(3):
            for j in range(3):
                edge((105,195+95*i),(461,195+95*j),gold if i==j else '#689F9C')
        for i in range(3):
            for x in (105,461):dot(x,195+95*i)
        caption='Ordered pairs of flags  /  The diagonal and its complement'
    printtext(49,106,caption,'Sans',11.5,pale,lim=W-98)
    rule(49,74,W-49,74,'#518482')
    printtext(49,45,'ENGLISH     /     WORKING DRAFT','Bold',10,paper)
    printtext(W-49,45,'LEAN 4     +     VERSO','Bold',10,paper,True)
    C.showPage()

def render(chapters):
    global C
    course=[pages(t,b) for t,b in chapters]
    starts=[];start=3
    for group in course:
        starts.append(start);start+=len(group)
    C=canvas.Canvas(code+'.pdf',pagesize=(W,H),pageCompression=1,invariant=1)
    C.setTitle(f'{book_title} • {code} • Working draft')
    C.setAuthor('AItoBit / Mathematics Library')
    cover()
    page(f'{code}     /     {area}','WORKING DRAFT',book='Contents')
    printtext(58,H-85,'Contents','Title',26)
    printtext(59,H-112,'Select a title to open a chapter. The footer returns here.','Sans',11,gray)
    for i,((title,_),n) in enumerate(zip(chapters,starts)):
        y=H-151-i*min(51,531/(len(chapters)-1))
        label='Introduction' if not i else title
        printtext(59,y,label,'Serif',12.9,ink,lim=W-160)
        printtext(W-59,y,str(n),'Bold',12,teal,True)
        rule(59,y-9,W-59,y-9,'#D1DFDC',.4)
        link(53,y-9,W-51,y+17,n)
    C.showPage()
    for j,((title,_),group) in enumerate(zip(chapters,course)):
        assert C.getPageNumber()==starts[j]
        for k,rows in enumerate(group):
            page(title,f'{code}     /     WORKING DRAFT',None if k else title)
            y=H-70
            for kind,t,h in rows:
                if kind=='title':printtext(60,y-12,t,'Title',22)
                elif kind=='head':printtext(60,y-5,t,'Bold',14,teal)
                elif kind=='text':
                    for x,w,ft,sz,col in t:printtext(60+x,y-5,w,ft,sz,col)
                elif kind=='url':
                    printtext(60,y-3,t,'Sans',10,teal)
                    C.linkURL(t,(60,y-7,60+width(t,'Sans',10),y+8),thickness=0)
                elif kind=='code':
                    C.setFillColor(HexColor(light));C.rect(52,y-h+5,W-104,h+.2,fill=1,stroke=0)
                    printtext(61,y-4,t,'Mono',8.7,style(t))
                y-=h
            C.showPage()
    C.save()
    assert not symbols, symbols
    return starts, start-1
