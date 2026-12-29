"""Render the Verso module in this directory into native MathML and print."""
import os,sys,json,re,subprocess,zipfile,html,math
from pathlib import Path as P
from html import escape as e
from math import sin,cos,pi,sqrt
from xml.etree import ElementTree as ET
base=P(__file__).resolve().parent
os.chdir(base)
B=base.name
T='Integer Programming'
subtitle='Formulations, integrality and certificates'
count=24
length=400
group=6
width=7
src=P(B+'.lean').read_text(encoding='utf8')
def save(name,s):P(name).write_bytes(s.encode('utf8'))
def link(pg,t):return f'<a href="#p{pg}">{e(str(t))}</a>'
def cover():
 bg='#112e3e'; warm='#ff9c65'; cloud='#f5f0df'; tint='#9dcfd2'
 w=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 550 850" width="550" height="850" role="img" aria-label="Integer Programming"><title>Integer Programming</title><rect width="550" height="850" fill="{bg}"/>']
 def tx(t,x,y,sz,col=cloud,f="Georgia,serif",ls=0,weight="normal"):
  w.append(f'<text x="{x}" y="{y}" font-family="{f}" fill="{col}" font-size="{sz}" font-weight="{weight}" letter-spacing="{ls}">{t}</text>')
 tx('AItoBit    /    RESEARCH MATHEMATICS',40,55,13,tint,'Arial,sans-serif',1.5,'bold')
 tx('C33',443,58,28,warm)
 w.append(f'<path d="M40 83H510" stroke="{tint}" stroke-opacity=".62"/>')
 tx('Integer',35,169,80,ls=-2.1)
 tx('Programming',34,249,72,ls=-3.1)
 tx(subtitle,41,303,20,tint)
 # The two sloping faces meet between lattice points.
 w.append('<polygon points="50,373 237,373 347,428 490,714 50,714" fill="#244f5c"/>')
 for j in range(11):
  y=374+j*34
  w.append(f'<path d="M50 {y}H492" stroke="#41707b" stroke-width=".7"/>')
 for i in range(14):
  x=50+i*34
  w.append(f'<path d="M{x} 374V714" stroke="#41707b" stroke-width=".7"/>')
 w.append(f'<path d="M50 373H237L347 428L490 714" stroke="{tint}" stroke-width="2" fill="none"/>')
 chain=[]
 for i in range(14):
  for j in range(11):
   x=50+i*34;y=374+j*34
   good=(y>=373+(x-237)/2 and y>=428+(x-347)*2)
   edge=good and (j==0 or y-34<373+(x-237)/2 or y-34<428+(x-347)*2)
   if edge and i!=6:chain.append(f'{x},{y}')
   col=warm if edge else cloud if good else '#68929a'
   w.append(f'<circle cx="{x}" cy="{y}" r="{5.8 if edge else 3.7 if good else 2.6}" fill="{col}"/>')
 w.append(f'<polyline points="{" ".join(chain)}" fill="none" stroke="{warm}" stroke-width="3.2"/>')
 tx('MATHEMATICS    /    OPTIMIZATION',40,796,13,tint,'Arial,sans-serif',1.3,'bold')
 tx('Lean 4',423,798,22,warm)
 return ''.join(w)+'</svg>'

def figure(c,title):
 N='#16384b'; R='#b64523'; A='#166d73'; F='#d4e9e6'; O='#f6d6bd'; W='#ffffff'; G='#91a8ad'; L='#e5e8e3'
 v=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 440 266" width="440" height="266" role="img" aria-label="{e(title)}"><title>{e(title)}</title><rect width="440" height="266" fill="#f5f5f2"/>']
 def ln(x,y,z,t,color=N,w=1.8,dash=False):
  at=' stroke-dasharray="5 4"' if dash else ''
  v.append(f'<line x1="{x}" y1="{y}" x2="{z}" y2="{t}" stroke="{color}" stroke-width="{w}"{at}/>')
 def text(x,y,t,col=N,sz=14,b=False,a='middle'):
  v.append(f'<text x="{x}" y="{y}" text-anchor="{a}" font-family="Arial,sans-serif" font-weight="{700 if b else 400}" font-size="{sz}" fill="{col}">{e(str(t))}</text>')
 def rect(x,y,w,h,fill=F,stroke='none',r=1):
  v.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" stroke="{stroke}" fill="{fill}"/>')
 def dot(x,y,r=5,col=N,stroke='none'):
  v.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{col}" stroke="{stroke}" stroke-width="2"/>')
 def poly(points,fill,stroke='none'):
  v.append(f'<polygon points="{" ".join(f"{x},{y}" for x,y in points)}" fill="{fill}" stroke="{stroke}" stroke-width="1.5"/>')
 def arrow(x,y,z,t,col=N,w=2):
  d=math.hypot(z-x,t-y)
  a=(z-x)/d; b=(t-y)/d
  ln(x,y,z-7*a,t-7*b,col,w)
  poly([(z,t),(z-10*a-4*b,t-10*b+4*a),(z-10*a+4*b,t-10*b-4*a)],col)
 def node(x,y,msg,fill=A,r=18,fg=W):
  dot(x,y,r,fill,N if fill==W else 'none')
  text(x,y+5,msg,fg,14,True)
 def lab(x,y,msg,w=90,fill=F,fg=N):
  rect(x-w/2,y-17,w,34,fill,'none',4);text(x,y+5,msg,fg,14,True)
 def graph(pairs,loc,col=N):
  for a,b in pairs:ln(*loc[a],*loc[b],col,2)
 if c==1:
  rect(113,39,189,170,F,A)

  for x,y,n,k in [(113,39,0,'01'),(302,39,1,'11'),(113,209,0,'00'),(302,209,0,'10')]:
   node(x,y,n,R if n else N)
   text(x+(-36 if x<200 else 36),y+5,k)
  text(208,123,'joint output',A,14,True)
  text(208,249,'first line',N,14);text(51,126,'second');text(51,144,'line')
 elif c==2:
  poly([(57,211),(368,48),(368,136)],F,A)
  arrow(57,211,407,211); arrow(57,211,57,21)
  ln(57,211,368,87,R,2)
  ln(217,211,217,127,G,1.4,True);dot(217,147,5,R);dot(368,87,5,R)
  text(217,234,'duration');text(72,24,'output',a='start')
  text(382,54,'u');text(382,141,'l');text(368,234,'1')
  text(269,58,'active rate',R,14,True);text(142,118,'average',R)
 elif c==3:
  for l,r,a,b,col in [(45,165,'l','u',A),(275,395,'v','w',N)]:
   ln(l,87,r,87,col,7)
   for x,s in [(l,a),(r,b)]:
    dot(x,87,7,col);text(x,113,s,col,16)
  ln(165,87,275,87,G,1,True)
  dot(220,87,6,R);text(220,57,'(u + v) / 2',R,16,True)
  text(105,56,'mode 1',A);text(335,56,'mode 2')
  rect(45,164,175,45,A);rect(220,164,175,45,N)
  text(133,192,'½ of mode 1',W);text(307,192,'½ of mode 2',W)
  text(220,237,'equal shares',N,14,True)
 elif c==4:
  text(48,32,'SUPPLY',N,12,True,'start')
  for i in range(10):rect(48+34*i,46,31,34,A if i<9 else R)
  text(185,101,'nine existing');text(370,101,'one new',R)
  for j,(bar,desc,amt) in enumerate([(.1,'fractional opening','2'),(1,'binary opening','20')]):
   y=143+j*65;text(48,y-9,desc,N,14,True,'start')
   rect(48,y,309,23,L);rect(48,y,309*bar,23,R);text(380,y+17,amt,R,16,True)
 elif c==5:
  ln(284,27,284,232,R,1.4,True)
  for i,(x,cap,d) in enumerate([(76,6,2),(212,4,3),(354,1,1)]):
   text(x,38,f'capacity {cap}',A,14,True)
   arrow(x,50,x,98,A)
   lab(x,120,'period '+str(i),88,N,W)
   arrow(x,140,x,194,N);text(x,218,f'demand {d}',N,14,True)
  arrow(123,120,164,120);arrow(259,120,305,120)
  text(284,251,'deadline',R,13,True)
 elif c==6:
  for i,offset in enumerate([116,323]):
   loc=[(offset,58),(offset-73,183),(offset+73,183)]
   graph([(0,1),(1,2),(2,0)],loc)
   for (x,y),val in zip(loc,['½']*3 if i==0 else [1,1,0]):
    node(x,y,val,R if val==0 else A)
   text(offset,235,['relaxed','binary'][i],N,15,True)
 elif c==7:
  f=lambda x,y:(66+x*87,220-y*59)
  poly([f(0,0),f(2,0),f(4/3,4/3),f(0,2)],F,A)
  poly([f(2,0),f(4/3,4/3),f(0,2)],O,R)
  for i in range(4):
   ln(*f(i,0),*f(i,3.2),G,.65);ln(*f(0,i),*f(3.3,i),G,.65)
   text(f(i,0)[0],239,i);text(47,f(0,i)[1]+4,i)
  arrow(*f(0,0),*f(3.6,0));arrow(*f(0,0),*f(0,3.45))
  ln(*f(0,2),*f(2,0),R,2.6)
  for i in range(3):
   for j in range(3-i):dot(*f(i,j),5,A)
  dot(*f(4/3,4/3),6,R);ln(186,136,227,87,R,1.2)
  text(231,85,'(4/3, 4/3)',R,15,True,'start');text(285,185,'x + y = 2',R)
 elif c==8:
  p=[(89,211),(262,211),(89,88),(262,88),(175,165),(348,165),(175,42),(348,42)]
  graph([(i,i+d) for i in range(8) for d in (1,2,4) if i&d==0],p,G)
  for i,(x,y) in enumerate(p):
   even=i in (0,3,5,6);node(x,y,format(i,'03b'),A if even else W,22,W if even else N)
 elif c in (9,10):
  scale=20 if c==9 else 26
  xx=66;mark=xx+scale*11
  sets=[(4,5,6),(5,6),(4,6),(4,5)] if c==9 else [(9,),(4,)]
  for j,row in enumerate(sets):
   x=xx;y=48+j*(48 if c==9 else 92)
   rect(x,y,11*scale,32,L)
   for val in row:
    color={4:A,5:N,6:'#876c44',9:R}[val]
    rect(x,y,val*scale-1,32,color)
    text(x+val*scale/2,y+22,val,W,15,True)
    x+=val*scale
   text(395,y+22,sum(row),R if sum(row)>11 else N,15,True)
  ln(mark,32,mark,237,R,1.7,True);text(mark,24,'capacity 11',R,14,True)
  if c==10:
   text(xx+10*scale,70,'2',N,15,True)
   text(xx,112,'smallest existing item',A,14,True,'start')
   text(xx,210,'two units remain after activation',N,14,False,'start')
 elif c==11:
  for i,x in enumerate([113,326]):
   pts=[(x-60,65),(x+60,65),(x+60,182),(x-60,182)]
   graph([(a,b) for a in range(4) for b in range(a)],pts,G)
   for (xx,yy),val in zip(pts,['½']*4 if i==0 else [1,0,0,0]):
    node(xx,yy,val,A if i==0 else (R if val else N))
   text(x,232,['fractional','binary'][i],N,15,True)
 elif c==12:
  pts=[(220+109*sin(2*pi*k/5),137-107*cos(2*pi*k/5)) for k in range(5)]+[(220,137)]
  poly([pts[k] for k in (0,1,5)],O)
  graph([(k,(k+1)%5) for k in range(5)]+[(k,5) for k in range(5)],pts)
  for k,(x,y) in enumerate(pts):node(x,y,'2/5' if k<5 else '1/5',A if k<5 else R,20)
 elif c in (13,14):
  rect(45,30,153,208,F,'none',8)
  for left,right in [(23,63),(102,178),(216,243)]:ln(220,left,220,right,R,1.6,True)
  text(121,54,'price 1',A,14,True);text(321,54,'price 0',N,14,True)
  for x in (121,321):
   for y in (94,182):dot(x,y,10,A if x<220 else N)
   if c==13:arrow(x,106,x,167,G)
  arrow(134,94,308,94,A,3);arrow(308,182,134,182,R,3)
  text(219,83,'+1' if c==13 else 'saturated',A,14,True)
  text(219,207,'−1' if c==13 else 'return',R,14,True)
 elif c==15:
  for j,x in enumerate([114,323]):
   pts=[(x-65,86),(x+65,86),(x-65,177),(x+65,177)]
   graph([(0,2),(1,3)]+([(2,3)] if j==0 else []),pts,A)
   ln(*pts[0],*pts[1],R,2,True);text(x,70,'k',R,16,True)
   for p in pts:dot(*p,7,N)
   text(x,223,['detour','separation'][j],N,15,True)
 elif c in (16,18):
  for i in range(3):
   for j in range(4 if c==16 else 3):
    x=(64 if c==16 else 103)+j*78;y=46+i*58
    s={(0,0):'+',(2,3):'+',(0,3):'−',(2,0):'−'}.get((i,j),'')
    sel=j==(i+1)%3
    hit=sel or (i,j) in [(1,0),(2,2)]
    fill=(L if not s else (F if s=='+' else O)) if c==16 else (F if hit else L)
    rect(x,y,75,55,fill);text(x+37,y+35,s if c==16 else ('=' if hit else '>'),R if s=='−' else A,22,True)
    if c==18 and sel:dot(x+37,y+27,20,'none',R)
  text(220,245,'signed changes' if c==16 else 'cost compared with prices',N,14,True)
 elif c==17:
  pts=[(x,58+75*j) for x in (114,326) for j in range(3)]
  graph([(0,3),(0,4),(1,4),(2,4)],pts,G)
  for a,b in [(0,3),(2,4)]:ln(*pts[a],*pts[b],R,4)
  for i,(x,y) in enumerate(pts):node(x,y,'abc123'[i],A if i in [0,4] else W,17,W if i in [0,4] else N)
  text(220,249,'selected edges in orange',R,14,True)
 elif c==19:
  xs=[65,136,196,279,365]
  for x,t in zip(xs,['price','A','B','limit','bill']):text(x,46,t,N,14,True)
  for j,data in enumerate([[2,3,1,11,22],[1,1,2,7,7],['total',7,4,'',29]]):
   y=85+j*58
   rect(33,y-23,374,43,[F,L,N][j])
   for x,t in zip(xs,data):text(x,y+6,t,N if j<2 else W,16,True)
 elif c==20:
  for x,t in [(145,'incumbent'),(360,'ceiling')]:
   text(x,43,t,N,14,True);ln(x,58,x,232,G,1.5,True)
  ln(145,75,360,75,A,4)
  for x in [145,360]:dot(x,75,6,A)
  arrow(360,142,145,142,N,3);text(257,129,'tie possible',N,15,True)
  arrow(360,212,60,212,R,3);text(257,199,'strict exclusion',R,15,True)
 elif c==21:
  rect(99,42,226,154,F,A)
  arrow(60,222,392,222);arrow(60,222,60,19)
  arrow(184,98,318,190,R,3)
  for x in [99,325]:
   for y in [42,196]:dot(x,y,5,N)
  dot(325,196,12,'none',R);text(227,107,'error',R,15,True)
  text(325,244,'upper 1');text(361,201,'lower 2',N,13)
 elif c==22:
  for i in range(8):
   x=43+50*i
   if i%2:ln(x,89,x,157,G,1.4,True)
   node(x,70,i,N,15)
   if i%2:
    node(x,171,i,A,15);text(x,211,'y = '+str((7-i)//2),A,13,True)
   else:dot(x,171,5,G)
  text(220,29,'retained interval',N,14,True)
  text(220,246,'integer reconstruction',A,14,True)
 elif c==23:
  ln(220,66,114,143,A,2.5);ln(220,66,326,143,G,2,True)
  lab(220,55,'q ≤ k ?',106,N,W)
  text(118,99,'yes',A,14,True);text(316,99,'no',N,14,True)
  lab(114,152,'b',109,F);lab(326,152,'b + 100',109,O)
  text(114,199,'all plans',A,14,True);text(326,199,'empty',R,14,True)
  text(220,245,'tree ceiling   b + 100',N,15,True)
 elif c==24:
  ln(224,47,125,119,A);ln(224,47,332,119,R)
  ln(125,119,65,206,A);ln(125,119,184,206,A)
  lab(224,45,'x ≤ 2 ?',114,N,W)
  lab(125,117,'y ≤ 2 ?',102,N,W);lab(332,117,'19',86,O,R)
  lab(65,207,'18',87);lab(184,207,'17',87)
  for x,y,txt in [(145,78,'yes'),(304,78,'no'),(75,161,'yes'),(178,161,'no')]:text(x,y,txt,N,13,True)
  text(332,158,'(3, 1)',R,16,True);text(332,181,'winner',R,14)
 return ''.join(v)+'</svg>'


rom=['I','II','III','IV']
parts=['Formulations','Valid inequalities','Networks and integrality','Optimality certificates']
def parse():
 pages=[None]
 def add(ch,kind,k,title,body='',code=''):
  pages.append(dict(title=title,body=body,code=code,ch=ch,kind=kind,k=k))
 add(0,'cover',0,T)
 chunks=re.split(r'(?s)/-!\s*(.*?)\s*-/',src)
 pre=chunks[0].strip()
 titles={0:T}
 for k,para in enumerate(chunks[1].split('\n## ')[1:],1):
  name,t=para.strip().split('\n',1)
  add(0,'route' if 4<=k<=7 else 'intro',k,name,t.strip(),pre if k==9 else '')
 assert len(pages)==11
 c=0
 for idx in range(3,len(chunks),2):
  raw=chunks[idx].strip()
  if raw.startswith('# '):
   c+=1
   title,desc=raw.split('\n',1)
   titles[c]=title.split('. ',1)[1]
   add(c,'start',0,titles[c],desc.strip())
  elif raw.startswith('## Plate '):
   head,body=raw.split('\n',1)
   add(c,'plate',0,head[len('## Plate '):],body.strip())
  elif raw.startswith('## '):
   head,t=raw.split('\n',1)
   _,number,name=head.split(' ',2)
   k=int(number.split('.')[1])
   code=chunks[idx+1].strip()
   nm=re.findall(r'(?m)^(?:theorem|lemma) (\w+)',code)
   assert len(nm)==1,number
   add(c,'text',k,name,t.strip())
   add(c,'lab',k,nm[0],chunks[idx+2].strip(),code)
 assert c==count
 titles[count+1]='Proof finder'
 for i in range(6):add(count+1,'index',i,'Chapters '+str(i*4+1)+' to '+str(i*4+4))
 assert len(pages)==length+1,len(pages)
 return titles,pages
titles,pages=parse()
first={c:next(i for i,p in enumerate(pages) if p and p['ch']==c) for c in titles}
names={p['title']:i for i,p in enumerate(pages) if p and p['kind']=='lab'}
assert len(names)==width*count
def mk_math():
 # Convert TeX enclosed in Verso math roles to native MathML, once for both media.
 fs=list(dict.fromkeys(m[0] for p in pages if p for m in re.finditer(r'\${1,2}`[^`]+`',p['body'])))
 js=r"""
const katex = require(process.env.KATEX_JS || 'katex');
const eqs = JSON.parse(require('fs').readFileSync(0,'utf8'));
process.stdout.write(JSON.stringify(eqs.map(t=>{
 const d=t.startsWith('$$');
 try{return katex.renderToString(t.slice(d?3:2,-1),{output:"mathml",displayMode:d,throwOnError:true,strict:"ignore",trust:false})}
 catch(e){console.error(t,e.message);process.exitCode=1;return ""}
})));
"""
 r=subprocess.run(['node','-e',js],input=json.dumps(fs).encode(),stdout=subprocess.PIPE,check=True)
 def clean(t):
  x=t[t.index('<math'):t.index('</math>')+7]
  x=re.sub(r'<annotation.*?</annotation>','',x,flags=re.S).replace('<semantics>','').replace('</semantics>','')
  x=re.sub(r'&([a-zA-Z]+);',lambda m:m[0] if m[1] in ('lt','gt','amp','quot','apos') else html.unescape(m[0]),x)
  # KaTeX emits an extra function-application operator in standalone subscripts
  # and redundant operator wrappers around equality in distribution.
  x=x.replace('<mo>⁡</mo>', '').replace('<mo><mover><mo><mo>=</mo></mo><mi>d</mi></mover></mo>', '<mover><mo>=</mo><mi>d</mi></mover>')
  # Flatten KaTeX's nested operator for list concatenation.
  x=x.replace('<mo>+</mo><mtext> ⁣</mtext><mo>+</mo>', '++')
  # MathML token elements contain text, including the binary mod operator.
  x=x.replace('<mrow><mi mathvariant="normal">m</mi><mi mathvariant="normal">o</mi><mi mathvariant="normal">d</mi></mrow></mo>', 'mod</mo>')
  # MathML Core delegates these alphabets to Unicode mathematical characters.
  for style,chars in [('double-struck',dict(zip('ERPCQ','𝔼ℝℙℂℚ'))),
                      ('script',dict(zip('SCB','𝒮𝒞ℬ'))),('bold',{'1':'𝟏','11':'𝟏𝟏'})]:
   for a,b in chars.items():
    x=x.replace(f'mathvariant="{style}">{a}<', f'mathvariant="normal">{b}<')
  ET.fromstring(x)
  return x
 return dict(zip(fs,map(clean,json.loads(r.stdout))))
eqs=mk_math()
def body(s):
 def rich(t):
  r=e(t,quote=False)
  r=re.sub(r'\*\*(.+?)\*\*',r'<strong>\1</strong>',r)
  r=re.sub(r'\[([^]]+)\]\((https?://[^)]+)\)',r'<a href="\2">\1</a>',r)
  return r
 out=[]
 for para in re.split(r'\n\s*\n',s):
  if not para:continue
  bits=re.split(r'(\${1,2}`[^`]+`)',para)
  t=''.join(eqs[x] if x in eqs else rich(x) for x in bits)
  t=re.sub(r'(<math [^>]*>(?:(?!</math>).)*</math>)([.,?!])',r'<span class="joined">\1\2</span>',t)
  if para.startswith('$$'):out.append('<div class="equation">'+t+'</div>')
  else:out.append('<p>'+t+'</p>')
 return ''.join(out)

def row(no,pg,t):
 return f'<div class="row"><span>{no}</span><span>{link(pg,t)}</span><span>{pg}</span></div>'
def page(n):
 p=pages[n];k=p['k'];c=p['ch'];kind=p['kind']
 if n==1:return '<section id="p1" class="cover">'+cover()+'</section>'
 label='Prologue';extra='';run=T;t=p['title']
 if 1<=c<=count:
  part=(c-1)//group
  run=f'{rom[part]}   /   {parts[part]}'
  label=f'{c}.{k}    /    {titles[c]}'
  if kind=='start':
   label=f'Chapter {c:02d}   /   {parts[part]}'
   extra+=row('Fig.',n+1,pages[n+1]['title'])
   for l in range(1,width+1):
    pg=n+l*2
    extra+=row(f'{c}.{l}',pg,pages[pg]['title'])
  if kind=='plate':label=f'Figure {c:02d}   /   {parts[part]}'
  if kind=='lab':
   label=f'Lean 4    /    {c}.{k}     /     {B}'
   t=B+'.'+t
 elif kind=='route':
  label=f'Contents    /    Part {rom[k-4]}'
  for j in range(1+(k-4)*group,1+(k-3)*group):extra+=row(f'{j:02d}',first[j],titles[j])
 elif kind=='index':
  label='Proof finder    /    Lean declarations'
  for j in range(4*k+1,4*k+5):
   extra+='<h3>'+link(first[j],str(j)+'. '+titles[j])+'</h3><div class="proofgrid">'
   for l in range(1,width+1):
    pg=first[j]+2*l+1
    extra+=f'<div><span>{link(pg,pages[pg]["title"])}</span> <b>{pg}</b></div>'
   extra+='</div>'
 code='' if not p['code'] else '<pre><code>'+e(p['code'])+'</code></pre>'
 text=body(p['body'])
 if kind=='plate':text=figure(c,t)+text
 elif kind=='lab':text=code+text
 else:text+=extra+code
 return f'<section id="p{n}" class="{kind}"><div class="content"><div class="label">{e(label)}</div><h2>{e(t)}</h2>{text}</div><div class="foot"><span>{link(5,run)}</span><b>{n}</b></div></section>'
frags=['']+[page(i) for i in range(1,length+1)]
css="""
body{margin:auto;padding:0;background:white;color:#162c3b;font-family:Georgia,serif;line-height:1.53}
section, .content{box-sizing:border-box}
section{max-width:39em;margin:0 auto;padding:1.6em 1.2em;break-before:page}
.label,.foot,.row{font-family:"Segoe UI",Arial,sans-serif}
.label{color:#00766f;font-weight:650;letter-spacing:.06em;font-size:.74em;line-height:1.35;text-transform:uppercase}
h2{font-weight:normal;color:#122d43;font-size:1.85em;line-height:1.1;letter-spacing:-.025em;margin:.36em 0 .65em}
p{margin:.72em 0;orphans:2;widows:2}
strong{color:#9f3a1e}
.joined{white-space:nowrap;display:inline-block}
svg{display:block;width:100%;height:auto}
.cover{padding:0}
.cover svg{margin:auto}
a{color:#00635f;text-decoration:underline;text-underline-offset:.14em}
.row{border-bottom:1px solid #d2dddc;font-size:.93em;line-height:1.24;padding:.46em 0;display:flex;gap:.8em;align-items:baseline;justify-content:space-between}
.row a{text-decoration:none}
.row span:last-child{margin-left:auto;text-align:right;white-space:nowrap}
.row span:first-child{color:#17475a}
.routes .row{padding:.66em 0}
.routes .row span:first-child{color:#ac4221;font-weight:bold}
.foot{display:flex;align-items:baseline;justify-content:space-between;border-top:1px solid #abc1bf;padding-top:.6em;margin-top:1.4em;color:#1a4557;font-size:.78em}
.foot a{color:#355768;text-decoration:none}
.foot b{font-size:1.1em}
pre{font: .81em/1.37 Consolas,"DejaVu Sans Mono",monospace;white-space:pre-wrap;overflow-wrap:anywhere;padding:.85em;background:#eef5f4;border-left:.2em solid #378e81;color:#102c40}
code{font:inherit}
math{font-family:"Cambria Math","Latin Modern Math",math;font-size:1.04em}
.equation{display:block;text-align:center;overflow-x:auto;margin:.75em 0;font-size:1.08em;color:#142e46}
.equation math{margin:0 auto;display:block math}
.lab h2{color:#00615f}
.index .row{font-size:.9em}
"""
printcss="""
@page{size:5.5in 8.5in;margin:0}
@media screen{body{font-size:1.13em}.content{overflow-wrap:anywhere}section{border-bottom:1px solid #eee}}
@media print{
html,body{width:528px;margin:0;padding:0;-webkit-print-color-adjust:exact;print-color-adjust:exact}
section{position:relative;break-before:auto;break-after:page;margin:0;width:528px;height:815.8px;max-width:none;padding:48px 50px 0}
section:last-child{break-after:auto}
.cover{padding:0}
.cover svg{width:528px;height:815.8px}
.foot{position:absolute;bottom:31px;left:50px;right:50px;font-size:11.5px}
.foot b{font-size:13px}
.content{font-size:16px;line-height:1.48}
.label{font:600 11.4px/1.32 "Segoe UI",Arial,sans-serif;letter-spacing:.065em}
h2{font-size:29px;line-height:1.13;letter-spacing:-.026em}
.equation{overflow:visible}
.equation math{width:max-content;max-width:none}
pre{margin-bottom:0;font-size:13px}
.index .row{font-size:14px;padding:3.5px 0}
.row{font-size:14.5px}
a{text-decoration:none}
.notes a{color:#006760}
}
"""

css+="""
h3{font-size:1.03em;margin:.9em 0 .3em}
.lab h2{font:600 1.24em/1.17 Consolas,monospace;overflow-wrap:anywhere}
.lab p{font-size:.94em}
.index .row{font-size:.86em;padding:.31em 0}
.start .row{font-size:.88em;padding:.43em 0}
.route .row{font-size:.91em;padding:.56em 0}
.start .row span:first-child,.route .row span:first-child{font-weight:bold;color:#9e3c25}
.index .row a{font-family:Consolas,monospace}
"""
css=css.replace('#00766f','#a33b1d').replace('#00635f','#934125').replace('#eef5f4','#eff4f7').replace('#378e81','#b54625').replace('#00615f','#90361f')
css+="""
.index h3{font-size:.96em;margin:1em 0 .38em;border-bottom:1px solid #a9b9be;padding-bottom:.24em}
.index h3 a{color:#163047;text-decoration:none}
.proofgrid{display:grid;grid-template-columns:1fr 1fr;column-gap:1.1em;row-gap:.13em;font: .84em/1.52 Consolas,monospace}
.proofgrid div{display:flex;justify-content:space-between;gap:.2em}
.proofgrid span{overflow-wrap:anywhere;min-width:0}
.proofgrid b{color:#526b78;font:.91em/1.65 Arial,sans-serif}
.plate svg{background:#f5f5f2;margin:.45em 0 1.2em}
.plate p{font-size:.98em}
.start .row{padding:.31em 0}
@media screen and (max-width:33em){.proofgrid{grid-template-columns:1fr}}
"""
save(B+'.html','<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>'+e(T)+' · '+B+'</title><style>'+css+printcss+'</style></head><body>'+''.join(frags)+'</body></html>')
def epub():
 ns='http://www.w3.org/1999/xhtml'
 def xhtml(title,content):
  return f'<?xml version="1.0" encoding="utf-8"?><html xmlns="{ns}" xmlns:epub="http://www.idpf.org/2007/ops" xml:lang="en" lang="en"><head><title>{e(title)}</title><link rel="stylesheet" type="text/css" href="styles.css"/></head><body>{content}</body></html>'
 manifest=['<item id="toc" properties="nav" href="nav.xhtml" media-type="application/xhtml+xml"/>','<item id="css" href="styles.css" media-type="text/css"/>','<item id="cover" href="cover.svg" media-type="image/svg+xml" properties="cover-image"/>']
 spine=[];nav=[];numbers=[];documents={}
 def add(code,attr,title,content):
  fn=code+'.xhtml'
  manifest.append(f'<item id="{code}" href="{fn}" media-type="application/xhtml+xml"{attr}/>')
  spine.append(f'<itemref idref="{code}"/>')
  documents[fn]=xhtml(title,content)
 add('jacket','','Cover','<section id="p1" class="cover"><img src="cover.svg" style="width:100%" alt="Integer Programming, C33"/></section>')
 spine.append('<itemref idref="toc"/>')
 for c in titles:
  title=(str(c)+'. ' if 0<c<=count else '')+(titles[c] if c else 'Introduction and contents')
  nav.append(f'<li><a href="ch{c}.xhtml">{e(title)}</a></li>')
  content=''
  for n in range(max(first[c],2),first.get(c+1,length+1)):
   numbers.append(f'<li><a href="ch{c}.xhtml#p{n}">{n}</a></li>')
   frag=frags[n].replace('href="#p5">','href="nav.xhtml">')
   frag=re.sub('href="#p([0-9]+)"',lambda m:'href="ch'+str(pages[int(m[1])]['ch'])+'.xhtml#p'+m[1]+'"',frag)
   content+=frag
  props=' '.join(k for k in ('mathml','svg') if ('<math' if k=='mathml' else '<svg') in content)
  add('ch'+str(c),' properties="'+props+'"' if props else '',title,'<h1>'+e(title)+'</h1>'+content)
 documents['nav.xhtml']=xhtml('Contents','<nav epub:type="toc"><h1>Integer Programming</h1><ol>'+''.join(nav)+'</ol></nav><nav epub:type="page-list" hidden="hidden"><h2>Print pages</h2><ol><li><a href="jacket.xhtml#p1">1</a></li>'+''.join(numbers)+'</ol></nav>')
 documents['cover.svg']=cover()
 documents['content.opf']='''<?xml version="1.0" encoding="UTF-8"?>
<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="bookid">
<metadata xmlns:dc="http://purl.org/dc/elements/1.1/"><dc:identifier id="bookid">urn:uuid:4d97cf08-669d-52b8-a91a-2d6d6ef5f169</dc:identifier><dc:title>Integer Programming</dc:title><dc:language>en</dc:language><dc:creator>AItoBit Mathematics Series</dc:creator><dc:subject>Integer programming</dc:subject><meta property="dcterms:modified">2026-12-29T00:00:00Z</meta></metadata><manifest>'''+''.join(manifest)+'</manifest><spine>'+''.join(spine)+'</spine></package>'
 with zipfile.ZipFile('C33.epub','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  z.writestr('mimetype','application/epub+zip',compress_type=zipfile.ZIP_STORED)
  z.writestr('META-INF/container.xml','<?xml version="1.0"?><container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles><rootfile full-path="EPUB/content.opf" media-type="application/oebps-package+xml"/></rootfiles></container>')
  z.writestr('EPUB/styles.css',css.replace('break-before:page','break-before:auto')+'h1,nav{margin:1em;font-family:sans-serif}nav li{margin:.7em 0}.content{overflow-wrap:anywhere}')
  for name,x in documents.items():
   ET.fromstring(x)
   z.writestr('EPUB/'+name,x)
  for name,x in documents.items():
   for url in re.findall('href="([^"]+)"',x):
    if url.startswith('https://') or url=='styles.css':continue
    fn,_,pid=url.partition('#')
    assert fn in documents and (not pid or 'id="'+pid+'"' in documents[fn]),(name,url)
epub()
def printbook():
 from playwright.sync_api import sync_playwright
 import pymupdf as pdf
 with sync_playwright() as pw:
  b=pw.chromium.launch(channel=os.getenv('C33_CHROME','chrome'),headless=True,args=['--disable-gpu'])
  tab=b.new_page();tab.set_default_timeout(240000)
  tab.emulate_media(media='print')
  tab.goto(P('C33.html').resolve().as_uri(),wait_until='load',timeout=180000)
  tab.evaluate('document.fonts.ready')
  report=tab.evaluate("""()=>Array.from(document.querySelectorAll('.content')).map((v,j)=>{
   const id=j+2, eqs=[...v.querySelectorAll('.equation math')],code=v.querySelector('pre');
   function fit(){
    for(let el of eqs){el.style.fontSize='';let w=el.getBoundingClientRect().width;
      if(w>425)el.style.fontSize=(parseFloat(getComputedStyle(el).fontSize)*425/w)+'px'}
    for(let el of v.querySelectorAll('p math')){
      if(el.getBoundingClientRect().width>420)el.style.fontSize='0.88em'
    }
   }
   fit()
   if(code)while(code.scrollWidth>code.clientWidth+1 && parseFloat(getComputedStyle(code).fontSize)>11)code.style.fontSize=(parseFloat(getComputedStyle(code).fontSize)-.25)+'px'
   let size=16, lh=1.48;
   while(v.offsetHeight>678 && lh>1.36){lh-=.03;v.style.lineHeight=lh}
   while(v.offsetHeight>678 && size>12.25){size-=.25;v.style.fontSize=size+'px';if(code){code.style.fontSize=(size*.795)+'px';code.style.lineHeight=1.32};fit()}
   if(v.offsetHeight<560 && !code){v.style.lineHeight=1.58;v.style.fontSize='16.5px';fit()}
   if(v.offsetHeight>685){v.style.lineHeight=lh;v.style.fontSize=size+'px';fit()}
   let bad=[...v.querySelectorAll('p,pre,math,svg,h2,.proofgrid,h3')].filter(n=>{let r=n.getBoundingClientRect(),c=v.getBoundingClientRect();return r.left<c.left-3||r.right>c.right+3}).map(a=>a.textContent.slice(0,75));
   return {id,h:v.offsetHeight,sz:parseFloat(getComputedStyle(v).fontSize),bad,small:eqs.filter(x=>parseFloat(getComputedStyle(x).fontSize)<12).length}
  })""")
  print('Page metrics',min(x['h'] for x in report),max(x['h'] for x in report),'minimum size',min(x['sz'] for x in report),flush=True)
  bad=[x for x in report if x['h']>687 or x['bad'] or x['small']]
  print('Inspect',bad[:20],flush=True)
  if os.getenv('C33_REPORT'):save(os.getenv('C33_REPORT'),json.dumps(report))
  data=tab.pdf(prefer_css_page_size=True,print_background=True,tagged=False)
  b.close()
 d=pdf.open(stream=data,filetype='pdf')
 assert len(d)==length,len(d)
 toc=[[1,'Integer Programming',1],[1,'Introduction',2],[1,'Contents',5]]
 for i,t in list(titles.items())[1:]:
  if i<=count and i%group==1:toc.append([1,parts[i//group],first[i]])
  toc.append([2 if i<=count else 1,(str(i)+'. ' if i<=count else '')+t,first[i]])
  if i<=count:
   for j in range(1,width+1):
    pg=first[i]+2*j
    toc.append([3,str(i)+'.'+str(j)+' '+pages[pg]['title'],pg])
 d.set_toc(toc)
 d.set_metadata(dict(title='Integer Programming',author='AItoBit Mathematics Series',subject='C33 · Formulations, integrality and certificates'))
 d.save('C33.pdf',garbage=4,deflate=True,use_objstms=1)
 d.close()
if __name__=='__main__' and '--web-only' not in sys.argv:printbook()
