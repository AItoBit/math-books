from parse import *
from intro import *
import sys,re
bs=chr(92)
base=Path('base.tex').read_text()
D=HERE/'assets'
heading=lambda n: (f'Chapter {n}   /   '+chap[n]) if n<10 else 'Advanced studies'
def cmd(name,*values):return bs+name+''.join('{'+str(v)+'}' for v in values)
def page(tag,left,right,content,title='',depth=1):
 return '\n'+cmd('slot',tag,left,right,('' if not title else cmd('pdfbookmark['+str(depth)+']',title,tag+'mark'))+'\n'+content+'\n')+'\n'
def titled(tag,lab,sub,name,content,depth=0):
 return page(tag,lab,sub,cmd('smalltop',sub.upper())+cmd('bigtitle',name)+content,name,depth)
def sub(s):return cmd('sub',s)
def par(s):return cmd('prose',s)+'\n'
def link(t,l):return cmd('jumpto',t,l)
def row(t,l):return cmd('folioitem',t,l)+'\n'
def codeblock(code,fs=9.4):
 lines=code.splitlines()
 widest=max(map(len,lines))
 fs=min(fs,round(726/max(widest,1),2))
 def hl(s):
  z=''
  for word in re.split(r"(\b(?:lemma|theorem|have|by|rw|apply|refine|exact|simpa|simp|using|intro|let|obtain|constructor|fun|def|variable|namespace|open|import|abbrev|noncomputable|section|where|calc)\b)",s):
   if not word:continue
   if re.fullmatch(r'[a-z]+',word) and word in 'lemma theorem have by rw apply refine exact simpa simp using intro let obtain constructor fun def variable namespace open import abbrev noncomputable section where calc'.split():
    z+=cmd('textcolor','red' if word in ['lemma','theorem','def','import','abbrev'] else 'sea',word)
   else:
    for c in word:
     z+= ('\\ ' if c==' ' else cmd('char"'+format(ord(c),'04X'),'') if c in '\\{}#%$_^~&' else r'{\symface '+c+'}' if c in '⧸∮𝓝𝕜⋀' else c)
  return cmd('hbox',r'\strut '+z)
 return cmd('listing',fs,round(fs*1.22,2),'\n'.join(hl(l) for l in lines))
def item(v,inc=True,extra=False):
 k=v['kind']; code=v['code'];n=v['u']; nkey={'Lemma':'1','Theorem':'2','Example':'3','Exercise':'4','Workshop':'W'}[k]
 name=k.upper()+'  '+str(n)+'.'+nkey
 b=cmd('topic','red' if k in ['Exercise','Workshop'] else 'sea',name,v['title']) if k!='Workshop' else sub('Problem')
 b+=par(v['claim'])
 if 'hint' in v:b+=cmd('clue',v['hint'])
 b+=cmd('prooftext','Proof' if k in ['Lemma','Theorem'] else 'Solution',v['proof'])
 b+=cmd('scopenote',v['scope'])
 if inc:b+=codeblock(code,9.3 if not extra else 9.8)
 return b
def pair(u):
 a=units[u];v=a['items'];n=a['c'];tag='U'+str(u)
 codePage=u in split
 b=cmd('smalltop',f'UNIT   {u:02}     /     THEORY')+cmd('bigtitle',a['title'])+par(a['intro'])
 if codePage:b+=r'\vspace{8pt}'
 b+=item(v[0],not codePage)+r'\vfill\tline'+item(v[1],not codePage)
 if codePage:b+=r'\vfill\sub{Formal proofs}'+par('The Lean declarations for the lemma and theorem appear on page '+cmd('folio','L'+str(u))+'.')
 if u in [9,12,17,20,38,39,40]:b=r'\fontsize{11.15}{13.5}\selectfont '+b
 if u in [21,22,24,34,35,36]:b=r'\fontsize{12.35}{16.1}\selectfont '+b
 s=page(tag,heading(n),f'Unit {u:02}   /   Theory',b,f'{u:02}   '+a['title'])
 x=cmd('smalltop',f'UNIT   {u:02}     /     PRACTICE')+cmd('bigtitle',a['title'])

 x+=item(v[2],True,True)+r'\vfill\tline'+item(v[3],True,True)

 if u in [21,22,23,24,25,33,34,35,36,38]:x=r'\fontsize{12.5}{16.5}\selectfont '+x
 s+=page('P'+str(u),heading(n),f'Unit {u:02}   /   Practice',x)
 if codePage:
  for i,q in enumerate([v[:2],v[2:]] if u in longer else [v[:2]]):
   z=cmd('smalltop',f'LEAN 4     /     UNIT   {u:02}')+cmd('bigtitle',a['title'])
   for j,w in enumerate(q):
    if j:z+=r'\vfill'
    z+=cmd('topic','sea',w['kind'].upper(),w['title'])+codeblock(w['code'],9.45)
   z+=r'\vfill'+cmd('scopenote','Shared variables and definitions appear on page '+cmd('folio',f'H{n}')+'.')
   s+=page('L'+str(u)+('b' if i else ''),heading(n),f'Unit {u:02}   /   Formal proofs',z)
 return s
def workshop(n,w):
 p=cmd('smalltop',f'WORKSHOP   {n:02}     /     SYNTHESIS')+cmd('bigtitle',w['title'])+par(w['intro'])
 q=item(w,n not in splitw)
 if n in splitw:
  q+=r'\vfill'+sub('Reading the verification')+par('The formal proof continues on page '+cmd('folio',f'WL{n}')+'. Match its hypotheses to the data above before following the first step.')
 s=page(f'W{n}',heading(n),'Workshop',p+q,'Workshop   /   '+w['title'])
 if n in splitw:s+=page(f'WL{n}',heading(n),'Workshop   /   Formal proof',cmd('smalltop','WORKSHOP   /   LEAN 4')+cmd('bigtitle',w['title'])+codeblock(w['code'],10.2)+r'\vfill'+cmd('scopenote',w['scope']))
 return s
def chapter(n):
 label='Advanced studies' if n==10 else f'Chapter  {n:02}'
 t,caption,x,y=essays[n]
 s=cmd('smalltop',label.upper())+cmd('bigtitle',chap[n])+r'\vspace{5pt}'+cmd('includegraphics[width=\\linewidth]',f'figures/f{n}.pdf')+r'\par\vspace{4pt}'+r'{\sft{10.4}{13}\color{gray}\textbf{Figure '+str(n)+r'.}\quad '+caption+r'\par}\vfill'
 s+=r'\fontsize{12.3}{16.1}\selectfont '+sub(t)+par(x)+r'\vspace{8pt}'+par(y)+r'\vfill\tline'
 ids=[u for u,d in units.items() if min(d['c'],10)==n]
 s+=r'{\sft{10.5}{14}\textbf{Units}\quad '+r'\enspace / \enspace '.join(link('U'+str(i),f'{i:02}') for i in ids)+(r'\qquad '+link('W'+str(n),'Workshop') if n<10 else '')+r'\par}'
 return page('Ch'+str(n),'Analysis on Manifolds',label,s,label+'   /   '+chap[n],0)+''.join(pair(u) for u in ids)+(workshop(n,works[n]) if n<10 else '')
def contents():
 s=''
 for i,ns in enumerate([[1,2,3,4],[5,6,7],[8,9,10]]):
  q=r'{\sft{11.35}{15}'
  for n in ns:
   q+=r'\vspace{9pt}{\bfseries '+row('Ch'+str(n),(f'{n:02}' if n!=10 else 'A')+r'\quad '+chap[n])+'}'
   for u,d in units.items():
    if min(d['c'],10)==n:q+=row('U'+str(u),r'\hspace{18pt}'+f'{u:02}'+r'\quad '+d['title'])
   if n<10:q+=r'{\itshape '+row('W'+str(n),r'\hspace{18pt}Workshop\quad '+works[n]['title'])+'}'
   q+=r'\tline'
  if i==2:
   q+=sub('Reference pages')+row('Terms','Notation and conventions')+row('Inputs','Analytic results used in the proofs')+row('Lean','Reading a Lean proof')+row('H1','Chapter declarations and definitions')+row('Index','Subject index')+row('Verify','Verification record')
  s+=titled(['Units','Contents2','Contents3'][i],'Analysis on Manifolds',f'Contents    /    {i+1} of 3',['Foundations and analysis','Geometry and orientation','From periods to metrics'][i],q+'}',0)
 return s
def intro():
 return Path('front.tex').read_text() if Path('front.tex').exists() else ''
def ending():
 out=''
 for n in range(1,13):
  s=cmd('smalltop',f'LEAN 4   /   ATLAS.C{n}')+cmd('bigtitle',chap[n] if n<10 else units[n+32]['title'])
  s+=par('After the shared imports at the top of the Lean file, use these declarations for '+(link(f'Ch{n}',f'Chapter {n}') if n<10 else link(f'U{n+32}',f'Unit {n+32}'))+'.')+codeblock(pre[n],10.1)
  s+=sub('Find a declaration')+r'{\sft{11}{15}'
  for u,v in units.items():
   if n==v['c']:s+=row(f'U{u}',f'{u:02}   '+v['title'])
  if n<10:s+=row('W'+str(n),'Workshop   /   '+works[n]['title'])
  s+='}'
  out+=page(f'H{n}','Appendix   /   Lean context',f'Atlas.C{n}',s,f'Atlas.C{n}   /   Definitions',1)
 keys=sorted([(a['key'][0].upper()+a['key'][1:],u) for u,a in units.items()]+extraindex)
 for i in range(0,len(keys),31):
  s=r'{\sft{11.8}{16.3}'
  for k,u in keys[i:i+31]:s+=row(f'U{u}',r'\makebox[334pt][l]{'+k+r'}{\color{gray}\sft{9}{12}UNIT '+str(u).zfill(2)+r'}')
  out+=titled('Index' if not i else 'Ix'+str(i),'Reference','Subject index',keys[i][0][0]+'  –  '+keys[min(i+30,len(keys)-1)][0][0],s+'}')
 return out
extraindex=[('Absolute determinant',17),('Arc length',43),('Basis extension',1),('Borel image',17),('Boundary circulation',38),('Chain of boxes',37),('Continuous linear map',5),('Critical image',19),('Cylinder',24),('Derivative within a set',17),('Differential of a potential',31),('Diffeomorphism',18),('Domain of a chart',41),('Edge cancellation',36),('Exponential tail',15),('Fiber',1),('Flux through a face',37),('Form of degree zero',30),('Graph of a function',23),('Implicit graph',9),('Interior point',24),('Kernel',1),('Linear approximation',5),('Local inverse',8),('Metric on a plane',43),('Mixed partials',44),('Normalized density',20),('One-form',29),('Parabolic graph',43),('Path subdivision',35),('Period of a simple pole',40),('Positive transition',34),('Quotient by exact forms',42),('Rank and nullity',1),('Regular parametrization',22),('Simple pole',40),('Signed work',33),('Strict derivative',8),('Submersion',32),('Surface circulation',44),('Triangle of paths',39),('Velocity vector',29),('Weighted area',10),('Zero-flux field',37)]
split=set();longer=set();splitw=set()
split={42,43,44}
from models import render
s=base.replace('COVER','cover')+intro()+render(lessons,cmd,codeblock,page,par,sub,row)+contents()+''.join(chapter(n) for n in range(1,11))+ending()
if Path('verify.tex').exists():s+=Path('verify.tex').read_text()
(D/'Calculus.tex').write_text(s+r'\end{document}')
