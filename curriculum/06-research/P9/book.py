"""Build P9 reading editions from the literate module. See README for dependencies."""
import os,re,sys,html,json,zipfile,subprocess
from pathlib import Path as P
from xml.etree import ElementTree as ET
from html import escape as e
from math import cos, sin
from figures import figure
base=P(__file__).resolve().parent
os.chdir(base)
src=P('P9.lean').read_text(encoding='utf8')
def save(name,s):P(name).write_bytes(s.encode('utf8'))
def link(pg,t):return f'<a href="#p{pg}">{e(str(t))}</a>'
def cover():
 s=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 550 850" width="550" height="850" role="img" aria-label="P9 Random Matrices. From closed walks to spectral universality."><title>Random Matrices</title><rect width="550" height="850" fill="#102c40"/>']
 def tx(t,x,y,sz,c='#fdf6e7',f='Georgia,serif',w='normal',ls=0):
  s.append(f'<text x="{x}" y="{y}" font-family="{f}" fill="{c}" font-size="{sz}" font-weight="{w}" letter-spacing="{ls}">{t}</text>')
 tx('AItoBit    /    RESEARCH MATHEMATICS',44,59,13,'#8de1d0','Arial,sans-serif','bold',1.5)
 tx('P9',460,62,29,'#ffb475')
 s.append('<path d="M44 86H506" stroke="#517888"/>')
 tx('Random',38,192,91,ls=-3)
 tx('Matrices',38,285,91,ls=-3)
 tx('From closed walks to spectral universality',45,334,21,'#bfe9e2')
 for i in range(55):
  a=(i-27)/27
  path=[]
  for x in range(-5,560,4):
   u=(x-270)/160
   y=560+130*a*(0.76+0.5*cos(2.4*u+0.9*a))+48*sin(2.8*u+1.2*a)+17*u
   path.append('%d,%.2f'%(x,y))
  col='#ffad72' if 17<=i<=21 else '#86e7d6' if i<35 else '#71bbc8'
  s.append(f'<polyline points="{" ".join(path)}" fill="none" stroke="{col}" stroke-width="{1.65 if i%4==0 else 1}" />')
 tx('PROBABILITY    /    SPECTRAL THEORY',44,797,13,'#bfe9e2','Arial,sans-serif','bold',1)
 tx('Lean 4',426,798,22,'#ffb475')
 return ''.join(s)+'</svg>'
parts=['Walks and fluctuations','Covariance and signals','Resolvents and local laws','Eigenvalues as particles']
rom=['I','II','III','IV']
def parse():
 pages=[None,dict(title='Random Matrices',kind='cover',body='',ch=0,code='',k=0)]
 chunks=re.split(r'(?s)/-!\s*(.*?)\s*-/',src)
 pre=chunks[0].strip()
 titles={}
 ch=k=0
 for idx in range(1,len(chunks),2):
  raw=chunks[idx].strip()
  code=chunks[idx+1].strip()
  if code=='end P9':code=''
  for sec in re.split(r'(?m)(?=^##? )',raw):
   if not sec.strip():continue
   h,_,b=sec.strip().partition('\n')
   if h.startswith('# '):
    ch=len(titles)
    titles[ch]=re.sub(r'^# (?:\d+\. )?','',h)
    k=0
    continue
   assert h.startswith('## '),h
   k+=1
   t=h[3:]
   kind='text'
   if ch==0:kind='route' if 4<=k<=7 else 'preface'
   if ch==33:kind='problem'
   if ch==34:kind='notes'
   if t.startswith('Lean · '):kind='lab';t=t[7:]
   if t.startswith('Figure '):kind='plate';t=t.split(' · ')[1]
   b=b.strip()
   pages.append(dict(title=t,body=b,kind=kind,k=k,ch=ch,code=''))
  if code:
   assert pages[-1]['kind']=='lab'
   pages[-1]['code']=code
 assert len(pages)==397,len(pages)
 pages[396]['code']=pre
 for i in range(4):
  pages.append(dict(title=parts[i],kind='index',body='',ch=35,k=i+1,code=''))
 titles[35]='Subject index'
 return titles,pages
titles,pages=parse()
first={c:next(i for i,p in enumerate(pages) if p and p['ch']==c) for c in titles}
names={n:i for i,p in enumerate(pages) if p for n in re.findall(r'(?m)^theorem (\w+)',p['code'])}
assert len(names)==len(re.findall(r'(?m)^theorem ',src))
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
# Index keyed by chapter.section. Page numbers are resolved from the actual book.
index=[
'Almost sure convergence=4.5,5.8,8.2|Catalan numbers=2.8,3.1,7.6|Closed walks=2.1,7.3|Cycle statistics=6.2,6.8|Degree expansion=7.1,7.8|Dyck paths=2.7,3.2|Empirical measure=1.2,4.6|Gaussian fluctuations=6.5,6.7|Hoffman–Wielandt bound=5.3,5.4|Isolated vertices=8.7|Multiplicity of an edge=2.2,7.2|Noncrossing pairs=3.10|Odd moments=2.5|Rank perturbation=5.2,7.10|Semicircle law=3.4,4.8,5.7|Signs on a graph=1.8,6.1|Sparse edge=8.9,8.10|Star components=8.8|Truncation=5.6,5.10|Variance of a trace=1.7,4.4',
'Alignment=14.6,14.8|Aspect ratio=9.2,12.9|Branch selection=12.2,12.7,14.5|Companion matrix=9.2,12.6|Concentration criterion=10.9|Covariance risk=9.6,9.9|Degrees of freedom=15.9|Gaussian comparison=13.4,13.5|Interpolation threshold=15.6,15.7|Inverse update=11.2,11.10|Isotropy=9.8,10.1|Marchenko–Pastur law=11.9,12.4|Noise edge=12.10,13.7|Population gaps=16.6,16.8|Principal components=9.1,14.1|Quadratic form=10.2,10.5|Ridge regression=15.2,15.4|Secular equation=14.2|Shrinkage=9.9|Zero eigenvalues=9.2,12.4',
'Additive perturbation=22.5,22.6|Averaging=20.1,20.5,20.8|Bulk estimate=19.1,19.9|Conditional projections=20.4|Contour integration=21.2,21.3|Correlation of entries=23.9,24.10|Cusp scaling=24.4,24.5|Delocalization=19.10,21.8|Dyson equation=23.2,23.9|Eigenvalue counts=17.5,21.5|Isotropic estimates=22.1,22.3|Mesh argument=19.7,19.9|Minor trace=17.9,23.4|Pearcey statistics=24.7,24.8|Poisson smoothing=17.3,17.4|Resolvent identity=17.7|Rigidity=21.6,21.7|Schur complement=18.2,18.5|Stability=18.9,23.8|Ward identity=17.8',
'Airy kernel=29.4,29.6|Circular law=31.4|Condition number=32.2,32.7|Determinantal process=26.5,27.1|Eigenvector overlap=32.3,32.5|Equilibrium measure=30.2,30.6|Gap probability=27.2,27.9|Ginibre matrix=31.1,32.1|Haar measure=25.6,27.5|Hermite functions=28.1,28.4|Integration of determinants=26.2|Logarithmic energy=30.2,30.3|Painlevé II=29.9,30.10|Projection kernel=26.4,26.7|Quartic potential=30.1,30.9|Radial independence=31.7|Schur coordinates=31.1,32.4|Sine kernel=27.8,28.9|Tracy–Widom law=29.6,29.9|Vandermonde factor=25.5,26.1']
def indexrows(i):
 for entry in index[i].split('|'):
  word,loc=entry.split('=')
  a=[first[int(c)]+int(k)-1 for c,k in [v.split('.') for v in loc.split(',')]]
  yield f'<div class="row"><span>{e(word)}</span><span>'+', '.join(link(g,g) for g in a)+'</span></div>'
def page(n):
 p=pages[n];k=p['k'];c=p['ch'];kind=p['kind']
 if n==1:return '<section id="p1" class="cover">'+cover()+'</section>'
 label='Prologue';extra='';run='Random Matrices';t=p['title']
 if 1<=c<=32:
  part=(c-1)//8
  run=f'{rom[part]}   /   {parts[part]}'
  label=f'{c}.{k}    /    {titles[c]}'
  if kind=='lab':label=f'Lean 4    /    Chapter {c}'
  if kind=='plate':label=f'Figure {c//2}    /    {parts[part]}';extra=figure(c//2)
 elif kind=='route':label=f'Contents    /    Part {rom[k-4]}'
 elif kind=='problem':label=f'Further problems    /    {k:02d}'
 elif kind=='notes':label='Reading notes' if k<=6 else 'Lean 4    /    Source guide'
 elif kind=='index':label=f'Subject index    /    Part {rom[k-1]}'
 if kind=='route':
  for j in range(1+(k-4)*8,9+(k-4)*8):
   extra+=f'<div class="row"><span>{j:02d}</span><span>{link(first[j],titles[j])}</span><span>{first[j]}</span></div>'
  extra='<div class="routes">'+extra+'</div>'
 if kind=='index':extra=''.join(indexrows(k-1))
 code='' if not p['code'] else '<pre><code>'+e(p['code'])+'</code></pre>'
 text=body(p['body'])
 if kind=='plate':text=extra+text
 else:text+=extra
 return f'<section id="p{n}" class="{kind}"><div class="content"><div class="label">{e(label)}</div><h2>{e(t)}</h2>{text}{code}</div><div class="foot"><span>{link(5,run)}</span><b>{n}</b></div></section>'
frags=['']+[page(i) for i in range(1,401)]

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
.index .row{font-size:14px;padding:5px 0}
.row{font-size:14.5px}
a{text-decoration:none}
.notes a{color:#006760}
}
"""
save('P9.html','<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Random Matrices · P9</title><style>'+css+printcss+'</style></head><body>'+''.join(frags)+'</body></html>')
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
 add('jacket','','Cover','<section id="p1" class="cover"><img src="cover.svg" style="width:100%" alt="Random Matrices, P9"/></section>')
 spine.append('<itemref idref="toc"/>')
 for c in titles:
  title=(str(c)+'. ' if 0<c<=32 else '')+(titles[c] if c else 'Introduction and contents')
  nav.append(f'<li><a href="ch{c}.xhtml">{e(title)}</a></li>')
  content=''
  for n in range(max(first[c],2),first.get(c+1,401)):
   numbers.append(f'<li><a href="ch{c}.xhtml#p{n}">{n}</a></li>')
   frag=frags[n].replace('href="#p5">','href="nav.xhtml">')
   frag=re.sub('href="#p([0-9]+)"',lambda m:'href="ch'+str(pages[int(m[1])]['ch'])+'.xhtml#p'+m[1]+'"',frag)
   content+=frag
  props=' '.join(k for k in ('mathml','svg') if ('<math' if k=='mathml' else '<svg') in content)
  add('ch'+str(c),' properties="'+props+'"' if props else '',title,'<h1>'+e(title)+'</h1>'+content)
 documents['nav.xhtml']=xhtml('Contents','<nav epub:type="toc"><h1>Random Matrices</h1><ol>'+''.join(nav)+'</ol></nav><nav epub:type="page-list" hidden="hidden"><h2>Print pages</h2><ol><li><a href="jacket.xhtml#p1">1</a></li>'+''.join(numbers)+'</ol></nav>')
 documents['cover.svg']=cover()
 documents['content.opf']='''<?xml version="1.0" encoding="UTF-8"?>
<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="bookid">
<metadata xmlns:dc="http://purl.org/dc/elements/1.1/"><dc:identifier id="bookid">urn:uuid:ee6802fa-6668-4a23-853b-e6aac1fa1799</dc:identifier><dc:title>Random Matrices</dc:title><dc:language>en</dc:language><dc:creator>AItoBit Mathematics Series</dc:creator><dc:subject>Random matrix theory</dc:subject><meta property="dcterms:modified">2026-12-29T00:00:00Z</meta></metadata><manifest>'''+''.join(manifest)+'</manifest><spine>'+''.join(spine)+'</spine></package>'
 with zipfile.ZipFile('P9.epub','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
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
  b=pw.chromium.launch(channel=os.getenv('P9_CHROME','chrome'),headless=True,args=['--disable-gpu'])
  tab=b.new_page();tab.set_default_timeout(240000)
  tab.emulate_media(media='print')
  tab.goto(P('P9.html').resolve().as_uri(),wait_until='load',timeout=180000)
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
   while(v.offsetHeight>678 && size>12.2){size-=.25;v.style.fontSize=size+'px';if(code)code.style.fontSize=(size*.795)+'px';fit()}
   if(v.offsetHeight<560 && !code){v.style.lineHeight=1.58;v.style.fontSize='16.5px';fit()}
   if(v.offsetHeight>685){v.style.lineHeight=lh;v.style.fontSize=size+'px';fit()}
   let bad=[...v.querySelectorAll('p,pre,math,svg,h2')].filter(n=>{let r=n.getBoundingClientRect(),c=v.getBoundingClientRect();return r.left<c.left-3||r.right>c.right+3}).map(a=>a.textContent.slice(0,75));
   return {id,h:v.offsetHeight,sz:parseFloat(getComputedStyle(v).fontSize),bad,small:eqs.filter(x=>parseFloat(getComputedStyle(x).fontSize)<12).length}
  })""")
  print('Page metrics',min(x['h'] for x in report),max(x['h'] for x in report),'minimum size',min(x['sz'] for x in report),flush=True)
  bad=[x for x in report if x['h']>687 or x['bad'] or x['small']]
  print('Inspect',bad[:20],flush=True)
  if os.getenv('P9_REPORT'):save(os.getenv('P9_REPORT'),json.dumps(report))
  data=tab.pdf(prefer_css_page_size=True,print_background=True,tagged=False)
  b.close()
 d=pdf.open(stream=data,filetype='pdf')
 assert len(d)==400,len(d)
 toc=[[1,'Random Matrices',1],[1,'Introduction',2],[1,'Contents',5]]
 for i,t in list(titles.items())[1:]:
  if i<=32 and i%8==1:toc.append([1,parts[i//8],first[i]])
  toc.append([2 if i<=32 else 1,(str(i)+'. ' if i<=32 else '')+t,first[i]])
 d.set_toc(toc)
 d.set_metadata(dict(title='Random Matrices',author='AItoBit Mathematics Series',subject='P9 · From closed walks to spectral universality'))
 d.save('P9.pdf',garbage=4,deflate=True,use_objstms=1)
 d.close()
if __name__=='__main__' and '--web-only' not in sys.argv:printbook()
