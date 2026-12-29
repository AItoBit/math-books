"""Render the Verso module in this directory into native MathML and print."""
import os,sys,json,re,subprocess,zipfile,html,math
from pathlib import Path as P
from html import escape as e
from math import sin,cos,pi,sqrt
from xml.etree import ElementTree as ET
base=P(__file__).resolve().parent
os.chdir(base)
B=base.name
deep=B=="C29"
T='Theory of Deep Learning' if deep else 'Scientific Machine Learning'
subtitle='Representation, training and generalization' if deep else 'From physical residuals to learned operators'
count=40 if deep else 20
length=450 if deep else 400
group=count//4
width=5 if deep else 9
src=P(B+'.lean').read_text(encoding='utf8')
def save(name,s):P(name).write_bytes(s.encode('utf8'))
def link(pg,t):return f'<a href="#p{pg}">{e(str(t))}</a>'
def cover():
 c='#211f41' if deep else '#082f35'
 a='#ffc08e' if deep else '#f9c875'
 b='#b8b1ff' if deep else '#9be6d9'
 s=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 550 850" width="550" height="850" role="img" aria-label="{T}"><title>{T}</title><rect width="550" height="850" fill="{c}"/>']
 def tx(t,x,y,sz,color='#fff8ee',f='Georgia,serif',w='normal',ls=0):
  s.append(f'<text x="{x}" y="{y}" font-family="{f}" fill="{color}" font-size="{sz}" font-weight="{w}" letter-spacing="{ls}">{t}</text>')
 tx('AItoBit    /    RESEARCH MATHEMATICS',42,58,13,b,'Arial,sans-serif','bold',1.4)
 tx(B,444,61,27,a)
 s.append(f'<path d="M42 86H508" stroke="{b}" stroke-opacity=".6"/>')
 if deep:
  tx('Theory of',38,173,74,ls=-2)
  tx('Deep Learning',37,266,71,ls=-2.7)
 else:
  tx('Scientific',37,171,70,ls=-2)
  tx('Machine',37,247,70,ls=-2)
  tx('Learning',37,323,70,ls=-2)
 tx(subtitle,42,319 if deep else 371,19,b)
 if deep:
  for j in range(43):
   pts=[]
   for i in range(10):
    q=(i*7)%10
    x=-10+65*i+16*sin(j*.095+i*.8)
    y=392+j*5.35+(-51 if i%2 else 72)+32*cos(.105*j+q)
    pts.append('%.2f,%.2f'%(x,y))
   col=a if 9<=j<=16 else b
   s.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{col}" stroke-width="1.35"/>')
 else:
  for j in range(42):
   pts=[]
   for i in range(111):
    x=i*5
    y=448+j*6
    for k in range(3):
     yc=537+50*sin(2*k+1)
     x0=95+185*k
     r=((x-x0)**2+(y-yc)**2)**.5
     y+=33*math.exp(-r*r/11000)*sin(r*.105+k)
    pts.append('%.2f,%.2f'%(x,y))
   col=a if 21<=j<=25 else b
   s.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{col}" stroke-width="1.2"/>')
 tx('MATHEMATICS    /    COMPUTATION',42,796,13,b,'Arial,sans-serif','bold',1.3)
 tx('Lean 4',425,798,22,a)
 return ''.join(s)+'</svg>'
rom=['I','II','III','IV']
parts=['Representation','Training dynamics','Learning guarantees','Sequence models'] if deep else ['Residuals and identification','Physical structure','Learning operators','Prediction and dynamics']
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
 if not deep:
  titles[count+1]='Proof finder'
  for i in range(10):add(count+1,'index',i,'Chapters '+str(i*2+1)+' and '+str(i*2+2))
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
   for l in range(1,width+1):
    pg=n+l*2-1
    extra+=row(f'{c}.{l}',pg,pages[pg]['title'])
  if kind=='lab':
   label=f'Lean 4    /    {c}.{k}     /     {B}'
   t=B+'.'+t
 elif kind=='route':
  label=f'Contents    /    Part {rom[k-4]}'
  for j in range(1+(k-4)*group,1+(k-3)*group):extra+=row(f'{j:02d}',first[j],titles[j])
 elif kind=='index':
  label='Proof finder    /    Lean declarations'
  for j in range(2*k+1,2*k+3):
   extra+='<h3>'+e(titles[j])+'</h3>'
   for l in range(1,width+1):
    pg=first[j]+2*l
    extra+=row(f'{j}.{l}',pg,pages[pg]['title'])
 code='' if not p['code'] else '<pre><code>'+e(p['code'])+'</code></pre>'
 text=body(p['body'])
 if kind=='lab':text=code+text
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
if deep:
 css=css.replace('#00766f','#514987').replace('#00635f','#4f438a').replace('#eef5f4','#f1f0fa').replace('#378e81','#766abb').replace('#00615f','#453a82')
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
 add('jacket','','Cover','<section id="p1" class="cover"><img src="cover.svg" style="width:100%" alt="Scientific Machine Learning, C28"/></section>')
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
 documents['nav.xhtml']=xhtml('Contents','<nav epub:type="toc"><h1>Scientific Machine Learning</h1><ol>'+''.join(nav)+'</ol></nav><nav epub:type="page-list" hidden="hidden"><h2>Print pages</h2><ol><li><a href="jacket.xhtml#p1">1</a></li>'+''.join(numbers)+'</ol></nav>')
 documents['cover.svg']=cover()
 documents['content.opf']='''<?xml version="1.0" encoding="UTF-8"?>
<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="bookid">
<metadata xmlns:dc="http://purl.org/dc/elements/1.1/"><dc:identifier id="bookid">urn:uuid:74fdfa90-e325-5a3a-9c70-d269e7714fcc</dc:identifier><dc:title>Scientific Machine Learning</dc:title><dc:language>en</dc:language><dc:creator>AItoBit Mathematics Series</dc:creator><dc:subject>Scientific machine learning</dc:subject><meta property="dcterms:modified">2026-12-29T00:00:00Z</meta></metadata><manifest>'''+''.join(manifest)+'</manifest><spine>'+''.join(spine)+'</spine></package>'
 with zipfile.ZipFile('C28.epub','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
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
  b=pw.chromium.launch(channel=os.getenv('C28_CHROME','chrome'),headless=True,args=['--disable-gpu'])
  tab=b.new_page();tab.set_default_timeout(240000)
  tab.emulate_media(media='print')
  tab.goto(P('C28.html').resolve().as_uri(),wait_until='load',timeout=180000)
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
   let bad=[...v.querySelectorAll('p,pre,math,svg,h2')].filter(n=>{let r=n.getBoundingClientRect(),c=v.getBoundingClientRect();return r.left<c.left-3||r.right>c.right+3}).map(a=>a.textContent.slice(0,75));
   return {id,h:v.offsetHeight,sz:parseFloat(getComputedStyle(v).fontSize),bad,small:eqs.filter(x=>parseFloat(getComputedStyle(x).fontSize)<12).length}
  })""")
  print('Page metrics',min(x['h'] for x in report),max(x['h'] for x in report),'minimum size',min(x['sz'] for x in report),flush=True)
  bad=[x for x in report if x['h']>687 or x['bad'] or x['small']]
  print('Inspect',bad[:20],flush=True)
  if os.getenv('C28_REPORT'):save(os.getenv('C28_REPORT'),json.dumps(report))
  data=tab.pdf(prefer_css_page_size=True,print_background=True,tagged=False)
  b.close()
 d=pdf.open(stream=data,filetype='pdf')
 assert len(d)==length,len(d)
 toc=[[1,'Scientific Machine Learning',1],[1,'Introduction',2],[1,'Contents',5]]
 for i,t in list(titles.items())[1:]:
  if i<=count and i%group==1:toc.append([1,parts[i//group],first[i]])
  toc.append([2 if i<=count else 1,(str(i)+'. ' if i<=count else '')+t,first[i]])
 d.set_toc(toc)
 d.set_metadata(dict(title='Scientific Machine Learning',author='AItoBit Mathematics Series',subject='C28 · From physical residuals to learned operators'))
 d.save('C28.pdf',garbage=4,deflate=True,use_objstms=1)
 d.close()
if __name__=='__main__' and '--web-only' not in sys.argv:printbook()
