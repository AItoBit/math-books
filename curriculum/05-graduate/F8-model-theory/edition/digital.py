"""Build an offline course reader and a reflowable EPUB 3 from the print manuscript."""
from pathlib import Path
import hashlib,json,zipfile,re,html
from lxml import etree
from html import escape as esc
chap=json.loads(Path('chapters.json').read_text())
page=json.loads(Path('pages.json').read_text())
proofs={m:Path('mathlib/'+m+'.lean').read_text() for m,t,b in chap if m}
lic=Path('LICENSE-Mathlib.txt').read_text()
css="""
body{margin:5%;font-family:Georgia,serif;line-height:1.6;color:#172f3f}
h1,h2,h3{line-height:1.22;break-after:avoid}h1{font-size:2em;letter-spacing:-.025em}
h2,h3,.meta,.foot,nav{font-family:system-ui,sans-serif}h2{margin-top:1.75em;font-size:1.18em;color:#00695f}h3{font-size:1em}
p{margin:.95em 0;orphans:3;widows:3;overflow-wrap:anywhere}a{color:#00695f;text-decoration-thickness:.07em;text-underline-offset:.17em}
strong,.marker{color:#914221}pre{background:#edf6f4;padding:1em;white-space:pre-wrap;overflow-wrap:anywhere;word-break:break-word;font-size:.8em;line-height:1.55;tab-size:2;border-left:.17em solid #78b5a9}
code{font-family:ui-monospace,monospace}li{margin-bottom:.6em}.meta{font-weight:bold;letter-spacing:.07em;font-size:.8em;text-transform:uppercase;color:#96502e}.foot{font-size:.9em;border-top:1px solid #b9cecd;padding-top:1.3em;margin-top:2.3em}
@media(prefers-color-scheme:dark){body{background:#112431;color:#f7f5ee}h2,a{color:#85dfcd}strong,.marker,.meta{color:#ffb787}pre{background:#172f3d}}
"""
def label(n):
    return ('Introduction' if n==0 else 'Chapter '+str(n))
def para(t):
    return '<p>'+re.sub(r'^(Exercise|Solution|Hint|Proof|Definition|Example|Proposition|Theorem|Counting principle|Elimination step|Safety theorem|Compactness for graph formulas)\. ',r'<strong>\1.</strong> ',esc(t))+'</p>'
def code(t):
    return '<pre><code>'+esc(t)+'</code></pre>'
def body(blocks,web):
    out=[]
    for k,t in blocks:
        if k=='code':
            out.append(('<details class="lean"><summary>Lean 4</summary>'+code(t)+'</details>') if web else code(t))
        elif k=='head':out.append('<h2>'+esc(t)+'</h2>')
        else:out.append(para(t))
    return ''.join(out)
def pages(web=False):
    def ref(s):return '#'+s if web else s+'.xhtml'
    def link(s,t):return '<a href="'+ref(s)+'">'+esc(t)+'</a>'
    result={}
    for n,(m,t,b) in enumerate(chap):
        source=link('proof-'+m,'Mathlib.ModelTheory.'+m) if m else ''
        cross='<p class="foot">Read the library proof in '+source+'.</p>' if m else ''
        route=[]
        if n:route.append(link('c'+str(n-1),'Previous'))
        route.append(link('toc','Contents'))
        if n+1<len(chap):route.append(link('c'+str(n+1),'Next chapter'))
        else:route.append(link('credits','Sources and license'))
        top=f'<div class="meta">{label(n)}  ·  Print page {page["chapters"][n]}</div><h1>{esc(t)}</h1>'
        result['c'+str(n)]=(t,top+body(b,web)+cross+'<p class="foot">'+' &#160; · &#160; '.join(route)+'</p>')
    for n,(m,t,b) in enumerate(chap):
        if not m:continue
        heading='Mathlib.ModelTheory.'+m
        back=link('c'+str(n),'Return to '+t)
        intro=f'<div class="meta">Proof companion · Print page {page["proofs"][m]}</div><h1>{esc(heading)}</h1>'
        info='<p>'+back+' · '+link('credits','Attribution and license')+'</p>'
        result['proof-'+m]=(heading,intro+info+code(proofs[m])+info)
    result['credits']=('Sources and license','<h1>Sources and license</h1>'+para('The course develops first-order logic through directed graphs, general signatures, model constructions and applications. Lean 4.36.0 checks the 56 named theorems in the teaching file, including the theorem on compactness for graph formulas. The library readings are separate works. A discussion in words may specialize a library theorem or give an informal argument.')+para('The proof companion reproduces 34 Mathlib.ModelTheory modules from leanprover-community/mathlib4, version v4.36.0. The original copyright, authorship and license notices appear at the start of each source. Line wrapping adapts to the display. The following license applies to those modules.')+'<p>'+link('toc','Contents')+'</p>'+code(lic))
    return result
def navigation(items,web):
    links=[]
    for key,(name,t) in items.items():
        target=('#'+key if web else key+'.xhtml')
        if key.startswith('proof-'):name=name.removeprefix('Mathlib.ModelTheory.')
        links.append('<li><a href="'+target+'">'+esc(name)+'</a></li>')
    return '<h2>Course</h2><ol start="0">'+''.join(links[:len(chap)])+'</ol><h2>Proof companion</h2><ul>'+''.join(links[len(chap):])+'</ul>'
items=pages()
toc='<nav epub:type="toc" id="contents"><h1>Contents</h1>'+navigation(items,False)+'</nav>'
title='<p class="meta">F8 · Foundations · Graduate series</p><h1>Model Theory</h1><p>Structures, formulas and elementary maps</p><p>An English course with a Lean 4 proof companion</p><p class="foot">Math Books · Study edition</p><p><a href="c0.xhtml">Start reading</a> · <a href="toc.xhtml">Contents</a></p>'
docs={'title':('Model Theory',title),'toc':('Contents',toc),**items}
def xml(s):return '<?xml version="1.0" encoding="utf-8"?>\n'+s
def xhtml(t,b):
    return xml('<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" lang="en" xml:lang="en"><head><title>'+esc(t)+'</title><link rel="stylesheet" href="book.css" type="text/css"/></head><body>'+b+'</body></html>')
manifest='<item id="css" href="book.css" media-type="text/css"/>'
spine=''
for i,k in enumerate(docs):
    prop=' properties="nav"' if k=='toc' else ''
    manifest+=f'<item id="d{i}" href="{k}.xhtml" media-type="application/xhtml+xml"{prop}/>'
    spine+=f'<itemref idref="d{i}"/>'
opf=xml('<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="uid"><metadata xmlns:dc="http://purl.org/dc/elements/1.1/"><dc:identifier id="uid">urn:uuid:83e1e71d-396c-4a49-82fa-7f6858a15366</dc:identifier><dc:title>Model Theory</dc:title><dc:creator>Math Books</dc:creator><dc:language>en</dc:language><dc:subject>Mathematical logic</dc:subject><meta property="dcterms:modified">2026-12-28T00:00:00Z</meta></metadata><manifest>'+manifest+'</manifest><spine>'+spine+'</spine></package>')
with zipfile.ZipFile('ModelTheory.epub','w') as z:
    def put(n,t):
        entry=zipfile.ZipInfo(n,(2026,12,28,0,0,0))
        z.writestr(entry,t,compress_type=zipfile.ZIP_STORED if n=='mimetype' else zipfile.ZIP_DEFLATED)
    put('mimetype','application/epub+zip')
    put('META-INF/container.xml',xml('<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles><rootfile full-path="EPUB/book.opf" media-type="application/oebps-package+xml"/></rootfiles></container>'))
    put('EPUB/book.opf',opf)
    put('EPUB/book.css',css)
    for k,(t,b) in docs.items():put('EPUB/'+k+'.xhtml',xhtml(t,b))
with zipfile.ZipFile('ModelTheory.epub') as z:
    assert not z.testzip()
    for fn in z.namelist():
        if not fn.endswith(('xhtml','xml','opf')):continue
        doc=etree.fromstring(z.read(fn))
        for u in doc.xpath('//@href'):assert 'EPUB/'+u in z.namelist(),(fn,u)
        if fn.startswith('EPUB/proof-'):
            assert doc.xpath('string(//*[local-name()="code"])')==proofs[fn[11:-6]]
print('EPUB documents',len(docs))
web=pages(True)
content=''.join('<article id="'+k+'" tabindex="-1">'+b+'</article>' for k,(t,b) in web.items())
template=Path('reader.tpl').read_text()
Path('index.html').write_text(template.replace('@@CSS@@',css).replace('@@NAV@@',navigation(web,True)).replace('@@BOOK@@',content))
