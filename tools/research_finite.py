"""Build research reading editions from their checked Verso modules.
Run from the root with Python 3.12 and the pinned Lake project.
Python dependencies: playwright, latex2mathml 3.78.1, reportlab, pymupdf.
A local Chromium installation and Unicode math fonts are required.
"""
import csv,hashlib,html,io,json,math,os,re,subprocess,sys,tempfile,zipfile
from pathlib import Path
from xml.etree import ElementTree as ET
from latex2mathml.converter import convert
from playwright.sync_api import sync_playwright
import pymupdf as fitz
from reportlab.pdfgen.canvas import Canvas

ROOT=Path(__file__).resolve().parents[1]
DIR=ROOT/'curriculum/06-research'
CAT={row['code']:row for row in csv.DictReader((DIR/'volumes.csv').open(encoding='utf8'))}
PALETTE={'N21':'006659','P16':'913943','P17':'694284','P18':'19538b','C30':'2d577d',
         'C27':'166459','C35':'66367b','N35':'8e4a20','C34':'974226'}
ESC=html.escape
DECL=re.compile(r"(?m)^(?:noncomputable )?(theorem|lemma|def|inductive|structure|abbrev) ([\w'.]+)")
CHAP=re.compile(r'^# (\d+)\. (.+)$')
def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def verify(file,source):
    ns=re.search(r'(?m)^namespace (\w+)',source)[1]
    names=[m[2] for m in DECL.finditer(source) if m[1] in ('theorem','lemma')]
    assert len(set(names))==len(names)>0
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b',re.sub(r'/-!.*?-/','',source,flags=re.S))
    check=source+'\n'+''.join(f'#print axioms {ns}.{name}\n' for name in names)
    cmd=['lake','env','lean','--stdin']
    proc=subprocess.run(cmd,input=check,cwd=ROOT,encoding='utf8',stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT)
    log=proc.stdout
    if proc.returncode or 'warning:' in log or 'error:' in log:
        raise RuntimeError(log[:5000])
    assert not re.search(r'sorryAx',log)
    matches=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert {s for s,_ in matches}=={ns+'.'+n for n in names},log[:1000]
    for name,ax in matches:
        assert set(re.findall(r'[\w.]+',ax)) <= {'propext','Classical.choice','Quot.sound'},(name,ax)
    (file.parent/'axioms.txt').write_bytes(
        (f'Lean 4.36.0 · Mathlib v4.36.0 · {file.name}\nSHA256: {digest(file)}\n'
         f'Checked declarations: {len(names)}\n\n'+log.strip()+'\n').encode())
    return len(names)

def art(code):
    a=[]
    def line(x,y,X,Y,c='#ecab69',w=2):
        a.append(f'<path d="M{x} {y}L{X} {Y}" fill="none" stroke="{c}" stroke-width="{w}"/>')
    def dot(x,y,r=5,c='#fff7e5'):
        a.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')
    def path(pts,c='#f3b677',w=2):
        pairs=' '.join(f'{x:.2f},{y:.2f}' for x,y in pts)
        a.append(f'<polyline points="{pairs}" fill="none" stroke="{c}" stroke-width="{w}"/>')
    cream='#fff7e5';blue='#8cdbdc';red='#f0a365'
    if code=='N21':
        for i,j,w in [(0,0,4),(0,1,2),(1,0,2),(1,2,10),(2,2,4),(2,3,8),(3,4,5),(3,5,9)]:
            line(78,24+50*i,402,12+35*j,blue if i%2 else red,w)
        for x,y,n,dy in [(78,24,4,50),(402,12,6,35)]:
            for i in range(n): dot(x,y+dy*i,8)
    elif code=='C30':
        for i,(l,r) in enumerate([(0,9),(1,7),(1,4),(2,3),(3,8),(4,6),(6,9),(6,7)]):
            y=20+23*i;line(30+l*45,y,30+r*45,y,red if i%2 else blue,4)
            dot(30+l*45,y,6);dot(30+r*45,y,5,cream);dot(30+r*45,y,3,'#132c40')
    elif code=='P16':
        for x,y,X,Y in [(65,120,397,120),(230,24,65,120),(230,24,397,120),(65,120,230,179),(230,179,397,120)]:
            line(x,y,X,Y,blue,3)
            b=math.atan2(Y-y,X-x)
            for d in [-.48,.48]:line(X-17*math.cos(b),Y-17*math.sin(b),X-17*math.cos(b)-17*math.cos(b+d),Y-17*math.sin(b)-17*math.sin(b+d),cream,3)
        for x,y in [(65,120),(397,120),(230,24),(230,179)]: dot(x,y,14,red)
    elif code=='P17':
        for x,y,n in [(88,68,6),(254,86,8),(379,38,3),(411,144,4),(86,167,2),(166,132,1)]:
            for j in range(n):
                dot(x+25*math.cos(j*6.283/n),y+25*math.sin(j*6.283/n),9,blue if j%2 else cream)
            dot(x,y,6,red)
    elif code=='P18':
        for i,n in enumerate([1,2,4,4,7,9,9,9,10,12,13,15,15,16,19]):
            x=20+i*31;line(x,185,x,185-8*n,blue if i<11 else red,3);dot(x,185-8*n)
        line(0,74,480,74,red,1)
    elif code=='C34':
        path([(15,174),(108,174),(108,139),(201,139),(201,76),(294,76),(294,46),(387,46),(387,18),(465,18)],blue,4)
        for i,j in enumerate([174,139,76,46,18]):dot(15+93*i,j,7,red)
        path([(15,190),(108,187),(201,170),(294,114),(387,71),(465,23)],cream,2)
    elif code=='N35':
        for i in range(23):
            path([(j*4,105+(i-11)*8*math.cos(0.031*j)+12*math.sin(j*.066+i*.12)) for j in range(121)],blue if i%3 else red,1.7)
    elif code=='C35':
        for i in range(4):
            path([(j*2,178-145/(1+j/(12+9*i))**(.65+.11*i)) for j in range(241)],blue if i%2 else red,2)
        path([(j*2,92+33*math.sin(.056*j)+23*math.cos(j*.12)+14*math.sin(j*.57)+9*math.cos(j*1.7)+5*math.sin(2.25*j)) for j in range(241)],cream,2)
    else:
        for i in range(-8,9):
            path([(j*4,105+21*math.sin(.06*j)+i*(2+.06*j)+7*math.sin(j*.11+i*.3)) for j in range(121)],blue if i else red,1.3 if i else 4)
    return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 480 210" role="img" aria-label="Geometric frontispiece for '+ESC(CAT[code]['title'])+'">'+''.join(a)+'</svg>'

def inline(s):
    def span(m):
        t=m[0]
        if t.startswith('$'):
            tex=t.split(chr(96))[1]
            mathml=convert(tex,display='block' if t.startswith('$$') else 'inline')
            ET.fromstring(mathml)
            return mathml
        if t.startswith('['):
            name,url=t[1:-1].split('](')
            return '<a href="'+ESC(url)+'">'+ESC(name)+'</a>'
        if t.startswith('**'):return '<strong>'+ESC(t[2:-2])+'</strong>'
        if t.startswith('*'):return '<em>'+ESC(t[1:-1])+'</em>'
        return '<code>'+ESC(t[1:-1])+'</code>'
    out='';i=0
    for m in re.finditer(r'\${1,2}\x60[^\x60]+\x60|\[[^\]]+\]\(https://[^\s)]+\)|\*\*.+?\*\*|\*[^*]+?\*|\x60[^\x60]+\x60',s):
        out+=ESC(s[i:m.start()])+span(m);i=m.end()
    return out+ESC(s[i:])

def chapterize(source):
    chapters=[('Opening problem',[])]
    table=[]
    for i,b in enumerate(re.split(r'/-!(.*?)-/',source,flags=re.S)):
        b=b.strip()
        if not b:continue
        if not i%2:
            if not i:
                b=re.sub(r'(?m)^(?:import |set_option |namespace |noncomputable section|open ).*$','',b).strip()
            b=re.sub(r'(?m)^end(?: .+)?$','',b).strip()
            if not b:continue
            for block in re.split(r'\n\n(?=(?:omit |noncomputable |theorem |lemma |def |structure |inductive |variable |abbrev ))',b):
                dec=DECL.search(block)
                attrs=''
                if dec:
                    label=dec[2]
                    attrs=f' id="d{len(table)}"'
                    table.append((len(chapters)-1,dec[1],label,source[:re.search(r'(?m)^'+re.escape(dec[0])+r'(?=\s|$)',source).start()].count('\n')+1))
                text=ESC(block.strip())
                text=re.sub(r'\b(def|theorem|lemma|inductive|fun|by|have|apply|exact|refine|obtain|constructor|calc|noncomputable|intro|variable|where|structure|abbrev)\b',r'<b>\1</b>',text)
                chapters[-1][1].append(f'<pre{attrs}><code>{text}</code></pre>')
        else:
            for s in re.split(r'\n\s*\n|(?=\$\$\x60)|(?<=\x60)\n(?=[A-Z])',b):
                s=s.strip()
                m=CHAP.fullmatch(s)
                if m:
                    assert int(m[1])==len(chapters)
                    chapters.append((m[2],[]))
                elif s.startswith('## '): chapters[-1][1].append('<h2>'+inline(s[3:])+'</h2>')
                elif s.startswith('# '):continue
                elif s:chapters[-1][1].append('<p'+(' class="eq"' if s.startswith('$$') else '')+'>'+inline(s)+'</p>')
    return chapters,table
STYLE="""
body {margin:0 auto;max-width:46em;color:#162c39;background:white;font:1.08em/1.58 Georgia,'Liberation Serif',serif;padding:1em}
h1,h2,.eyebrow,nav,.strap,.number {font-family:'Segoe UI',Arial,sans-serif}
h1 {font-size:2em;line-height:1.13;letter-spacing:-.025em;margin:.28em 0 .72em}
h2 {color:ACCENT;font-size:1.16em;line-height:1.22;margin:1.5em 0 .6em;break-after:avoid}
h1,h2,.eyebrow {break-inside:avoid;break-after:avoid}
p {margin:.56em 0;widows:3;orphans:3}
strong, a {color:ACCENT}
a {text-decoration:underline;text-underline-offset:.2em}
section,nav {margin:3em 0;break-before:page}
.eyebrow,.strap {font-size:.73em;font-weight:bold;letter-spacing:.16em;text-transform:uppercase;color:ACCENT}
.eyebrow {border-top:2px solid ACCENT;padding-top:.85em}
.cover {background:#132c40;color:white;margin:0;padding:2.3em;break-before:auto;break-after:page}
.cover .strap {color:#8cdbdc;letter-spacing:.18em}
.cover h1 {font-size:2.8em;color:#fff9e9;margin:1.4em 0 .5em;line-height:1.05}
.cover .sub {color:#f3b677;font-size:1.25em;line-height:1.38;max-width:20em}
.cover svg {display:block;width:100%;margin:2em auto}
.cover .note {color:#ecf2ef;font-size:.9em}
nav ol {padding:0;list-style:none}
nav li {margin:0;border-bottom:1px solid #adc0c7;padding:.45em 0;break-inside:avoid}
nav a {text-decoration:none;color:#1a3b47}
.number {display:inline-block;color:ACCENT;font-weight:bold;width:2.2em}
pre {border-left:2.5px solid ACCENT;background:#eff4f5;padding:.74em .85em;
white-space:pre-wrap;overflow-wrap:anywhere;word-wrap:break-word;line-height:1.39;margin:1.1em 0;
font-size:.83em;break-inside:avoid;box-decoration-break:clone;-webkit-box-decoration-break:clone;orphans:3;widows:3}
code,pre {font-family:Consolas,'DejaVu Sans Mono','Cambria Math',monospace}
code b {color:ACCENT}
math {font-family:'Cambria Math','STIX Two Math',math;font-size:1.02em}
.eq {text-align:center;margin:.9em 0;break-inside:avoid}
@media screen and (max-width:600px){body{font-size:1em;padding:.7em}.cover h1{font-size:2.1em}.cover{padding:1.35em}pre{font-size:.78em}.eq{overflow:auto}}
@media print {
 @page {size:165mm 236mm;margin:18mm 16mm 18mm 16mm}
 @page :first {margin:0}
 body {font-size:10.9pt;line-height:1.48;padding:0;max-width:none;-webkit-print-color-adjust:exact;print-color-adjust:exact}
 .cover {box-sizing:border-box;padding:19mm 16mm;height:235.95mm;position:relative;overflow:hidden}
 .cover h1 {font-size:31pt;margin-top:15mm}
 .cover .sub {font-size:14.3pt;margin-top:6mm}
 .cover svg {position:absolute;bottom:33mm;left:16mm;width:133mm}
 .cover .note {position:absolute;bottom:14mm;left:16mm;font-size:9pt}
 section,nav {margin:0}\n section:not(.cover) {break-before:auto;margin-top:2em}\n nav {break-after:page}\n section#ch0 {margin-top:0}
 pre {font-size:8.6pt;line-height:1.36}
 nav li {font-size:10.6pt;padding:.44em 0}
 .eq {break-before:avoid}
 a {text-decoration:none}
}
"""

def package(folder,code,chapters,sub,count):
    title=CAT[code]['title']
    style=STYLE.replace('ACCENT','#'+PALETTE[code])
    cover=f'<section class="cover" id="cover"><div class="strap">AItoBit  &#160; / &#160; Research mathematics &#160; / &#160; {code}</div><h1>{title}</h1><div class="sub">{ESC(sub)}</div>{art(code)}<div class="note">Working edition &#160; · &#160; Lean 4 and Mathlib &#160; · &#160; {count} checked results</div></section>'
    toc='<nav id="contents"><div class="eyebrow">'+code+' &#160; / &#160; Reading order</div><h1>Contents</h1><ol>'+''.join(f'<li><a href="#ch{i}"><span class="number">{i:02}</span> {ESC(t)}</a></li>' for i,(t,_) in enumerate(chapters))+'</ol></nav>'
    articles=[]
    for i,(t,blocks) in enumerate(chapters):
        label=f'Chapter {i:02}' if i else 'Introduction'
        articles.append(f'<section id="ch{i}"><div class="eyebrow">{code} &#160; / &#160; {label}</div><h1>{ESC(t)}</h1>'+''.join(blocks)+'</section>')
    full=cover+toc+''.join(articles)
    out=folder/(code+'.html')
    out.write_bytes((f'<!doctype html><html lang="en"><head><meta charset="utf-8"/><meta name="viewport" content="width=device-width,initial-scale=1"/><title>{title}</title><style>{style}</style></head><body>{full}</body></html>').encode())
    epub=folder/(code+'.epub')
    with zipfile.ZipFile(epub,'w',compression=zipfile.ZIP_DEFLATED) as z:
        z.writestr('mimetype','application/epub+zip',compress_type=zipfile.ZIP_STORED)
        z.writestr('META-INF/container.xml','<?xml version="1.0"?><container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles><rootfile full-path="book.opf" media-type="application/oebps-package+xml"/></rootfiles></container>')
        z.writestr('book.css',style.split('@media print')[0].replace('break-before:page','page-break-before:always'))
        manifest='<item id="css" href="book.css" media-type="text/css"/>'
        spine=''
        nav=re.sub(r'<div class="eyebrow">[^<]+</div>','',toc).replace('<nav ','<nav epub:type="toc" ').replace('href="#ch','href="ch')
        nav=re.sub(r'href="ch(\d+)"',r'href="ch\1.xhtml"',nav)
        for id_,label,content in [('cover',title,cover),('nav','Contents',nav)]+[(f'ch{i}',t,articles[i]) for i,(t,_) in enumerate(chapters)]:
            xhtml=f'<?xml version="1.0" encoding="UTF-8"?><html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" lang="en" xml:lang="en"><head><title>{ESC(label)}</title><link href="book.css" rel="stylesheet" type="text/css"/></head><body>{content}</body></html>'
            ET.fromstring(xhtml)
            z.writestr(id_+'.xhtml',xhtml)
            prop='nav' if id_=='nav' else 'svg' if id_=='cover' else 'mathml' if '<math ' in content else ''
            extra=' properties="'+prop+'"' if prop else ''
            manifest+=f'<item id="{id_}" href="{id_}.xhtml" media-type="application/xhtml+xml"{extra}/>'
            spine+=f'<itemref idref="{id_}"/>'
        z.writestr('book.opf',f'<?xml version="1.0" encoding="UTF-8"?><package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="uid"><metadata xmlns:dc="http://purl.org/dc/elements/1.1/"><dc:identifier id="uid">urn:aitobit:research:{code}:finite:1</dc:identifier><dc:title>{title}</dc:title><dc:language>en</dc:language><dc:creator>AItoBit Mathematics Series</dc:creator><meta property="dcterms:modified">2026-12-29T12:00:00Z</meta></metadata><manifest>{manifest}</manifest><spine>{spine}</spine></package>')
    return out
def printbook(browser,path,code,title):
    page=browser.new_page()
    page.goto(path.as_uri(),wait_until='load')
    page.emulate_media(media='print')
    page.evaluate('document.fonts.ready')
    probe=page.add_style_tag(content='@media print{body {width:133mm}.cover{width:165mm}}')
    page.evaluate("""() => {
      for(let n of document.querySelectorAll('math[display="block"]')){
        let w=n.getBoundingClientRect().width;
        let a=n.firstElementChild.getBoundingClientRect().width;
        if(a>w-5) n.style.fontSize=((w-6)/a*100)+'%';
      }
    }""")
    overflow=page.evaluate("""()=>Array.from(document.querySelectorAll('section:not(.cover) p, pre, .cover')).filter(n=>n.scrollWidth>n.clientWidth+3||(n.className=='cover'&&n.scrollHeight>n.clientHeight+3)).map(n=>n.innerText.slice(0,70))""")
    if overflow: print(code,'check overflow',overflow)
    probe.evaluate("n=>n.remove()")
    pdf=page.pdf(print_background=True,prefer_css_page_size=True,outline=True,tagged=True)
    page.close()
    doc=fitz.open(stream=pdf,filetype='pdf')
    pages=len(doc)
    headings={}
    for j,p in enumerate(doc):
        txt=p.get_text()
        if len(txt.strip())<12:raise ValueError(f'{code} empty page {j+1}')
        for h in re.finditer(r'/(?:CHAPTER(\d\d)|INTRODUCTION)',''.join(txt.upper().split())):
            headings[int(h[1] or 0)]=j+1
    buffer=io.BytesIO()
    w,h=doc[0].rect.width,doc[0].rect.height
    c=Canvas(buffer,pagesize=(w,h))
    for j in range(1,pages):
        c.setFillColorRGB(.22,.36,.4)
        c.setFont('Helvetica-Bold',8)
        c.drawString(45,h-31,code)
        c.setFont('Helvetica',8)
        c.drawRightString(w-45,h-31,title)
        c.setStrokeColorRGB(.72,.79,.8)
        c.line(45,35,w-45,35)
        c.drawString(45,22,'AItoBit    /    Research mathematics')
        c.setFont('Helvetica-Bold',9)
        c.drawRightString(w-45,21,str(j+1))
        c.showPage()
    c.save()
    overlay=fitz.open(stream=buffer.getvalue(),filetype='pdf')
    for j in range(1,pages):
        doc[j].show_pdf_page(doc[j].rect,overlay,j-1)
    bookmarks=doc.get_toc()
    for mark in bookmarks:
        nm=mark[1]
        if nm[:len(nm)//2]==nm[len(nm)//2:]: mark[1]=nm[:len(nm)//2]
    if bookmarks: doc.set_toc(bookmarks)
    doc.set_metadata({'title':title,'author':'AItoBit Mathematics Series','subject':'Research mathematics · '+code})
    doc.save(path.with_suffix('.pdf'),garbage=4,deflate=True)
    doc.close()
    return pages,headings
def write(path,s):path.write_bytes((s.rstrip()+'\n').encode('utf8'))

def declaration_pages(pdf,table):
    """Resolve declaration headers in the printed book, ignoring mentions in prose."""
    pages={}
    pattern=re.compile(r"(?m)^(?:noncomputable )?(theorem|lemma|def|inductive|structure|abbrev) ([\w'.]+)(?=\s|$)")
    with fitz.open(pdf) as doc:
        for n,page in enumerate(doc,1):
            for match in pattern.finditer(page.get_text()):
                key=match.groups()
                if key in pages:
                    raise ValueError(f"Ambiguous PDF declaration in {pdf.name}: {key}")
                pages[key]=n
    missing={(kind,name) for _,kind,name,_ in table}-pages.keys()
    if missing:
        raise ValueError(f"Missing PDF declarations in {pdf.name}: {sorted(missing)}")
    return pages

def publish(code,browser):
    folder=DIR/code
    file=folder/(code+'.lean')
    source=file.read_text(encoding='utf8')
    count=verify(file,source)
    row=CAT[code];title=row['title']
    sub=re.search(r'(?m)^\*\*(.+?)\*\*$',source)[1]
    chapters,table=chapterize(source)
    assert count==sum(d[1] in ('lemma','theorem') for d in table)
    out=package(folder,code,chapters,sub,count)
    pages,headings=printbook(browser,out,code,title)
    print(code,pages,'pages',count,'proofs',headings,flush=True)
    assert len(headings)==len(chapters),(code,headings)
    info=dict(code=code,title=title,subtitle=sub,status='draft',pdf_pages=pages,target_pdf_pages=int(row['pages']),
              chapters=len(chapters)-1,checked_declarations=count,prerequisites=row['prerequisites'].split(),
              sha256={f.name:digest(f) for f in [folder/(code+'.'+s) for s in ('html','lean','epub','pdf')]})
    write(folder/'edition.json',json.dumps(info,indent=2,ensure_ascii=False))
    locations=declaration_pages(folder/(code+'.pdf'),table)
    text=f'# {code} · Proof index\n\n{count} theorems and lemmas. Definitions and data types appear for context. Each declaration links to its Lean source line and the PDF page where it begins.\n\n| Chapter | Declaration | Kind | PDF |\n|---|---|---|---|\n'
    for i,kind,name,line in table:
        page=locations[kind,name]
        text+=f'| {i} | [{name}]({code}.lean#L{line}) | {kind} | [p. {page}]({code}.pdf#page={page}) |\n'
    write(folder/'proofs.md',text)
    text=f"""# {code} · {title}

**{sub}**

[PDF]({code}.pdf) · [EPUB]({code}.epub) · [Standalone HTML]({code}.html) · [Verso source]({code}.lean) · [Proof index](proofs.md) · [Axiom audit](axioms.txt) · [Checksums](edition.json)

English research draft with {len(chapters)-1} chapters, {pages} PDF pages against a target of {row['pages']}, and {count} checked theorems and lemmas. Prerequisites in the curriculum are {row['prerequisites'].replace(' ', ', ')}.

{source.split('**'+sub+'**')[1].strip().splitlines()[0]}

The Lean declarations specify the scope of verification. The surrounding interpretations and reading questions have no separate machine verification. The manuscript is shorter than the planned full course and awaits independent review.

## Contents

"""
    for i,(t,_) in enumerate(chapters):
        text+=f'- [{i:02} · {t}]({code}.pdf#page={headings[i]})\n'
    text+=f'\n## Verification\n\nRun '+chr(96)+f'lake env lean curriculum/06-research/{code}/{code}.lean'+chr(96)+' at the repository root. To render all formats and regenerate the dependency report, see the [build script](../../../tools/research_finite.py) and run '+chr(96)+f'python tools/research_finite.py {code}'+chr(96)+'.\n'
    write(folder/'README.md',text)
    index=DIR/'README.md';s=index.read_text(encoding='utf8')
    rowtxt=f'| {code} | [{title}]({code}/) | {row["pages"]} | {pages} | [PDF]({code}/{code}.pdf) | [EPUB]({code}/{code}.epub) | [Lean 4]({code}/{code}.lean) | [{count}]({code}/axioms.txt) |'
    s,n=re.subn(rf'(?m)^\| {code} \| .*$',lambda m:rowtxt,s)
    assert n==1
    total=len(re.findall(r'(?m)^\| [A-Z]\d+ \| .+? \| \d+ \| \d+ \| ',s))
    s=re.sub(r'\d+ have English working copies',f'{total} have English working copies',s)
    write(index,s)

if __name__=='__main__':
    with sync_playwright() as play:
        chrome=os.environ.get('CHROME')
        browser=play.chromium.launch(executable_path=chrome,headless=True)
        for code in sys.argv[1:]:publish(code,browser)
        browser.close()
