"""Rebuild F21 from the checked module. Python 3.11+, XeLaTeX, PyMuPDF, matplotlib."""
from pathlib import Path
from html import escape
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED, ZIP_STORED
import sys, os, subprocess, json, hashlib, re, shutil, tempfile
from xml.etree import ElementTree as ET
import fitz
import textwrap
import figures
D=Path(__file__).resolve().parent
ROOT=D.parents[2]
sys.path.insert(0,str(ROOT/'tools'))
from research_proofs import proof_index, declarations, compact
name="Algorithmic Randomness"
src=(D/'F21.lean').read_text()
decls=list(declarations(src))
parts=[('Opening question',[])]
for j,block in enumerate(re.split(r'/-!(.*?)-/',src,flags=re.S)):
    if not j%2:
        for b in re.split(r'\n\n+|\n(?=(?:abbrev|def|theorem|lemma|inductive) )',block.strip('\n')):
            if b.strip(): parts[-1][1].append(('code',b))
        continue
    for para in re.split(r'\n\s*\n',block.strip()):
        t=" ".join(para.split())
        if not t or t=='# '+name: continue
        if re.match(r'^## \d+\. ',t):
            assert int(t[3:].split('.')[0])==len(parts)
            parts.append((t.split('. ',1)[1],[]))
        elif t.startswith('#'):parts[-1][1].append(('heading',t.lstrip('# ')))
        else:parts[-1][1].append(('p',t))
assert len(parts)==27
fig_after=figures.captions
for i,(cap,desc) in fig_after.items():
    blocks=parts[i][1]
    pos=next(k for k,(kind,t) in enumerate(blocks) if kind=="p" and figures.anchor[i] in t)
    blocks.insert(pos+1,("figure",f"Figure {i}.1. {cap}. {desc}"))
studies={i:t.split(" / ",1)[1] for i,(_,blocks) in enumerate(parts)
         for key,t in blocks if key=="heading" and t.startswith("Case study / ")}
assert sorted(studies)==list(range(1,27))
assert sum(t.startswith("Reading the proof / ") for _,bs in parts for k,t in bs if k=="heading")==26
def esc(t):
    return ''.join({'_':r'\_', '#':r'\#','%':r'\%', '&':r'\&','{':r'\{','}':r'\}',
                    '$':r'\$', '^':r'\char94{}','⦃':r'{\sffamily ⦃}','⦄':r'{\sffamily ⦄}'}.get(c,c) for c in t)
def line(t):
    return esc(t).replace(' ',r'\ ')
def rich(t):
    out=esc(t)
    out=re.sub(r'^(Hint|Solution|Proof|Level [1-6])\. ',r'\\textbf{\\textcolor{jade}{\1.}} ',out)
    return out
eqs={
'E(S^4)':r'\mathrm{E}(S^4)\leq n+3n(n-1)\leq 3n^2.',
'K(A restricted':r'K(A{\vert}n)\leq K(n)+b.',
}
glossary=[s.split('\t') for s in (D/'glossary.tsv').read_text().strip().splitlines()]
exlist=re.findall(r'^### (?:Exercise|Workshop) (\d+\.\d+)\. (.+)$',src,re.M)
outline=dict(re.findall(r'^### ((?:Definition|Lemma|Theorem|Proposition|Corollary|Example|Application) (\d+\.\d+)\. .*)$',src,re.M))
outline={n:t for t,n in outline.items()}
guide={}
for row in (D/'guide.tsv').read_text().splitlines():
    n,method,proofs,note=row.split('|')
    assert n in outline and n not in guide
    related=proofs.split() if proofs!='-' else []
    assert all(re.search(r'^(?:theorem|lemma|def|inductive|abbrev) '+nm+r'\b',src,re.M) for nm in related)
    guide[n]=dict(method=method,related=related,scope=note)
assert list(outline)==list(guide)
introguide='Choose a title to return to a statement. Follow a code name to see the precise hypotheses and conclusion checked by Lean. A calculation can be one step of a longer argument. The notes below distinguish the steps and identify those that rely on measure theory or computability.'
seminar=(D/'seminar.md').read_text().strip().split('\n\n')
def typeset(out):
    lines=[]
    put=lines.append
    put(r'\pdfbookmark[1]{Contents}{contents}\markboth{Contents}{}\kicker{READING ORDER}\bighead{Contents}')
    put(r'{\fontsize{10.2}{13.6}\selectfont\setlength{\parskip}{3.1pt}')
    for i,(title,_) in enumerate(parts):
        put(r'\rowref{\textbf{%02d}\quad %s}{c%d}'%(i,esc(title),i))
    put(r'\rowref{A seminar in eight meetings}{seminar}\rowref{Case studies and illustrations}{map}\rowref{Results and proof methods}{methods}\rowref{Glossary and subject index}{glossary}\rowref{Exercises and solutions}{activities}')
    put(r'\rowref{Lean declaration index}{proofindex}}')
    for i,(title,bs) in enumerate(parts):
        start = r'\clearpage'
        put(start+r'\phantomsection\label{c%d}\pdfbookmark[1]{%s}{chap%d}'%(i,esc(title),i))
        group=next(t for start,t in [(24,'Information and laws'),(20,'Oracles and maps'),(17,'Halting and approximation'),(13,'Description length'),(10,'Statistical laws'),(5,'Effective tests'),(1,'Finite games'),(0,'Orientation')] if i>=start)
        put(r'\markboth{%s}{}'%(esc(group)))
        put(r'\kicker{%s}\bighead{%s}'%('CHAPTER  %02d'%i if i else 'ORIENTATION',esc(title)))
        exercise=None
        for j,(k,t) in enumerate(bs):
            match=re.match(r'(?:Exercise|Workshop) (\d+\.\d+)',t)
            if k=='heading' and match:
                exercise=match[1]
                put(r'\Needspace{120pt}\phantomsection\label{q'+exercise+'}')
            if exercise and (t.startswith('Solution ') or t.startswith('Solution.')):
                put(r'\Needspace{90pt}\phantomsection\label{a'+exercise+'}')
                put(r'\kicker{\hyperref[q'+exercise+']{PROBLEM '+exercise+'}}')
                exercise=None
            if k=='heading':
                if t.startswith('Case study / '):
                    put(r'\par\Needspace{156pt}\phantomsection\label{case'+str(i)+r'}\pdfbookmark[2]{'+esc(studies[i])+r'}{casestudy'+str(i)+r'}\medskip\kicker{CASE STUDY}\nobreak{\bfseries\fontsize{15}{18}\selectfont\color{ink}\raggedright '+esc(t.split(' / ')[-1])+r'\par}\nobreak')
                elif t.startswith('Reading the proof'):
                    put(r'\par\Needspace{128pt}\medskip\kicker{READING THE PROOF}\nobreak{\sffamily\bfseries\fontsize{12}{15.5}\selectfont\color{ink}\raggedright '+esc(t.split(' / ')[-1])+r'\par}\nobreak')
                else:
                    if t in ('Testing the accounting identity','Predetermined reading can expose the pattern'):
                        put(r'\Needspace{357pt}')
                    tt=esc(t)
                    mref=re.match(r'(?:Definition|Lemma|Theorem|Proposition|Corollary|Example|Application) (\d+\.\d+)\.',t)
                    if mref:put(r'\Needspace{90pt}\phantomsection\label{result'+mref[1]+'}')
                    if exercise and match: tt+=(r' {\scriptsize\hyperref[a'+exercise+']{[solution]}}')
                    put(r'\topic{%s}'%tt)
            elif k=='p':
                # Keep the concluding comparison together at these case endings.
                if i==19 and j==len(bs)-1:put(r'\Needspace{153pt}')
                eq=next((v for a,v in eqs.items() if t.startswith(a) and len(t)<125),None)
                put((r'\[%s\]'%eq if eq else rich(t))+r'\par')
            elif k=='figure':
                put(r'\par\medskip\noindent\begin{minipage}{\linewidth}\phantomsection\label{figure'+str(i)+r'}\centering')
                put(r'\includegraphics[width=.99\linewidth]{fig%d.pdf}\par\smallskip'%i)
                put(r'{\raggedright\sffamily\fontsize{9.2}{12}\selectfont\color{ink} %s\par}\end{minipage}\par\medskip'%esc(t))
            else:
                code=[v for l in t.splitlines() for v in (textwrap.wrap(l,width=50,subsequent_indent='    ',break_long_words=False,break_on_hyphens=False) or [''])]
                put(r'\par\Needspace{%dpt}\smallskip\begingroup\setlength{\parskip}{0pt}\ttfamily\fontsize{8.9}{12.05}\selectfont'%min(184,12.05*len(code)+6))
                for l in code:
                    m=re.match(r'^(theorem|lemma|def|inductive|abbrev) (\w+)',l)
                    if m: put(r'\phantomsection\label{lean:%s}'%m[2])
                    color='jade' if re.match(r'^(theorem|def|inductive|abbrev|lemma)\b',l) else 'ink'
                    put(r'\noindent\hbox{\color{%s}%s}\par'%(color,line(l)))
                put(r'\endgroup\smallskip')
    put(r'\clearpage\phantomsection\label{seminar}\pdfbookmark[1]{A seminar in eight meetings}{meetings}\markboth{Seminar}{}')
    put(r'\kicker{STUDY GUIDE}\bighead{A seminar in eight meetings}')
    for t in seminar[1:]:
        if t.startswith('End by changing'):put(r'\Needspace{144pt}')
        put((r'\topic{%s}' % esc(t[4:])) if t.startswith('### ') else rich(t)+r'\par')
    put(r'\clearpage\phantomsection\label{map}\pdfbookmark[1]{Case studies and illustrations}{caseindex}\markboth{Case studies and illustrations}{}')
    put(r'\kicker{REFERENCE}\bighead{Case studies and illustrations}')
    put(r'{\fontsize{9.4}{11.35}\selectfont\setlength{\parskip}{1.4pt}')
    put(r'\textbf{Studies in proof and computation}\par')
    for i,t in studies.items():
        put(r'\rowref{\textbf{%02d}\quad %s}{case%d}'%(i,esc(t),i))
    put(r'\medskip\textbf{Illustrations}\par')
    for i,(t,desc) in sorted(figures.captions.items()):
        put(r'\rowref{\textbf{%02d}\quad %s}{figure%d}'%(i,esc(t),i))
    put('}')
    put(r'\clearpage\phantomsection\label{methods}\pdfbookmark[1]{Results and proof methods}{results}\markboth{Results and proof methods}{}')
    put(r'\kicker{REFERENCE}\bighead{Results and proof methods}')
    put(esc(introguide)+r'\par')
    for n,t in outline.items():
        row=guide[n]
        put(r'\par\Needspace{112pt}\medskip{\sffamily\bfseries\raggedright\hyperref[result'+n+']{'+esc(t)+r'}\quad\textcolor{clay}{\small p. \pageref*{result'+n+r'}}\par}\nobreak')
        put(r'\textit{'+esc(row['method'])+r'}. '+esc(row['scope'])+r'\par\nobreak')
        if row['related']:
            names=[r'\hyperref[lean:'+nm+']{'+esc(nm)+'}' for nm in row['related']]
            put(r'{\ttfamily\fontsize{9}{12}\selectfont\raggedright '+r' \quad '.join(names)+r'\par}')
    put(r'\clearpage\phantomsection\label{glossary}\pdfbookmark[1]{Glossary and subject index}{terms}\markboth{Glossary and subject index}{}')
    put(r'\kicker{REFERENCE}\bighead{Glossary and subject index}')
    for term,number,definition in glossary:
        put(r'\par\Needspace{55pt}\textbf{\hyperref[c'+number+']{'+esc(term)+r'}} \quad {\sffamily\small\color{clay}Ch. '+number+r'}\quad '+esc(definition)+r'\par')
    put(r'\clearpage\phantomsection\label{activities}\pdfbookmark[1]{Exercises and solutions}{activitieslist}\markboth{Exercises and solutions}{}')
    put(r'\kicker{REFERENCE}\bighead{Exercises and solutions}')
    put(r'Choose a title to open the question. The two columns on the right lead to the problem and its worked solution.\par')
    put(r'{\fontsize{8.8}{11.8}\selectfont\setlength{\parskip}{3.75pt}\textbf{Number and topic}\hfill\textbf{Task\qquad Answer}\par')
    for ex,title in exlist:
        put(r'\noindent\parbox[t]{.755\linewidth}{\raggedright\hyperref[q'+ex+']{'+ex+r'\enspace '+esc(title)+r'}}\hfill\makebox[.08\linewidth][r]{\pageref{q'+ex+r'}}\hfill\makebox[.11\linewidth][r]{\pageref{a'+ex+r'}}\par')
    put('}')
    put(r'\clearpage\phantomsection\label{proofindex}\pdfbookmark[1]{Lean declaration index}{decls}\markboth{Lean declaration index}{}')
    put(r'\kicker{REFERENCE}\bighead{Lean declaration index}')
    put('The names below belong to namespace F21. Each link leads to the first line of the declaration in this edition. The accompanying axiom report records its foundational dependencies.\\par')
    put(r'{\fontsize{9.3}{12.1}\selectfont\setlength{\parskip}{1.6pt}')
    for nm,ln,_ in sorted(decls):
        stem=nm.split('.')[-1]
        put(r'\rowref{\texttt{%s}}{lean:%s}'%(esc(stem),stem))
    put('}')
    (out/'body.tex').write_text('\n'.join(lines)+'\n')
    if out != D: shutil.copyfile(D/'layout.tex',out/'layout.tex')
    for k in range(2):
        run=subprocess.run(['xelatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode','layout.tex'],
                           cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                           env={**os.environ,'SOURCE_DATE_EPOCH':'1798416000','TZ':'UTC'})
        if run.returncode: raise RuntimeError(run.stdout.decode(errors='replace')[-2400:])
    log=(out/'layout.log').read_text(errors='replace')
    faults=[x for x in log.splitlines() if re.search("Overfull|Missing character|undefined reference|There were undefined",x)]
    if faults: raise ValueError(faults[:20])
    shutil.copyfile(out/'layout.pdf',D/'F21.pdf')
    with fitz.open(D/'F21.pdf') as doc:print('PDF pages',len(doc))

CSS="""body{font:1.08rem/1.62 Georgia,serif;color:#172948;background:#fffdf9;margin:5% auto;padding:0 5%;max-width:45rem}
h1,h2,nav,.label,figcaption,summary,label,input,button{font-family:system-ui,sans-serif}
h1{font-size:1.82em;line-height:1.19;letter-spacing:-.025em}h2{font-size:1.19em;margin-top:1.8em;line-height:1.32}
h1,h2{break-after:avoid}a,h2,.label{color:#125d82}nav{font-size:.94em}li{margin:.55em 0}
pre{white-space:pre-wrap;overflow-wrap:anywhere;border-left:3px solid #3469a0;font: .82em/1.48 monospace;
padding:.65em .85em;background:#eaf1f8;color:#132b3a;tab-size:2}
.label,figcaption{font-size:.84em}img{max-width:100%;height:auto}figure{margin:1.5em auto;break-inside:avoid}
figcaption{margin-top:.4em}.cover{display:block;width:100%;max-height:94vh;object-fit:contain}
summary{cursor:pointer}button,input{font-size:.97em;padding:.4em .65em}button{cursor:pointer}
@media(prefers-color-scheme:dark){body{color:#eee;background:#14232c}a,h2,.label{color:#91dccc}pre{color:#edf2f2;background:#233946}}
"""
def digital(out):
    from base64 import b64encode
    entries={}
    def page(id,title,body):
        entries[id]=f'''<?xml version="1.0" encoding="UTF-8"?>
<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" xml:lang="en" lang="en"><head>
<title>{escape(title)}</title><link rel="stylesheet" href="book.css" type="text/css"/></head><body>{body}</body></html>'''
    with fitz.open(D/'F21.pdf') as doc:
        cover=doc[0].get_pixmap(matrix=fitz.Matrix(1.8,1.8)).tobytes('png')
        cover_blurb=''
        for line0 in (D/'layout.tex').read_text().split('How much evidence?}')[1].split(r'\clearpage')[0].splitlines():
            if line0.startswith(r'\topic'):cover_blurb+='<h2>'+escape(line0[7:-1])+'</h2>'
            elif line0.startswith('{'):cover_blurb+='<p>AItoBit Mathematics Series. '+escape(line0.split('} ',1)[1].rstrip('}'))+'</p>'
            elif line0.strip():cover_blurb+='<p>'+escape(line0)+'</p>'
    imgs={'cover.png':cover,**{f'fig{i}.png':(out/f'fig{i}.png').read_bytes() for i in fig_after}}
    page('front',name,f'<img class="cover" src="cover.png" alt="{name}"/>')
    def chapter(i):return f'{i}. '+parts[i][0] if i else parts[i][0]
    links=''.join(f'<li><a href="r{i}.xhtml">{escape(chapter(i))}</a></li>' for i in range(len(parts)))
    page('toc','Contents',f'<h1>{name}</h1><p class="label">F21 · Research mathematics · Working draft</p>'+
         f'<nav epub:type="toc"><h2>Contents</h2><ol>{links}<li><a href="seminar.xhtml">A seminar in eight meetings</a></li><li><a href="map.xhtml">Case studies and illustrations</a></li><li><a href="methods.xhtml">Results and proof methods</a></li><li><a href="terms.xhtml">Glossary and subject index</a></li><li><a href="tasks.xhtml">Exercises and solutions</a></li><li><a href="index.xhtml">Lean declaration index</a></li></ol></nav>'+cover_blurb)
    index={}
    coded={}
    for i,(title,blocks) in enumerate(parts):
        article=f'<p class="label">F21 · {i:02} / 26</p><h1>{escape(chapter(i))}</h1>'
        exercise=None
        for j,(k,t) in enumerate(blocks):
            ids=f'id="s{i}-{j}"'
            if k=='code':
                m=re.match(r'(?:theorem|lemma|def|inductive|abbrev) (\w+)',t)
                if m:
                    coded[m[1]]=i
                    ids=f'id="lean-{m[1]}"'
                m=re.match(r'(?:theorem|lemma) (\w+)',t)
                if m:
                    ids=f'id="lean-{m[1]}"'
                    index[m[1]]=i
                article+=f'<pre {ids}><code>{escape(t)}</code></pre>'
            elif k=='figure':
                article+=f'<figure id="figure-{i}"><img src="fig{i}.png" alt="{escape(figures.captions[i][1])}"/><figcaption>{escape(t)}</figcaption></figure>'
            elif k=='heading':
                mref=re.match(r'(?:Definition|Lemma|Theorem|Proposition|Corollary|Example|Application) (\d+\.\d+)\.',t)
                if mref:ids=f'id="result-{mref[1]}"'
                if t.startswith('Case study / '):ids=f'id="case-{i}"'
                m=re.match(r'(Exercise|Workshop) (\d+\.\d+)',t)
                if m:
                    exercise=m[2]
                    ids=f'id="task-{exercise}"'
                if t.startswith('Solution ') and exercise:ids=f'id="answer-{exercise}"'
                article+=f'<h2 {ids}>{escape(t)}</h2>'
                if m:article+=f'<a class="label" href="#answer-{exercise}">Go to solution</a>'
                if t.startswith('Solution ') and exercise:
                    article+=f'<a class="label" href="#task-{exercise}">Return to exercise</a>'
                    exercise=None
            else:
                back=''
                if exercise and t.startswith('Solution.'):
                    ids=f'id="answer-{exercise}"'
                    back=f'<a class="label" href="#task-{exercise}">Return to exercise</a>'
                    exercise=None
                prose=re.sub(r'^(Hint|Solution|Level [1-6]|Proof)\. ',r'<strong>\1.</strong> ',escape(t))
                article+=f'<p {ids}>{prose}</p>'+back
        assert exercise is None,(i,exercise)
        nav=['<a href="toc.xhtml">Contents</a>']
        if i>0:nav.append(f'<a href="r{i-1}.xhtml">Previous</a>')
        if i+1<len(parts):nav.append(f'<a href="r{i+1}.xhtml">Next</a>')
        groups=re.findall(r'<h2 id="([^"]+)">(.*?)</h2>',article)
        if groups:
            toc='<nav aria-label="Chapter sections"><ul>'+''.join(f'<li><a href="#{target}">{title}</a></li>' for target,title in groups)+'</ul></nav>'
            article=article.replace('</h1>', '</h1>'+toc,1)
        page('r'+str(i),chapter(i),article+'<nav>'+' · '.join(nav)+'</nav>')
    page('seminar','A seminar in eight meetings','<h1>A seminar in eight meetings</h1>'+
         ''.join('<h2>'+escape(t[4:])+'</h2>' if t.startswith('### ') else '<p>'+escape(t)+'</p>' for t in seminar[1:])+
         '<p><a href="toc.xhtml">Contents</a></p>')
    page('map','Case studies and illustrations','<h1>Case studies and illustrations</h1><h2>Studies in proof and computation</h2><ul>'+
         ''.join(f'<li><a href="r{i}.xhtml#case-{i}">{i}. {escape(t)}</a></li>' for i,t in studies.items())+
         '</ul><h2>Illustrations</h2><ul>'+''.join(f'<li><a href="r{i}.xhtml#figure-{i}">{i}. {escape(t)}</a></li>' for i,(t,d) in sorted(figures.captions.items()))+
         '</ul><p><a href="toc.xhtml">Contents</a></p>')
    results='<h1>Results and proof methods</h1><p>'+escape(introguide)+'</p>'
    for n,t in outline.items():
        row=guide[n]
        results+=f'<h2><a href="r{n.split(".")[0]}.xhtml#result-{n}">{escape(t)}</a></h2>'
        results+='<p><em>'+escape(row['method'])+'.</em> '+escape(row['scope'])+'</p>'
        if row['related']:
            results+='<p>'+' · '.join(f'<a href="r{coded[nm]}.xhtml#lean-{nm}"><code>{nm}</code></a>' for nm in row['related'])+'</p>'
    page('methods','Results and proof methods',results+'<p><a href="toc.xhtml">Contents</a></p>')
    page('terms','Glossary and subject index','<h1>Glossary and subject index</h1><dl>'+
        ''.join(f'<dt><a href="r{i}.xhtml">{escape(term)} · Chapter {i}</a></dt><dd>{escape(desc)}</dd>' for term,i,desc in glossary)+
        '</dl><p><a href="toc.xhtml">Contents</a></p>')
    page('tasks','Exercises and solutions','<h1>Exercises and solutions</h1><ul>'+
        ''.join(f'<li><a href="r{n.split(".")[0]}.xhtml#task-{n}">{n}. {escape(t)}</a> · <a href="r{n.split(".")[0]}.xhtml#answer-{n}">Solution</a></li>' for n,t in exlist)+
        '</ul><p><a href="toc.xhtml">Contents</a></p>')
    assert len(index)==len(decls)
    page('index','Lean declaration index','<h1>Lean declaration index</h1><p>Namespace F21</p><ul>'+
         ''.join(f'<li><a href="r{index[n]}.xhtml#lean-{n}">{n}</a></li>' for n in sorted(index))+
         '</ul><p><a href="toc.xhtml">Contents</a></p>')
    manifest=''.join(f'<item id="{k}" href="{k}.xhtml" media-type="application/xhtml+xml"'+
                     (' properties="nav"' if k=='toc' else '')+'/>' for k in entries)
    manifest+=''.join(f'<item id="art{i}" href="{k}" media-type="image/png"'+
                      (' properties="cover-image"' if k=='cover.png' else '')+'/>' for i,k in enumerate(imgs))
    navmap=''
    for k,(fid,xhtml) in enumerate(list(entries.items())[1:],1):
        title=ET.fromstring(xhtml).find('.//{*}title').text
        navmap+=f'<navPoint id="pt{k}" playOrder="{k}"><navLabel><text>{escape(title)}</text></navLabel><content src="{fid}.xhtml"/></navPoint>'
    ncx=f'''<?xml version="1.0" encoding="UTF-8"?>
<ncx xmlns="http://www.daisy.org/z3986/2005/ncx/" version="2005-1">
<head><meta name="dtb:uid" content="urn:aitobit:math-books:F21:draft"/><meta name="dtb:depth" content="1"/>
<meta name="dtb:totalPageCount" content="0"/><meta name="dtb:maxPageNumber" content="0"/></head>
<docTitle><text>{name}</text></docTitle><navMap>{navmap}</navMap></ncx>'''
    manifest+='<item href="toc.ncx" id="ncx" media-type="application/x-dtbncx+xml"/>'
    spine=''.join(f'<itemref idref="{k}"/>' for k in entries)
    opf=f'''<?xml version="1.0" encoding="UTF-8"?>
<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="uid">
<metadata xmlns:dc="http://purl.org/dc/elements/1.1/"><dc:identifier id="uid">urn:aitobit:math-books:F21:draft</dc:identifier>
<dc:language>en</dc:language><dc:title>{name}</dc:title><dc:creator>AItoBit</dc:creator>
<meta property="dcterms:modified">2026-12-28T00:00:00Z</meta></metadata>
<manifest>{manifest}<item id="css" href="book.css" media-type="text/css"/></manifest><spine toc="ncx">{spine}</spine></package>'''
    container='''<?xml version="1.0" encoding="UTF-8"?>
<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles>
<rootfile full-path="EPUB/content.opf" media-type="application/oebps-package+xml"/></rootfiles></container>'''
    with ZipFile(D/'F21.epub','w') as z:
        def put(path,s):
            info=ZipInfo(path,(2026,12,28,0,0,0))
            info.compress_type=ZIP_STORED if path=='mimetype' else ZIP_DEFLATED
            z.writestr(info,s)
        put('mimetype','application/epub+zip')
        put('META-INF/container.xml',container)
        put('EPUB/content.opf',opf)
        put('EPUB/book.css',CSS)
        put('EPUB/toc.ncx',ncx)
        for k,s in entries.items():put('EPUB/'+k+'.xhtml',s)
        for k,b in imgs.items():put('EPUB/'+k,b)
    html=f'''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{name}</title><style>{CSS}section{{border-top:1px solid #7da6a2;margin-top:3em;padding-top:1em}}
form{{position:sticky;top:0;background:inherit;padding:.5em 0;border-bottom:1px solid #7da6a2;z-index:1}}
input{{max-width:47%}}button{{border:1px solid #54827b;border-radius:4px}}
:target{{scroll-margin-top:5em}}mark{{background:#ffde8e;color:#162c3d}}#count{{font: .85em system-ui}}</style></head><body>
<form><label for="query">Find </label><input id="query" type="search" placeholder="Topic or Lean name"/> <button>Next</button> <span id="count" aria-live="polite"></span></form>'''
    for k,s in list(entries.items())[1:]:
        b=s.split('<body>')[1].split('</body>')[0].replace(' epub:type="toc"','')
        b=re.sub(r'href="(\w+)\.xhtml(?:#([^"]+))?"',lambda m:'href="#'+(m[2] or m[1])+'"',b)
        for f in re.findall(r'src="(fig\d+.png)"',b):b=b.replace('src="'+f+'"','src="data:image/png;base64,'+b64encode(imgs[f]).decode()+'"')
        html+=f'<section id="{k}">{b}</section>'
    html+='''<script>
let q=document.querySelector('#query'),hits=[],i=0;
q.oninput=()=>{i=0;hits=[...document.querySelectorAll('section h1,section h2,section p,pre')].filter(e=>q.value&&e.textContent.toLowerCase().includes(q.value.toLowerCase()));document.querySelector('#count').textContent=hits.length+' matches'};
document.querySelector('form').onsubmit=e=>{e.preventDefault();if(!hits.length)return;let a=hits[i++%hits.length];a.scrollIntoView({block:'center'});let s=window.getSelection();s.removeAllRanges();let r=document.createRange();r.selectNodeContents(a);s.addRange(r)};
for(let el of document.querySelectorAll('pre')){let b=document.createElement('button');b.textContent='Copy Lean';b.onclick=async()=>{try{await navigator.clipboard.writeText(el.innerText);b.textContent='Copied'}catch{let r=document.createRange();r.selectNodeContents(el);let s=window.getSelection();s.removeAllRanges();s.addRange(r);b.textContent='Selected'}};el.before(b)}
</script></body></html>'''
    (D/'F21.html').write_text(html)

def check_readers():
    from html.parser import HTMLParser
    class Inspector(HTMLParser):
        def __init__(self):
            super().__init__()
            self.ids=set()
            self.links=[]
            self.inside=False
            self.listings=[]
        def handle_starttag(self,tag,attrs):
            a=dict(attrs)
            if 'id' in a:
                assert a['id'] not in self.ids
                self.ids.add(a['id'])
            if 'href' in a:self.links.append(a['href'])
            if tag=='pre':self.inside=True
        def handle_data(self,data):
            if self.inside:self.listings.append(data)
        def handle_endtag(self,tag):
            if tag=='pre':self.inside=False
    view=Inspector()
    view.feed((D/'F21.html').read_text())
    assert all(ref.startswith('#') and ref[1:] in view.ids for ref in view.links)
    expected=[v for _,blocks in parts for k,v in blocks if k=='code']
    assert expected==view.listings
    with ZipFile(D/'F21.epub') as z:
        assert z.testzip() is None
        assert z.namelist()[0]=='mimetype' and z.getinfo('mimetype').compress_type==ZIP_STORED
        assert z.read('mimetype')==b'application/epub+zip'
        trees={k:ET.fromstring(z.read(k)) for k in z.namelist() if k.endswith(('.xhtml','.xml','.opf','.ncx'))}
        assert len(trees["EPUB/toc.ncx"].findall(".//{*}navPoint"))==34
        for k,root in trees.items():
            ids=[e.get('id') for e in root.iter() if 'id' in e.attrib]
            assert len(ids)==len(set(ids))
            for e in root.iter():
                ref=e.get('href') or e.get('src')
                if ref:
                    path,_,anchor=ref.partition('#')
                    target='EPUB/'+path if path else k
                    assert target in z.namelist(),(k,ref)
                    if anchor: assert anchor in {v.get('id') for v in trees[target].iter()},(k,ref)
        code=[c.text for i in range(len(parts)) for c in trees[f'EPUB/r{i}.xhtml'].findall('.//{*}code')]
        assert code==expected
        for i,(title,bs) in enumerate(parts):
            root=trees[f'EPUB/r{i}.xhtml']
            text=''.join(root.itertext())
            assert all(t in text for k,t in bs if k in ('p','heading','figure'))
    with fitz.open(D/'F21.pdf') as pdf:
        contents=[]
        count_links=0
        for i,p in enumerate(pdf):
            core=p.get_text(clip=fitz.Rect(0,45,p.rect.width,p.rect.height-44))
            assert core.strip() and '\ufffd' not in core
            contents.append(compact(core))
            for link in p.get_links():
                assert 0<=link.get('page',-1)<len(pdf),(i,link)
                count_links+=1
            for x0,y0,x1,y1,*_ in p.get_text('words'):
                assert 15<x0<x1<p.rect.width-15 and 12<y0<y1<p.rect.height-12,(i,x0,y0,x1,y1)
            assert p.get_pixmap(matrix=fitz.Matrix(.65,.65)).width>215
        assert len(set(contents))==len(pdf)
        assert count_links>=len(parts)+1+len(decls)+2*len(exlist)+len(studies)+len(guide)
        whole=''.join(contents)
        cursor=0
        for block in expected:
            what=compact(block)
            pos=whole.find(what,cursor)
            if pos<0:raise ValueError(('missing code',block[:90]))
            cursor=pos+len(what)
        print('Rendered',len(pdf),'pages and inspected',count_links,'PDF links')
        print('Checked',len(view.links),'HTML links and all EPUB targets')
        return len(pdf)

def record():
    import bisect
    report=(D/'axioms.txt').read_text()
    assert hashlib.sha256(src.encode()).hexdigest() in report
    assert src==(ROOT/'MathBooks/Research/F21.lean').read_text()
    assert len({t for _,bs in parts for k,t in bs if k=='p' and len(t)>32})==sum(k=='p' and len(t)>32 for _,bs in parts for k,t in bs)
    assert sorted(studies)==list(range(1,len(parts)))
    assert sorted(figures.captions)==sorted(fig_after)
    assert proof_index(D,write=True)==len(decls)
    pages=check_readers()
    if pages != 350: raise ValueError(f'Check print layout against the curriculum target. Found {pages} pages.')
    proof_pages=dict(re.findall(r'\| \[(F21\.\w+)\].*?\| \[(\d+)\]',(D/'proofs.md').read_text()))
    chapter_starts=[src.count('\n',0,m.start())+1 for m in re.finditer(r'^## \d+\. ',src,re.M)]
    ax={m[1]:m[2] for m in re.finditer(r"^'([^']+)' (.*)$",report,re.M)}
    assert len(guide)==70 and len(glossary)==71
    for key in re.findall(r'\b(?:Definition|Lemma|Proposition|Theorem|Corollary) \d+\.\d+',src):
        assert any(t.startswith(key+'.') for t in outline.values()), key
    names=[n.split('.')[-1] for n,_,_ in decls]
    results=[]
    for n,(nm,ln,b) in enumerate(decls):
        results.append(dict(declaration=nm,chapter=bisect.bisect_right(chapter_starts,ln),line=ln,
            pdf_page=int(proof_pages[nm]),lean_source='F21.lean',axioms=ax[nm],
            status='compiled',semantic_review='pending',
            local_refs=[k for k in names[:n] if re.search(r'\b'+k+r'\b',b)]))
    matches=list(re.finditer(r'^### (?:Exercise|Workshop) (\d+\.\d+)\. (.*)$',src,re.M))
    methods=("full_example retrospective sharp_eight payoff delayed_decision arbitrarily_late separated_digits "
             "nested_capture warnings_example alternating_fails repeat_caught fleeting wrong_choice no_global_header "
             "saving_margin eighth_example inclusive_endpoint unmatched_tails empty_level double_flip diagonal_catches "
             "visits_late right_inverse block_endpoint rescale_price self_observation").split()
    additional=("unused_capacity clashing_forecasts unreachable_target add_payouts meet_criterion common_time "
                "horizon_price permanent_escape small_crowd fourth_ceiling select_twice bounded_accounts "
                "all_fine common_overhead translate_deficit two_ladders two_unseen retime shared_error "
                "cancel_mask weave_equal shorten_parse seed_criterion bounded_deletion weight_rotate recode_trivial").split()
    methods=[m for pair in zip(methods,additional,strict=True) for m in pair]
    assert len(matches)==len(methods)==52 and set(methods)<=set(names)
    assert len({m[1] for m in matches})==len(matches)==len({m[2] for m in matches})
    scopes=dict(line.split('|',1) for line in (D/'scope.tsv').read_text().splitlines())
    assert list(scopes)==[m[1] for m in matches]
    exercises=[]
    for i,(m,method) in enumerate(zip(matches,methods)):
        rest=src[m.end():matches[i+1].start() if i+1<len(matches) else len(src)]
        answer=re.search(r'^(?:### Solution \d+\.\d+|Solution\.)',rest,re.M)
        assert answer and 'Hint.' in rest[:answer.start()] and 'Level ' in rest[:answer.start()]
        exercises.append(dict(id=m[1],title=m[2],level=int(re.search(r'Level (\d)',rest)[1]),
            line=src.count('\n',0,m.start())+1,solution_line=src.count('\n',0,m.end()+answer.start())+1,
            related_declaration='F21.'+method,scope=scopes[m[1]],match='related lemma, full correspondence requires review'))
    audit=['# F21 · Problems, solutions and Lean coverage','',
        'Follow a problem number to its statement, the answer to its written solution, and a declaration to its Lean type and proof. Each row names a useful entry point. Some solutions use several declarations or additional arguments in prose.','',
        '| Problem | Level | Written solution | Related Lean result | Scope and remaining steps |',
        '|---|---:|---|---|---|']
    positions={name:line for name,line,_ in decls}
    for e in exercises:
        key=e["related_declaration"]
        assert positions[key]>e["solution_line"],key
        audit.append(f'| [{e["id"]}](F21.lean#L{e["line"]}) | {e["level"]} | [Answer](F21.lean#L{e["solution_line"]}) | [{key[4:]}](F21.lean#L{positions[key]}) | {e["scope"]} |')
    (D/'EXERCISES.md').write_text('\n'.join(audit)+'\n')
    items=[]
    for m in re.finditer(r'^### (Definition|Lemma|Theorem|Proposition|Corollary|Example|Application) (\d+\.\d+)\. (.*)$',src,re.M):
        items.append(dict(id=m[2],title=m[3],category=m[1],guide=guide[m[2]],line=src.count('\n',0,m.start())+1))
    inventory=dict(results=results,exercises=exercises,numbered_text_items=items,
        chapters=[dict(number=i,title=t,headings=[v for k,v in bs if k=='heading']) for i,(t,bs) in enumerate(parts) if i],
        case_studies=studies,glossary=glossary,figures=figures.captions,limitations='local_refs are syntactic references. See STATUS.md for additional informal obligations. Neither a complete obligation count nor semantic equivalence is asserted.')
    (D/'registry.json').write_text(json.dumps(inventory,ensure_ascii=False,indent=2)+'\n')
    paths=['F21.'+s for s in ('lean','pdf','epub','html')]+['seminar.md','scope.tsv','EXERCISES.md','guide.tsv','glossary.tsv','layout.tex','figures.py','examples.py','check.py','publish.py','registry.json','axioms.txt']
    edition=dict(code='F21',title=name,status='draft',pdf_pages=pages,target_pdf_pages=350,
                 chapters=len(parts)-1,declarations=len(decls),exercises=len(matches),figures=len(figures.captions),case_studies=len(studies),
                 sha256={k:hashlib.sha256((D/k).read_bytes()).hexdigest() for k in paths})
    (D/'edition.json').write_text(json.dumps(edition,indent=2)+'\n')
    print('Registered',len(items),'numbered items,',len(results),'Lean results and',len(exercises),'solved exercises')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Checks require Python assertions')
    subprocess.run([sys.executable,str(D/'check.py')],check=True)
    with tempfile.TemporaryDirectory() as work:
        out=Path(work)
        figures.render(out)
        typeset(out)
        digital(out)
        record()
