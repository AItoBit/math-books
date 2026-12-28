"""Generate the reading editions of F20 from its literate Lean source."""
from pathlib import Path
from html import escape as esc
from io import BytesIO
from xml.etree import ElementTree as ET
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED, ZIP_STORED
import base64, hashlib, json, os, re, subprocess, sys
import fitz

BASE = Path(__file__).resolve().parent
os.chdir(BASE)
stem = 'F20'
src = Path('F20.lean').read_text()
digest = lambda b: hashlib.sha256(b).hexdigest()
codehash = digest(src.encode())
out = Path('print')
out.mkdir(exist_ok=True)
edition = 'Working edition 2 · December 2026'
subtitle = 'Paths, bounds and the sets they require'
title = 'Reverse Mathematics'
ink, sea, terra, gold, cream = '#142C39', '#006961', '#943C24', '#E6AD5B', '#F9F6ED'
mat = ['#F3F6F7', '#DFEAE8', '#95B6B2']
def figure(n):
    w,h = {0:(486,684),1:(570,225),2:(570,170),3:(570,171),4:(570,127),5:(570,180)}[n]
    rows=[]
    add=rows.append
    def rect(x,y,a,b,c):
        add(f'<rect x="{x}" y="{y}" width="{a}" height="{b}" fill="{c}"/>')
    def line(x,y,X,Y,c=ink,t=1.6):
        add(f'<line x1="{x}" y1="{y}" x2="{X}" y2="{Y}" stroke="{c}" stroke-width="{t}"/>')
    def circle(x,y,r,c=ink,bg='white',t=2):
        add(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{bg}" stroke="{c}" stroke-width="{t}"/>')
    def txt(x,y,s,c=ink,k=16,align='middle',fam='sans-serif'):
        add(f'<text x="{x}" y="{y}" text-anchor="{align}" font-size="{k}" font-family="{fam}" fill="{c}">{esc(str(s))}</text>')
    if n==0:
        rect(0,0,w,h,ink)
        line(38,58,448,58,'#71928F',.8)
        txt(38,41,'AItoBit   /   RESEARCH MATHEMATICS',cream,11,'start')
        txt(447,41,'F20',gold,15,'end')
        txt(35,147,'Reverse',cream,53,'start','serif')
        txt(35,202,'Mathematics',cream,53,'start','serif')
        txt(39,245,subtitle,gold,17,'start')
        def xy(j,i):
            return 26+434*(i+.5)/2**j,323+47*j
        for j in range(1,6):
            for i in range(2**j):
                selected=i==11//(2**(5-j))
                line(*xy(j-1,i//2),*xy(j,i),gold if selected else '#5C9492',3 if selected else 1.1)
        for j in range(6):
            for i in range(2**j):
                selected=i==11//(2**(5-j))
                circle(*xy(j,i),5 if selected else 3,gold if selected else '#91C2BB',gold if selected else ink,1.25)
        line(38,610,448,610,'#71928F',.8)
        txt(38,642,'LEAN 4    /    VERSO',cream,11,'start')
        txt(447,642,'WORKING EDITION   02',cream,11,'end')
    if n==1:
        def xy(j,i):return 570*(i+.5)/2**j,23+59*j
        for j in range(1,4):
            for i in range(2**j):
                active=2**j+i in (2,5,10)
                line(*xy(j-1,i//2),*xy(j,i),terra if active else '#8797A0',4 if active else 1.4)
        for j in range(4):
            for i in range(2**j):
                x,y=xy(j,i)
                a=2**j+i
                z=a in (1,2,5,10)
                circle(x,y,17,terra if z else ink,terra if z else 'white')
                txt(x,y+5,a,'white' if z else ink)
    if n==2:
        for y,cols,label in [(48,[0,1,0],'Red request'),(128,[0,1,0,1],'Blue request')]:
            txt(10,y+5,label,ink,17,'start')
            line(170,y,528,y,ink,2)
            for x,b,v in zip(([170,349,528] if len(cols)==3 else [170,290,410,528]),cols,('huv' if len(cols)==3 else 'huwv')):
                circle(x,y,17,ink,ink if b else 'white')
                txt(x,y+6,b,'white' if b else ink)
                txt(x,y-25,v,sea,16)
    if n in (3,5):
        times=range(7) if n==3 else range(5,11)
        data=[1,5,3] if n==3 else [7,12,9]
        dx=57 if n==3 else 65
        txt(14,21,'Day',ink,16,'start')
        for j,t in enumerate(times):
            x=137+dx*j
            txt(x+dx/2,22,t,sea)
            for i,v in enumerate(data):
                y=35+i*43
                rect(x,y,dx-3,39,sea if t>=v else mat[0])
                txt(x+dx/2,y+25,int(t>=v),'white' if t>=v else ink,17)
        for i in range(3):txt(14,60+i*43,'Row '+str(i),ink,16,'start')
        if n==5:
            line(9,118,552,118,terra,3)
            for j in (3,5):line(137+dx*(j+.5),27,137+dx*(j+.5),33,terra,3)
    if n==4:
        def pos(k):return 40+(k-39)*44
        line(pos(39),63,pos(50),63)
        line(pos(40),63,pos(46),63,sea,6)
        for k,label in [(40,'40/64'),(46,'46/64'),(48,'48/64')]:
            x=pos(k)
            line(x,48,x,77)
            txt(x,101,label)
        txt(pos(40),30,'Partial sum',ink,16)
        txt(pos(46)-8,30,'Upper estimate',sea,16,'end')
        txt(pos(48),30,'Threshold',terra,16)
        circle(pos(46),63,6,sea,sea)
        circle(pos(48),63,7,terra)
    return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">'+''.join(rows)+'</svg>').encode()
svg=[figure(i) for i in range(6)]

# A compact intermediate representation keeps prose, code and source locations together.
parts=[dict(title='Opening question',items=[])]
def remember(k,s,line):
    parts[-1]['items'].append((k,s,line))
def lineof(p):return src.count('\n',0,p)+1
def codepiece(block,pos):
    for m in re.finditer(r'(?ms)^\S.*?(?=\n(?=[^\s|])|\Z)',block.strip('\n')):
        s=m[0].strip('\n')
        if s: remember('code',s,lineof(pos+len(block)-len(block.lstrip('\n'))+m.start()))
prev=0
for m in re.finditer(r'/-!(.*?)-/',src,re.S):
    codepiece(src[prev:m.start()],prev)
    for p in re.finditer(r'(?sm)^\S.*?(?=\n\s*\n|\Z)',m[1]):
        s=' '.join(p[0].split())
        if s.startswith('# '):continue
        if re.match(r'^## [0-9]+[.] ',s):
            c,t=s[3:].split('. ',1)
            assert int(c)==len(parts)
            parts.append(dict(title=t,items=[]))
        elif s.startswith('##'):remember('section',s.lstrip('# '),lineof(m.start(1)+p.start()))
        else:remember('text',s,lineof(m.start(1)+p.start()))
    prev=m.end()
codepiece(src[prev:],prev)
strip=lambda s:''.join(s.split())
plain=re.sub(r'/-!.*?-/', '', src,flags=re.S)
assert strip(''.join(s for p in parts for k,s,_ in p['items'] if k=='code'))==strip(plain)
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b',plain)
levels=[2,1,3,3,3,3,2,1,2,4,3,3,2,3,3,4,2,3,4,2,2,3,2,3,3,2,4,4,3,5]
levels[22:22]=[3]
levels[14:14]=[3,4]
theorems=[]; definitions=[]; results=[]; problems=[]; anchors={}; sec={};labels={}
numbered=r'^(Lemma|Theorem|Proposition|Corollary|Example|Definition|Exercise) (\d+\.\d+)\. '
for ch,p in enumerate(parts):
    heading=p['title']; section=0
    for k,s,l in p['items']:
        if k=='section':
            section+=1
            heading=s
            anchors[l]=f's{ch}-{section}'
            sec[l]=s
        elif k=='code':
            q=re.match(r'^(?:noncomputable )?(abbrev|def|structure|theorem|lemma) (\w+)',s)
            if q:
                rec=dict(name=q[2],kind=q[1],line=l,chapter=ch,section=heading)
                (theorems if q[1] in ['theorem','lemma'] else definitions).append(rec)
                anchors[l]='lean-'+q[2]
                assert src.splitlines()[l-1]==s.splitlines()[0],(l,s[:60])
        elif (q:=re.match(numbered,s)):
            rec=dict(id=q[2],category=q[1],chapter=ch,section=heading,line=l,statement=s[q.end():])
            anchors[l]='r'+q[2]
            results.append(rec)
            if q[1]=='Exercise':
                rec['level']=levels[len(problems)]
                problems.append(rec)
        elif s.startswith('Hint.'):
            problems[-1]['hint']=l
        elif s.startswith('Solution.'):
            problems[-1]['solution']=l
            anchors[l]='a'+problems[-1]['id']
assert len(problems)==len(levels) and all('hint' in p and 'solution' in p for p in problems)
assert len(set(anchors.values()))==len(anchors)
assert len(theorems)==len(re.findall(r'^(?:theorem|lemma) ',src,re.M))
for r in results:
    labels[r['line']]=r
    if r['category']=='Exercise':labels[r['solution']]=r
for r in theorems:
    a=src.splitlines()[r['line']-1:]
    body='\n'.join(a[:next((i for i,l in enumerate(a) if i and re.match(r'^[^\s|]',l)),len(a))])
    r['references']=[t['name'] for t in theorems+definitions if t['line']<r['line'] and re.search(r'\b'+t['name']+r'\b',body)]
print(len(parts)-1,'chapters',len(sec),'sections',len(theorems),'proofs',len(problems),'problems')

def tex(s):
    return re.sub(r'([&%#_{}$])',r'\\\1',s).replace(' □',r'~□')
def render_print():
    for j,img in enumerate(svg):
        with fitz.open(stream=img,filetype='svg') as d:
            (out/f'f{j}.pdf').write_bytes(d.convert_to_pdf())
    t=[r"""\documentclass[11pt,openany,twoside]{book}
\usepackage[paperwidth=6.75in,paperheight=9.5in,inner=0.72in,outer=0.57in,top=0.83in,bottom=0.84in,headheight=16pt,headsep=15pt,footskip=28pt]{geometry}
\usepackage{fontspec,graphicx,xcolor,fancyhdr,fancyvrb,needspace,titlesec,multicol}
\usepackage[unicode,bookmarksnumbered,linktoc=all]{hyperref}
\defaultfontfeatures{Ligatures=NoCommon}
\setmainfont{DejaVu Serif}[Scale=0.94]
\setsansfont{DejaVu Sans}[Scale=0.93]
\setmonofont{DejaVu Sans Mono}
\definecolor{ink}{HTML}{142C39}
\definecolor{sea}{HTML}{006961}
\definecolor{terra}{HTML}{943C24}
\definecolor{ash}{HTML}{516570}
\hypersetup{pdftitle={Reverse Mathematics},pdfauthor={AItoBit},pdfsubject={F20, research mathematics},colorlinks=true,linkcolor=sea,urlcolor=sea}
\color{ink}
\setlength{\parindent}{0pt}
\setlength{\parskip}{5pt plus 1pt minus 1pt}
\setlength{\emergencystretch}{2em}
\setcounter{secnumdepth}{0}
\setcounter{tocdepth}{0}
\widowpenalty=10000\clubpenalty=10000\raggedbottom
\pagestyle{fancy}\fancyhf{}
\renewcommand{\headrulewidth}{0.35pt}
\fancyhead[LE,RO]{\sffamily\bfseries\small\color{sea} F20}
\fancyhead[LO,RE]{\sffamily\fontsize{8.6}{10}\selectfont\color{ash}\nouppercase{\leftmark}}
\fancyfoot[LE,RO]{\sffamily\bfseries\color{ink}\thepage}
\fancyfoot[LO,RE]{\sffamily\fontsize{8}{9}\selectfont\color{ash}REVERSE MATHEMATICS}
\fancypagestyle{plain}{\fancyhf{}\renewcommand{\headrulewidth}{0pt}
\fancyfoot[LE,RO]{\sffamily\bfseries\thepage}\fancyfoot[LO,RE]{\sffamily\fontsize{8}{9}\selectfont\color{ash}REVERSE MATHEMATICS}}
\titleformat{\chapter}[display]{\raggedright\bfseries\color{ink}\fontsize{23}{28}\selectfont}{\color{terra}\sffamily\bfseries\fontsize{10}{13}\selectfont CHAPTER \thechapter}{7pt}{}[\vspace{5pt}\color{sea}\titlerule]
\titlespacing*{\chapter}{0pt}{0pt}{15pt}
\titleformat{\section}{\sffamily\bfseries\color{sea}\fontsize{13}{16}\selectfont\raggedright}{}{0pt}{}
\titlespacing*{\section}{0pt}{11pt plus 3pt}{3pt}
\newcommand{\codesize}{\fontsize{8.05}{10.25}\selectfont}
\newcommand{\tagline}[1]{{\sffamily\bfseries\color{terra}#1}}
\newcommand{\minihead}[1]{{\sffamily\bfseries\fontsize{9}{11}\selectfont\color{sea}#1}}
\newcommand{\front}[1]{\chapter*{#1}\markboth{#1}{#1}\addcontentsline{toc}{chapter}{#1}}
\newcommand{\idx}[2]{\hyperref[#1]{#2}\nobreak\dotfill \pageref{#1}\par}
\begin{document}
\thispagestyle{empty}
\pdfbookmark[0]{Reverse Mathematics}{cover}
\AddToHookNext{shipout/background}{\put(0,-\paperheight){\includegraphics[width=\paperwidth,height=\paperheight]{f0.pdf}}}
\null\clearpage
\markboth{Contents}{Contents}
\begingroup\fontsize{10}{12}\selectfont\setlength{\parskip}{0pt}
\renewcommand{\numberline}[1]{\makebox[2.25em][l]{#1}}
\tableofcontents
\endgroup
\clearpage
\front{Opening question}
\minihead{F20\quad / \quad RESEARCH SERIES\quad / \quad WORKING EDITION 2}\par
"""]
    for j,p in enumerate(parts):
        if j:
            t.append(r'\chapter{'+tex(p['title'])+r'}\markboth{'+f"{j:02}   /   "+tex(p['title'])+'}{}')
        t.append(r'\label{ch'+str(j)+'}')
        for k,s,l in p['items']:
            anchor=r'\phantomsection\label{'+anchors[l]+'}' if l in anchors else ''
            if k=='section':
                t.append(r'\needspace{6\baselineskip}\section{'+tex(s)+'}'+anchor)
            elif k=='code':
                if s.startswith('import Std'):
                    t.append(r'\minihead{LEAN 4\quad / \quad MODULE SETTINGS}')
                if s.startswith('theorem '):
                    space=7
                else:space=4
                t.append(r'\par\needspace{'+str(min(space,s.count('\n')+2)*11+7)+r'pt}\begingroup\color{ink}\setlength{\parskip}{0pt}'+anchor+
                  '\n'+r'\begin{Verbatim}[fontsize=\codesize,formatcom=\color{ink},frame=leftline,rulecolor=\color{sea},framerule=1pt,framesep=4pt,xleftmargin=5pt]'+'\n'+s+'\n'+r'\end{Verbatim}'+'\n'+r'\endgroup')
            elif (f:=re.match(r'Figure (\d+)\. (.+)',s)):
                t.append(r'\par\smallskip\begin{minipage}{\linewidth}\centering\includegraphics[width=0.98\linewidth]{f'+f[1]+r'.pdf}\par\raggedright\sffamily\small\color{ash}\textbf{Figure '+f[1]+'.} '+tex(f[2])+r'\end{minipage}\par')
            elif (m:=re.match(numbered,s)):
                a=labels[l]
                marker=r'\tagline{'+m[1]+' '+m[2]+'.}'
                if 'level' in a:
                    marker=r'\hyperref[a'+m[2]+']{'+marker+'} '+r'\minihead{'+('★'*a['level'])+'} '
                t.append(r'\par\needspace{5\baselineskip}'+anchor+marker+' '+tex(s[m.end():])+r'\par')
            elif s.startswith('Solution.'):
                t.append(r'\par\needspace{4\baselineskip}'+anchor+r'\hyperref[r'+labels[l]['id']+r']{\minihead{SOLUTION '+labels[l]['id']+r'}}\quad '+tex(s[10:])+r'\par')
            elif s.startswith('Hint.'):
                t.append(r'\par\needspace{3\baselineskip}{\small\color{ash}\textbf{Hint.} '+tex(s[6:])+r'}\par')
            elif s.startswith('Proof.'):
                t.append(r'\par\needspace{3\baselineskip}\minihead{PROOF}\quad '+tex(s[7:])+r'\par')
            else:t.append(tex(s)+r'\par')
    t.append(r"""\front{Study index}
\minihead{CHAPTERS AND TOPICS}\par
\begingroup\small\raggedright\setlength{\parskip}{2pt}""")
    for ch,p in enumerate(parts):
        t.append(r'\par\needspace{4\baselineskip}\textbf{'+(str(ch)+'  ' if ch else '')+tex(p['title'])+r'}\par')
        for k,s,l in p['items']:
            if k=='section':t.append(r'\idx{'+anchors[l]+'}{'+tex(s)+'}')
    t.append(r"""\endgroup
\front{Problems and solutions}
The first page number points to the exercise and the second to its solution. Select an exercise label in the text to go directly to the solution. The solution label returns to the question.\par
\begingroup\sffamily\fontsize{9.4}{12.2}\selectfont\setlength{\parskip}{1pt}""")
    for prob in problems:
        i=prob['id']
        t.append(r'\hyperref[r'+i+r']{\makebox[33pt][l]{'+i+r'}\makebox[50pt][l]{'+'★'*prob['level']+'}'+tex(prob['section'])+r'}\dotfill\pageref{r'+i+r'}\enspace/\enspace\pageref{a'+i+r'}\par')
    t.append(r"""\endgroup
\front{Lean declaration index}
The first list gives definitions, abbreviations and structures. The second gives the named proofs. Each reference goes to the start of the declaration.\par
\begingroup\setlength{\parskip}{1pt}\ttfamily\fontsize{8.6}{11.1}\selectfont\raggedright""")
    for name,group in [('Objects and predicates',definitions),('Theorems and lemmas',theorems)]:
        t.append(r'\section{'+name+r'}\begin{multicols}{2}')
        for r in sorted(group,key=lambda r:r['name'].lower()):
            t.append(r'\idx{lean-'+r['name']+'}{'+tex(r['name'])+'}')
        t.append(r'\end{multicols}')
    t.append(r"""\endgroup
\par\needspace{6\baselineskip}\section{Edition note}
AItoBit Mathematics Series, F20. Working edition 2, December 2026. This revision develops Chapters 7 to 17 from the six-chapter working copy. Copyright remains with the contributors. Distributed under the repository’s GNU General Public License, version 3. For corrections, cite the chapter, result or Lean name at \href{https://github.com/AItoBit/math-books/issues}{the project issue tracker}.\par
\end{document}""")
    (out/'F20.tex').write_text('\n'.join(t)+'\n')
    for i in range(3):
        with (out/'run.log').open('w') as f:
            subprocess.run(['xelatex','-halt-on-error','-interaction=nonstopmode','F20.tex'],cwd=out,env={**os.environ,'SOURCE_DATE_EPOCH':'1798416000','FORCE_SOURCE_DATE':'1'},check=True,stdout=f,stderr=subprocess.STDOUT)
    Path('F20.pdf').write_bytes((out/'F20.pdf').read_bytes())
if '--digital' not in sys.argv:render_print()


css="""
body{margin:0 auto;max-width:46rem;padding:1.6rem;color:#142c39;background:#fffefa;font:1.09rem/1.64 Georgia,serif}
h1,h2,h3,h4,nav,summary,.tag,figcaption,button,input,footer,.kicker{font-family:system-ui,sans-serif;line-height:1.28}h1{font-size:2.2rem;letter-spacing:-.04em}h2{font-size:1.95rem;letter-spacing:-.035em}h3{font-size:1.32rem;margin-top:1.8em;color:#006961}
a{color:#00635c;text-underline-offset:.16em}p{margin:0 0 .83em}section{margin:3.8rem 0}nav li{margin:.55em 0}nav ol ol{font-size:.9em}
pre{background:#f0f5f4;color:#172d39;border-left:.2rem solid #006961;padding:.78rem;margin:.7em 0;font: .84rem/1.47 monospace;overflow-wrap:anywhere;white-space:pre-wrap;word-break:break-word;tab-size:2}
code{font-family:monospace;white-space:pre-wrap}figure{margin:1.4em 0;page-break-inside:avoid}img{max-width:100%;height:auto}
figure img{width:100%;background:white}figcaption,.hint{font-size:.91em;color:#465962}
.tag,.kicker{color:#943c24;font-weight:700;font-size:.87em}.kicker{text-transform:uppercase;letter-spacing:.12em}
.meta{font-size:.92em} .stars{font: .77rem system-ui;color:#006961;white-space:nowrap}
li{overflow-wrap:anywhere} .index{font-size:.91em;column-width:19rem;line-height:1.55;padding-left:1.2em}
:target{outline:2px solid #bd7c2c;outline-offset:.28em}*{scroll-margin-top:5rem}h2,h3{break-after:avoid}
"""
webcss="""
body.reading main pre,body.reading main .copy{display:none}
html{color-scheme:light dark}.tools{display:flex;position:sticky;top:0;gap:.65rem;align-items:center;z-index:2;background:#fffefa;padding:.6rem 0;border-bottom:1px solid #a2b2b4;font:.87rem system-ui}
input{flex:1;min-width:0}button,input{border:1px solid #8ca29f;background:transparent;padding:.5em;color:inherit;border-radius:.25em}button{cursor:pointer}
h1{font: bold clamp(2.1rem,7vw,4rem)/1.09 Georgia,serif;margin:.44em 0}
nav ol{padding-left:1.6rem} summary{cursor:pointer}details{margin:.78em 0}
#matches{max-height:48vh;overflow:auto}#matches a{display:block;padding:.4em 0}
section{border-top:1px solid #8ca29f;padding-top:2rem}.pager{display:flex;justify-content:space-between;margin-top:1.7em}
header{padding:2.2rem 0 1.4rem} .copy{float:right;font-size:.73rem;margin:.5rem}
@media(prefers-color-scheme:dark){body,.tools{background:#10232c;color:#e0eeee}a,h3,.stars{color:#97dcd1}.tag,.kicker{color:#ffbd85}pre{background:#1b3641;color:#f5f4e9}.hint,figcaption{color:#bfd2d8}}
@media(max-width:580px){.tools{flex-wrap:wrap}#find{flex-basis:100%}body{padding:1rem}pre{font-size:.76rem}.copy{float:none}.tools{font-size:.76rem}}
@media print{.copy,.tools,.pager{display:none}section{break-before:page}}
"""
js="""
const query=document.querySelector('#find'), panel=document.querySelector('#matches');
const display=document.createElement('button');
function showCode(show){
  document.body.classList.toggle('reading',!show);
  display.textContent=show?'Hide Lean':'Show Lean';
}
display.onclick=()=>showCode(document.body.classList.contains('reading'));
query.before(display);showCode(true);
document.addEventListener('click',e=>{
  const a=e.target.closest('a[href^="#"]');
  if(a && document.getElementById(a.hash.slice(1))?.tagName==='PRE')showCode(true);
},true);
const nodes=[...document.querySelectorAll('section [id]')];
query.addEventListener('input',()=>{
  const term=query.value.trim().toLowerCase();panel.replaceChildren();
  if(!term)return;
  const matches=nodes.filter(x=>x.textContent.toLowerCase().includes(term));
  panel.textContent=matches.length+' matches';
  for (const x of matches.slice(0,40)){
    const a=document.createElement('a');a.href='#'+x.id;
    a.textContent=x.closest('section').querySelector('h2').textContent+' · '+x.textContent.trim().slice(0,85);
    a.onclick=()=>{query.value='';panel.replaceChildren()};panel.append(a)
  }
});
for(const pre of document.querySelectorAll('pre')){
  const b=document.createElement('button'); b.className='copy';b.textContent='Copy';
  b.onclick=async()=>{try{await navigator.clipboard.writeText(pre.textContent);b.textContent='Copied'}
  catch(e){const sel=window.getSelection();sel.removeAllRanges();sel.selectAllChildren(pre);b.textContent='Selected'}
  setTimeout(()=>b.textContent='Copy',1800)};pre.before(b);
}
"""
def addr(i,tag='',web=False):
    return ('#'+(tag or 'ch'+str(i))) if web else ('c%d.xhtml'%i+('#'+tag if tag else ''))
def link(i,tag,text,web=False):
    return '<a href="'+addr(i,tag,web)+'">'+esc(text)+'</a>'
def chapter(i,web):
    p=parts[i]
    items=[f'<section id="ch{i}"><p class="kicker">F20 · '+('Chapter %02d'%i if i else 'Preface')+'</p><h2>'+esc(p['title'])+'</h2>']
    for k,s,l in p['items']:
        key=anchors.get(l,'p'+str(l))
        tag=' id="'+key+'"'
        if k=='section':
            items.append('<h3'+tag+'>'+esc(s)+'</h3>')
        elif k=='code':
            items.append('<pre'+tag+'><code>'+esc(s)+'</code></pre>')
        elif (f:=re.match(r'Figure (\d+)\. (.+)',s)):
            path='data:image/svg+xml;base64,'+base64.b64encode(svg[int(f[1])]).decode() if web else 'f'+f[1]+'.svg'
            items.append('<figure'+tag+'><img src="'+path+'" alt="'+esc(f[2])+'"/><figcaption>'+esc(s)+'</figcaption></figure>')
        elif (m:=re.match(numbered,s)):
            a=labels[l]
            marker=esc(m[0].rstrip())
            if 'level' in a:
                marker=link(i,'a'+m[2],m[0].rstrip(),web)+' <span class="stars">'+'★'*a['level']+'</span>'
            items.append('<p'+tag+'><strong class="tag">'+marker+'</strong> '+esc(s[m.end():])+'</p>')
        elif s.startswith('Solution.'):
            num=labels[l]['id']
            items.append('<p'+tag+'><strong class="tag">'+link(i,'r'+num,'Solution '+num,web)+'</strong> · '+esc(s[10:])+'</p>')
        elif s.startswith('Hint.'):
            items.append('<p'+tag+' class="hint"><em>Hint.</em> '+esc(s[6:])+'</p>')
        else:items.append('<p'+tag+'>'+esc(s).replace('Proof. ','<strong>Proof.</strong> ',1)+'</p>')
    if web:items.append('<nav class="pager">'+(link(i-1,'','← Previous',True) if i else '')+'<a href="#contents">Contents</a>'+link(i+1,'','Next →',True)+'</nav>')
    return '\n'.join(items)+'</section>'
def bookindex(web):
    t=[f'<section id="ch{len(parts)}"><h2>Study index</h2><h3>Problems and solutions</h3><ol>']
    for a in problems:
        i=a['chapter']
        t.append('<li>'+link(i,'r'+a['id'],a['id']+' · '+a['section'],web)+' · '+link(i,'a'+a['id'],'Solution',web)+'</li>')
    t.append('</ol>')
    for name,group in [('Objects and predicates',definitions),('Theorems and lemmas',theorems)]:
        t.append('<h3>'+name+'</h3><ul class="index">')
        for r in sorted(group,key=lambda r:r['name'].lower()):
            t.append('<li>'+link(r['chapter'],'lean-'+r['name'],r['name'],web)+'</li>')
        t.append('</ul>')
    return ''.join(t)+"""<h3>Edition note</h3><p>Working edition 2, December 2026. This revision develops Chapters 7 to 17 from the six-chapter working copy. Copyright remains with the contributors. Distributed under the repository’s GNU General Public License, version 3. Cite chapter and result number in <a href="https://github.com/AItoBit/math-books/issues">corrections</a>.</p></section>"""
def contents(web):
    s=[]
    for j,p in enumerate(parts):
        ss=[link(j,anchors[l],t,web) for k,t,l in p['items'] if k=='section']
        body=link(j,'',('%d. '%j if j else '')+p['title'],web)
        if ss:
            extra='<ol>'+''.join('<li>'+t+'</li>' for t in ss)+'</ol>'
            body+=('<details><summary>Sections</summary>'+extra+'</details>') if web else extra
        s.append('<li>'+body+'</li>')
    return '<ol style="list-style:none">'+''.join(s)+'<li>'+link(len(parts),'','Study index',web)+'</li></ol>'
head='<p class="kicker">F20 · AItoBit research mathematics</p><h1>'+title+'</h1><p>'+subtitle+'</p><p class="meta">'+edition+'</p>'
doc='''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>F20 · Reverse Mathematics</title><style>'''+css+webcss+'''</style></head><body><header>'''+head+'''</header>
<div class="tools"><a href="#contents">Contents</a><a href="#ch18">Proof index</a><input type="search" id="find" placeholder="Find a term or declaration" aria-label="Search the book"/></div>
<div id="matches" aria-live="polite"></div><nav id="contents"><h2>Contents</h2>'''+contents(True)+'</nav><main>'+''.join(chapter(j,True) for j in range(len(parts)))+bookindex(True)+'</main><script>'+js+'</script></body></html>'
Path('F20.html').write_text(doc)

def xhtml(label,body):
    return ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" lang="en" xml:lang="en"><head><title>'+esc(label)+'</title><link rel="stylesheet" type="text/css" href="style.css"/></head><body>'+body+'</body></html>')
with ZipFile('F20.epub','w') as z:
    def put(name,data):
        z.writestr(ZipInfo(name,(2026,12,28,0,0,0)),data,compress_type=ZIP_STORED if name=='mimetype' else ZIP_DEFLATED)
    put('mimetype','application/epub+zip')
    put('META-INF/container.xml','<?xml version="1.0" encoding="utf-8"?><container xmlns="urn:oasis:names:tc:opendocument:xmlns:container" version="1.0"><rootfiles><rootfile full-path="EPUB/book.opf" media-type="application/oebps-package+xml"/></rootfiles></container>')
    manifest=[];spine=[]
    def emit(path,kind,data,prop='',read=False):
        name=path.split('.')[0]
        props=' properties="'+prop+'"' if prop else ''
        manifest.append(f'<item id="{name}" href="{path}" media-type="{kind}"{props}/>')
        if read:spine.append(f'<itemref idref="{name}"/>')
        put('EPUB/'+path,data)
    emit('style.css','text/css',css)
    for i,s in enumerate(svg):emit(f'f{i}.svg','image/svg+xml',s,'cover-image' if not i else '')
    emit('cover.xhtml','application/xhtml+xml',xhtml(title,'<div><img src="f0.svg" alt="Reverse Mathematics. Paths, bounds and the sets they require. F20."/></div>'),read=True)
    emit('toc.xhtml','application/xhtml+xml',xhtml('Contents',head+'<nav epub:type="toc" id="toc"><h2>Contents</h2>'+contents(False)+'</nav>'),'nav',True)
    for j,p in enumerate(parts):emit(f'c{j}.xhtml','application/xhtml+xml',xhtml(p['title'],chapter(j,False)),read=True)
    emit(f'c{len(parts)}.xhtml','application/xhtml+xml',xhtml('Study index',bookindex(False)),read=True)
    put('EPUB/book.opf','''<?xml version="1.0" encoding="utf-8"?>
<package xmlns="http://www.idpf.org/2007/opf" unique-identifier="bookid" version="3.0" xml:lang="en"><metadata xmlns:dc="http://purl.org/dc/elements/1.1/">
<dc:identifier id="bookid">urn:sha256:'''+codehash+'''</dc:identifier><dc:title>Reverse Mathematics</dc:title><dc:creator>AItoBit</dc:creator><dc:language>en</dc:language><dc:subject>Reverse mathematics</dc:subject><dc:rights>GPL version 3</dc:rights><meta property="dcterms:modified">2026-12-28T00:00:00Z</meta></metadata>
<manifest>'''+''.join(manifest)+'</manifest><spine>'+''.join(spine)+'</spine></package>')


# These links identify related arguments. They do not certify a translation
# of a second-order theory to Lean.
if not __debug__:
    raise RuntimeError('Run the publishing checks with assertions enabled.')
sys.path.insert(0, str(BASE.parents[2]/'tools'))
from research_proofs import proof_index
assert proof_index(BASE,write=True)==len(theorems)
with fitz.open('F20.pdf') as doc:
    pagecount=len(doc)
    assert all(p.get_text().strip() for p in doc)
    assert all(0<=t['page']<pagecount for p in doc for t in p.get_links() if t['kind'] in (fitz.LINK_GOTO,fitz.LINK_NAMED))
aux=(out/'F20.aux').read_text()
pages={a:int(b) for a,b in re.findall(r'\\newlabel\{([^}]+)\}\{\{[^}]*\}\{(\d+)\}',aux)}
for entry in definitions+theorems:
    entry['page']=pages['lean-'+entry['name']]
    if 'references' not in entry:
        code=next(s for k,s,l in parts[entry['chapter']]['items'] if l==entry['line'])
        entry['references']=[q['name'] for q in definitions+theorems
            if q['line']<entry['line'] and re.search(r'\b'+q['name']+r'\b',code)]
# Some discussions span several adjacent numbered items.
spans={
 '10.2':['two_steps','three_steps','Wiring','read_colors','network_finite','network_reads','separation_of_graph'],
 '9.1':['Separates'], '9.3':['request_path'],
 '9.4':['Separation','separation_of_wkl'],
 '9.6':['route','live_table','childCode','deeper','same_depth','room','productive',
        'live_word','put_code','live_child','rejected','rejection','walk','directions',
        'walk_code','wkl_of_separation','separation_equivalence'],
 '9.7':['strict_conflict','weak_ties'],
 '11.2':['InitialDot','initial_unique','initial_exists','Clock','ticket','ticket_injective','ticket_decodes','tickets_project','visit_once','visit_all','injective_directory'],
 '11.3':['ticket'], '12.1':['Rising','RowLimit'], '12.2':['stair','stair_limit'],
 '13.1':['strict_margin','TailTest','negativeReport','tail_directory'],
 '13.2':[], '16.1':['Rule','EarlierOnly','Solves']}
scope={
 '8.3':'Locality and survival. The internal comprehension analysis is in prose.',
 '9.6':'Stream separation implies the path principle. The proof in the base theory is in prose.',
 '10.2':'See the numbered graph, finite district colorings and decoding in Theorem 11.12. Internal derivability is outside the Lean model.',
 '10.3':'The local coloring constraints. The global assignment uses the prose construction.',
 '11.1':'Definition of an external formal system.',
 '11.2':'The schedule and injection are proved through Corollary 11.8. The induction on arithmetical formulas remains in prose.',
 '11.3':'The worked trace illustrates the ticket rule.',
 '13.1':'Margin arithmetic and conditional recovery. The grid and rational construction are in prose.',
 '13.2':'Grid computation in prose.',
 '14.2':'Finite stabilization in Lean. The induction budget is discussed in prose.',
 '14.3':'Extraction from homogeneous triples. Formal syntax of the base theory is outside the code.',
 '15.1':'Diagonal argument given reports. The existence of the universal machine and the model argument are in prose.',
 '15.2':'Relative cover criterion. Computable coding is discussed in prose.',
 '15.3':'Diagonal contradiction. The computability interpretation is in prose.',
 '16.1':'Abstract recursion parameters. The formal system is described in prose.',
 '16.4':'Descending sequences in the example. The comprehension scheme is described in prose.'}
names={d['name'] for d in definitions+theorems}
for i,r in enumerate(results):
    number=r['id']
    r['page']=pages['r'+number]
    if 'solution' in r:
        r['solution_page']=pages['a'+number]
    stop=results[i+1]['line'] if i+1<len(results) else len(src.splitlines())+1
    nearby=[d for d in definitions+theorems if r['line']<d['line']<stop and d['chapter']==r['chapter']]
    related=spans.get(number,[d['name'] for d in sorted(nearby,key=lambda x:x['line'])])
    assert set(related)<=names,(number,set(related)-names)
    r['related_lean']=related
    if number in scope:r['scope']=scope[number]
chapters=[dict(number=j,title=p['title'],page=pages['ch'+str(j)],
               sections=[dict(line=l,title=t,page=pages[anchors[l]]) for k,t,l in p['items'] if k=='section'])
          for j,p in enumerate(parts)]
def save(file,data):
    Path(file).write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
save('results.json',dict(source='F20.lean',sha256=codehash,namespace='F20',
    guide='Lines are one-based. Related names and earlier textual references are reading aids. Consult the Lean statement for exact scope.',
    chapters=chapters,results=results,definitions=definitions,proofs=theorems))
save('edition.json',dict(code=stem,title=title,status='draft',language='en',
    pdf_pages=pagecount,target_pdf_pages=400,chapters=len(parts)-1,
    exercises=len(problems),solutions=sum('solution' in p for p in problems),
    named_proofs=len(theorems),objects=len(definitions),numbered_items=len(results),
    formal_coverage='Partial. See STATUS.md and the closing guide in Chapter 17.',
    sha256={name:digest(Path(name).read_bytes()) for name in
            ('F20.lean','F20.pdf','F20.epub','F20.html','axioms.txt','proofs.md','results.json')}))

