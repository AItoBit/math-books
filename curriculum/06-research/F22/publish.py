"""Generate the reading editions of F22 from its literate Lean source."""
from pathlib import Path
from html import escape as esc
from io import BytesIO
from xml.etree import ElementTree as ET
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED, ZIP_STORED
import base64, hashlib, json, os, re, subprocess, sys
import fitz

BASE = Path(__file__).resolve().parent
os.chdir(BASE)
stem = 'F22'
src = Path('F22.lean').read_text()
digest = lambda b: hashlib.sha256(b).hexdigest()
codehash = digest(src.encode())
out = Path('print')
out.mkdir(exist_ok=True)
edition = 'Working edition 2 · December 2026'
subtitle = 'From existence to computable bounds'
title = 'Proof Mining'
ink, sea, terra, gold, cream = '#142544', '#006756', '#9C3C1D', '#E6AD5B', '#F9F6ED'
mat = ['#F3F6F7', '#DFEAE8', '#95B6B2']
from figures import figure
import textwrap
def laid(s):
    lines=[]
    for line in s.splitlines():
        if not line.strip():lines.append('');continue
        left=len(line)-len(line.lstrip())
        lines.extend(textwrap.wrap(line,width=47,subsequent_indent=' '*min(14,left+3),
                                   break_long_words=False,break_on_hyphens=False))
    return '\n'.join(lines)
figs=[int(x) for x in re.findall(r'^Figure (\d+)\.',src,re.M)]
assert figs==list(range(1,len(figs)+1))
svg=[figure(i) for i in range(len(figs)+1)]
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
levels=[2,2,2,2,3,2,2,2,3,2,2,1,2,3,3,2,1,3,2,2,3,4,2,3,3,3,2,3,3,3,3,2,3,4,2,4,3,3,3,4,3,4,4,4,3,3,4,4,4,5,3,4,3,4,4,5,3,4,2,5]
levels += [3,4,4,5,3,4,4,4,5,4,3,5,3,5,4,4,4,5,4,5]
levels=levels[:len(re.findall(r'^Exercise [0-9]+[.]',src,re.M))]
theorems=[]; definitions=[]; results=[]; problems=[]; anchors={}; sec={};labels={}
numbered=r'^(Lemma|Theorem|Proposition|Corollary|Example|Counterexample|Definition|Exercise) (\d+\.\d+)\. '
for ch,p in enumerate(parts):
    heading=p['title']; section=0
    for k,s,l in p['items']:
        if k=='section':
            section+=1
            heading=s
            anchors[l]=f's{ch}-{section}'
            sec[l]=s
        elif k=='code':
            q=re.match(r'^(?:noncomputable )?(abbrev|def|structure|inductive|theorem|lemma) (\w+)',s)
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

gloss=[s.split('\t') for s in Path('glossary.tsv').read_text().strip().splitlines()]
lookup={r['name']:r['chapter'] for r in definitions+theorems}
assert all(name in lookup for _,name,_ in gloss)
assert len(set(a for a,b,c in gloss))==len(gloss)
def cite(s,f):
    def repl(m):
        addr=('https://doi.org/' if m[1]=='DOI' else 'https://arxiv.org/abs/') + m[2]
        return f(addr,m[0])
    return re.sub(r'\b(DOI|arXiv) ([\w./-]+[0-9])(?=\.)',repl,s)
# Reproducible numerical companions to the proofs. The examples use
# the defining recursions, independently of Lean reduction.
def worksheets():
    H=lambda i:2**i-1
    heights=[1,2,3,4,5,6,7,8,9,10]
    def last_drop(b):
        starts=[H(k) for k in range(b)]
        f=lambda n:sum(n<=j for j in starts)
        assert all(f(H(k))==b-k for k in range(b+1))
        first=starts[-1]+1
        assert f(first)==0<f(first-1)
        return b,first,H(b),H(b)-first
    yield ('Walk and clock',11,'Growing requests on the sharp record',
        'Start at zero with b units. Put one drop immediately after each of the first b walk positions. The first zero is a date on the physical clock. The search reports the first quiet start it visits. The last column measures the delay in days.',
        ['Credit','First zero','Reported','Delay'],[last_drop(b) for b in heights],
        'At four units compare day eight with day fifteen. With ten units the last failed test jumps from 511 to 1023. The reading on day 512 was already zero.')
    ds=[0,1,2,3,4,7,8,9,16,31,32,1024]
    def prices(d):
        h=0
        while 2**h<d:h+=1
        assert 2**h>=d and (h==0 or 2**(h-1)<d)
        return d,5+d,5+h,d-h
    yield ('Precision budget',30,'Two controls at output level three',
        'The cover needs level five in both calculations. Only the residual test changes with the length d. The linear control adds d. The balanced control adds the smallest height h with capacity at least d. The saving is measured in levels.',
        ['Length','Linear','Balanced','Saved'],[prices(d) for d in ds],
        'Nine steps require one more round than eight. The balanced price then holds through sixteen. The cost in days depends on the hitting bound.')
    qs=[1,2,3,4,5,6,7,8,9,10,11]
    def risk(q):
        passes=10//q+1
        assert (passes-1)*q<=10<passes*q
        return q-1,passes,H(passes-1),H(passes)
    yield ('Risk and observation',32,'Ten equally weighted histories',
        'Each history starts at one. The first column is the allowed number of failures. Add one to get the strict threshold q. The walk uses growing durations. The two right columns separate the latest candidate start from its endpoint.',
        ['Allowed','Tests','Start','End'],[risk(q) for q in qs],
        'Allowing one failure cuts the start bound from 1023 to 31. At ten failures every window works, so the first test can be skipped.')
sheets=list(worksheets())

def tex(s):
    return re.sub(r'([&%#_{}$])',r'\\\1',s).replace(' □',r'~□')
def render_print():
    for j,img in enumerate(svg):
        with fitz.open(stream=img,filetype='svg') as d:
            (out/f'f{j}.pdf').write_bytes(d.convert_to_pdf())
    t=[r"""\documentclass[12pt,openany,twoside]{book}
\usepackage[paperwidth=5.25in,paperheight=8in,inner=0.72in,outer=0.60in,top=0.78in,bottom=0.80in,headheight=16pt,headsep=15pt,footskip=28pt]{geometry}
\usepackage{fontspec,graphicx,xcolor,fancyhdr,fancyvrb,needspace,titlesec,multicol}
\usepackage[unicode,bookmarksnumbered,linktoc=all]{hyperref}
\defaultfontfeatures{Ligatures=NoCommon}
\setmainfont{DejaVu Serif}[Scale=1.0]
\setsansfont{DejaVu Sans}[Scale=0.93]
\setmonofont{DejaVu Sans Mono}
\definecolor{ink}{HTML}{142544}
\definecolor{sea}{HTML}{006756}
\definecolor{terra}{HTML}{9C3C1D}
\definecolor{ash}{HTML}{516570}
\hypersetup{pdftitle={Proof Mining},pdfauthor={AItoBit},pdfsubject={F22, research mathematics},colorlinks=true,linkcolor=sea,urlcolor=sea}
\color{ink}
\setlength{\parindent}{0pt}
\setlength{\parskip}{4.7pt plus 1pt minus 1pt}
\linespread{1.08}\selectfont
\setlength{\emergencystretch}{2em}
\setcounter{secnumdepth}{0}
\setcounter{tocdepth}{0}
\widowpenalty=10000\clubpenalty=10000\raggedbottom
\pagestyle{fancy}\fancyhf{}
\renewcommand{\headrulewidth}{0.35pt}
\fancyhead[LE,RO]{\sffamily\bfseries\small\color{sea} F22}
\fancyhead[LO,RE]{\sffamily\fontsize{7.6}{9}\selectfont\color{ash}\nouppercase{\leftmark}}
\fancyfoot[LE,RO]{\sffamily\bfseries\color{ink}\thepage}
\fancyfoot[LO,RE]{\sffamily\fontsize{8}{9}\selectfont\color{ash}PROOF MINING}
\fancypagestyle{plain}{\fancyhf{}\renewcommand{\headrulewidth}{0pt}
\fancyfoot[LE,RO]{\sffamily\bfseries\thepage}\fancyfoot[LO,RE]{\sffamily\fontsize{8}{9}\selectfont\color{ash}PROOF MINING}}
\titleformat{\chapter}[display]{\raggedright\bfseries\color{ink}\fontsize{21}{25}\selectfont}{\color{terra}\sffamily\bfseries\fontsize{10}{13}\selectfont CHAPTER \thechapter}{7pt}{}[\vspace{5pt}\color{sea}\titlerule]
\titlespacing*{\chapter}{0pt}{0pt}{15pt}
\titleformat{\section}{\sffamily\bfseries\color{sea}\fontsize{13}{16}\selectfont\raggedright}{}{0pt}{}
\titlespacing*{\section}{0pt}{11pt plus 3pt}{3pt}
\newcommand{\codesize}{\fontsize{9.3}{12.0}\selectfont}
\newcommand{\tagline}[1]{{\sffamily\bfseries\color{terra}#1}}
\newcommand{\minihead}[1]{{\sffamily\bfseries\fontsize{9}{11}\selectfont\color{sea}#1}}
\newcommand{\front}[1]{\chapter*{#1}\markboth{#1}{#1}\addcontentsline{toc}{chapter}{#1}}
\newcommand{\idx}[2]{\hyperref[#1]{#2}\nobreak\dotfill \pageref{#1}\par}
\begin{document}
\thispagestyle{empty}
\pdfbookmark[0]{Proof Mining}{cover}
\AddToHookNext{shipout/background}{\put(0,-\paperheight){\includegraphics[width=\paperwidth,height=\paperheight]{f0.pdf}}}
\null\clearpage
\markboth{Contents}{Contents}
\begingroup\fontsize{10}{12}\selectfont\setlength{\parskip}{0pt}
\renewcommand{\numberline}[1]{\makebox[2.25em][l]{#1}}
\tableofcontents
\endgroup
\clearpage
\front{Opening question}
\minihead{F22\quad / \quad RESEARCH SERIES\quad / \quad WORKING EDITION 2}\par
"""]
    for j,p in enumerate(parts):
        if j:
            t.append(r'\chapter{'+tex(p['title'])+r'}\markboth{'+f"{j:02}   /   "+tex(p['title'])+'}{}')
        t.append(r'\label{ch'+str(j)+'}')
        for k,s,l in p['items']:
            anchor=r'\phantomsection\label{'+anchors[l]+'}' if l in anchors else ''
            if k=='section':
                t.append((r'\nopagebreak[4]' if j and p['items'][0][2]==l else r'\needspace{6\baselineskip}')+r'\section{'+tex(s)+'}'+anchor)
            elif k=='code':
                if s.startswith('import Std'):
                    t.append(r'\minihead{LEAN 4\quad / \quad MODULE SETTINGS}')
                if s.startswith('theorem '):
                    space=7
                else:space=4
                t.append(r'\par\needspace{'+str(min(space,laid(s).count('\n')+2)*12+7)+r'pt}\begingroup\color{ink}\setlength{\parskip}{0pt}'+anchor+
                  '\n'+r'\begin{Verbatim}[fontsize=\codesize,formatcom=\color{ink},frame=leftline,rulecolor=\color{sea},framerule=1pt,framesep=4pt,xleftmargin=5pt]'+'\n'+laid(s)+'\n'+r'\end{Verbatim}'+'\n'+r'\endgroup')
            elif (f:=re.match(r'Figure (\d+)\. (.+)',s)):
                t.append(r'\par\penalty0\smallskip\begin{minipage}{\linewidth}\centering\includegraphics[width=0.98\linewidth]{f'+f[1]+r'.pdf}\par\raggedright\sffamily\small\color{ash}\textbf{Figure '+f[1]+'.} '+tex(f[2])+r'\end{minipage}\par')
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
            else:t.append(cite(tex(s),lambda u,v:r'\href{'+u+'}{'+v+'}')+r'\par')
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
\front{Glossary}
\begingroup\raggedright\fontsize{10.9}{13.2}\selectfont\setlength{\parskip}{5pt}
The page after each term opens the corresponding definition or proof. Interpret each entry using the conventions of this volume.\par""")
    for term,name,desc in gloss:
        t.append(r'\par\needspace{4\baselineskip}\hyperref[lean-'+name+r']{\textbf{'+tex(term)+r'}}\enspace\pageref{lean-'+name+r'}\quad '+tex(desc)+r'\par')
    t.append(r'\endgroup')
    for heading,ch,topic,pre,columns,body,post in sheets:
        t.append(r'\front{'+tex(heading)+r'}\minihead{\hyperref[ch'+str(ch)+r']{COMPUTATION  /  CHAPTER '+str(ch)+r'}}\par\textbf{'+tex(topic)+r'}\par\begingroup\fontsize{10.6}{12.8}\selectfont\raggedright '+tex(pre)+r'\par')
        t.append(r'\medskip\renewcommand{\arraystretch}{1.08}\sffamily\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}rrrr@{}}')
        t.append(' & '.join(r'\textbf{'+x+'}' for x in columns)+r'\\\hline')
        for row in body:t.append(' & '.join(map(str,row))+r'\\')
        t.append(r'\hline\end{tabular*}\par\medskip\rmfamily '+tex(post)+r'\par\endgroup')
    t.append(r"""\front{Lean index}
The first list gives definitions, abbreviations, structures and inductive types. The second gives the named proofs. Each reference goes to the start of the declaration.\par
\begingroup\setlength{\parskip}{1pt}\ttfamily\fontsize{7.9}{10.2}\selectfont\raggedright""")
    for name,group in [('Objects and predicates',definitions),('Theorems and lemmas',theorems)]:
        t.append(r'\section{'+name+r'}\begin{multicols}{2}')
        for r in sorted(group,key=lambda r:r['name'].lower()):
            t.append(r'\idx{lean-'+r['name']+'}{'+tex(r['name']).replace(r'\_',r'\_\allowbreak ')+'}')
        t.append(r'\end{multicols}')
    t.append(r"""\endgroup
\par\needspace{6\baselineskip}\section{Edition note}
AItoBit Mathematics Series, F22. Working edition 2, December 2026. The first five chapters extend the earlier study of falling records. Copyright remains with the contributors. Distributed under the repository’s GNU General Public License, version 3. For corrections, cite the chapter, result or Lean name at \href{https://github.com/AItoBit/math-books/issues}{the project issue tracker}.\par
\end{document}""")
    (out/'F22.tex').write_text('\n'.join(t)+'\n')
    if '--tex-only' in sys.argv:sys.exit(0)
    for i in range(2 if '--preview' in sys.argv else 3):
        with (out/'run.log').open('w') as f:
            subprocess.run(['xelatex','-halt-on-error','-interaction=nonstopmode','F22.tex'],cwd=out,env={**os.environ,'SOURCE_DATE_EPOCH':'1798416000','FORCE_SOURCE_DATE':'1'},check=True,stdout=f,stderr=subprocess.STDOUT)
    Path('F22.pdf').write_bytes((out/'F22.pdf').read_bytes())
if '--digital' not in sys.argv:render_print()


css="""
body{margin:0 auto;max-width:46rem;padding:1.6rem;color:#142c39;background:#fffefa;font:1.09rem/1.64 Georgia,serif}
h1,h2,h3,h4,nav,summary,.tag,figcaption,button,input,footer,.kicker{font-family:system-ui,sans-serif;line-height:1.28}h1{font-size:2.2rem;letter-spacing:-.04em}h2{font-size:1.95rem;letter-spacing:-.035em}h3{font-size:1.32rem;margin-top:1.8em;color:#006756}
a{color:#00635c;text-underline-offset:.16em}p{margin:0 0 .83em}section{margin:3.8rem 0}nav li{margin:.55em 0}nav ol ol{font-size:.9em}
pre{background:#f0f5f4;color:#172d39;border-left:.2rem solid #006756;padding:.78rem;margin:.7em 0;font: .84rem/1.47 monospace;overflow-wrap:anywhere;white-space:pre-wrap;word-break:break-word;tab-size:2}
code{font-family:monospace;white-space:pre-wrap}figure{margin:1.4em 0;page-break-inside:avoid}img{max-width:100%;height:auto}
figure img{width:100%;background:white}figcaption,.hint{font-size:.91em;color:#465962}
.tag,.kicker{color:#943c24;font-weight:700;font-size:.87em}.kicker{text-transform:uppercase;letter-spacing:.12em}
.meta{font-size:.92em} .stars{font: .77rem system-ui;color:#006756;white-space:nowrap}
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
    items=[f'<section id="ch{i}"><p class="kicker">F22 · '+('Chapter %02d'%i if i else 'Preface')+'</p><h2>'+esc(p['title'])+'</h2>']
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
        else:items.append('<p'+tag+'>'+cite(esc(s),lambda u,v:'<a href="'+u+'">'+v+'</a>').replace('Proof. ','<strong>Proof.</strong> ',1)+'</p>')
    if web:items.append('<nav class="pager">'+(link(i-1,'','← Previous',True) if i else '')+'<a href="#contents">Contents</a>'+link(i+1,'','Next →',True)+'</nav>')
    return '\n'.join(items)+'</section>'
def bookindex(web):
    t=[f'<section id="ch{len(parts)}"><h2>Study index</h2><h3>Problems and solutions</h3><ol>']
    for a in problems:
        i=a['chapter']
        t.append('<li>'+link(i,'r'+a['id'],a['id']+' · '+a['section'],web)+' · '+link(i,'a'+a['id'],'Solution',web)+'</li>')
    t.append('</ol><h3>Glossary</h3><dl>')
    for term,name,desc in gloss:
        t.append('<dt><strong>'+link(lookup[name],'lean-'+name,term,web)+'</strong></dt><dd>'+esc(desc)+'</dd>')
    t.append('</dl>')
    for heading,ch,topic,pre,columns,body,post in sheets:
        t.append('<h3>'+esc(heading)+'</h3><p>'+link(ch,'','Chapter '+str(ch),web)+' · '+esc(topic)+'</p><p>'+esc(pre)+'</p><table style="width:100%;text-align:right"><thead><tr>'+''.join('<th scope="col">'+e+'</th>' for e in columns)+'</tr></thead><tbody>')
        for row in body:t.append('<tr>'+''.join('<td>'+str(e)+'</td>' for e in row)+'</tr>')
        t.append('</tbody></table><p>'+esc(post)+'</p>')
    for name,group in [('Objects and predicates',definitions),('Theorems and lemmas',theorems)]:
        t.append('<h3>'+name+'</h3><ul class="index">')
        for r in sorted(group,key=lambda r:r['name'].lower()):
            t.append('<li>'+link(r['chapter'],'lean-'+r['name'],r['name'],web)+'</li>')
        t.append('</ul>')
    return ''.join(t)+"""<h3>Edition note</h3><p>Working edition 2, December 2026. The first five chapters extend the earlier study of falling records. Copyright remains with the contributors. Distributed under the repository’s GNU General Public License, version 3. Cite chapter and result number in <a href="https://github.com/AItoBit/math-books/issues">corrections</a>.</p></section>"""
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
head='<p class="kicker">F22 · AItoBit research mathematics</p><h1>'+title+'</h1><p>'+subtitle+'</p><p class="meta">'+edition+'</p>'
doc='''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>F22 · Proof Mining</title><style>'''+css+webcss+'''</style></head><body><header>'''+head+'''</header>
<div class="tools"><a href="#contents">Contents</a><a href="#ch'''+str(len(parts))+'''">Proof index</a><input type="search" id="find" placeholder="Find a term or declaration" aria-label="Search the book"/></div>
<div id="matches" aria-live="polite"></div><nav id="contents"><h2>Contents</h2>'''+contents(True)+'</nav><main>'+''.join(chapter(j,True) for j in range(len(parts)))+bookindex(True)+'</main><script>'+js+'</script></body></html>'
Path('F22.html').write_text(doc)

def xhtml(label,body):
    return ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" lang="en" xml:lang="en"><head><title>'+esc(label)+'</title><link rel="stylesheet" type="text/css" href="style.css"/></head><body>'+body+'</body></html>')
with ZipFile('F22.epub','w') as z:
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
    emit('cover.xhtml','application/xhtml+xml',xhtml(title,'<div><img src="f0.svg" alt="Proof Mining. From existence to computable bounds. F22."/></div>'),read=True)
    emit('toc.xhtml','application/xhtml+xml',xhtml('Contents',head+'<nav epub:type="toc" id="toc"><h2>Contents</h2>'+contents(False)+'</nav>'),'nav',True)
    for j,p in enumerate(parts):emit(f'c{j}.xhtml','application/xhtml+xml',xhtml(p['title'],chapter(j,False)),read=True)
    emit(f'c{len(parts)}.xhtml','application/xhtml+xml',xhtml('Study index',bookindex(False)),read=True)
    put('EPUB/book.opf','''<?xml version="1.0" encoding="utf-8"?>
<package xmlns="http://www.idpf.org/2007/opf" unique-identifier="bookid" version="3.0" xml:lang="en"><metadata xmlns:dc="http://purl.org/dc/elements/1.1/">
<dc:identifier id="bookid">urn:sha256:'''+codehash+'''</dc:identifier><dc:title>Proof Mining</dc:title><dc:creator>AItoBit</dc:creator><dc:language>en</dc:language><dc:subject>Reverse mathematics</dc:subject><dc:rights>GPL version 3</dc:rights><meta property="dcterms:modified">2026-12-28T00:00:00Z</meta></metadata>
<manifest>'''+''.join(manifest)+'</manifest><spine>'+''.join(spine)+'</spine></package>')


if '--preview' in sys.argv:sys.exit(0)
# The result register maps arguments to local declarations and source lines.
if not __debug__:
    raise RuntimeError('Run the publishing checks with assertions enabled.')
sys.path.insert(0, str(BASE.parents[2]/'tools'))
from research_proofs import proof_index
assert proof_index(BASE,write=True)==len(theorems)
with fitz.open('F22.pdf') as doc:
    pagecount=len(doc)
    assert all(p.get_text().strip() for p in doc)
    assert all(0<=t['page']<pagecount for p in doc for t in p.get_links() if t['kind'] in (fitz.LINK_GOTO,fitz.LINK_NAMED))
aux=(out/'F22.aux').read_text()
pages={a:int(b) for a,b in re.findall(r'\\newlabel\{([^}]+)\}\{\{[^}]*\}\{(\d+)\}',aux)}
for entry in definitions+theorems:
    entry['page']=pages['lean-'+entry['name']]
    if 'references' not in entry:
        code=next(s for k,s,l in parts[entry['chapter']]['items'] if l==entry['line'])
        entry['references']=[q['name'] for q in definitions+theorems
            if q['line']<entry['line'] and re.search(r'\b'+q['name']+r'\b',code)]
# Some discussions span several adjacent numbered items.
spans={'6.1': ['UniformWitness', 'NoCounter'], '9.1': ['StableProp'], '9.3': ['scan'], '10.2': ['Nondecreasing', 'Major', 'envelope'], '13.2': ['chain_from_walk'], '14.1': ['Reserve', 'paid'], '15.1': ['Grid'], '17.2': ['lateBound', 'after_time'], '17.3': ['meter_warmup'], '20.1': ['BoundedScale', 'Contracting', 'orbit'], '23.1': ['Codebook', 'CollisionMod'], '27.1': ['Stream', 'AgreeDigits', 'digits'], '28.1': ['bitVal', 'labelOf'], '30.2': ['depth'], '31.1': ['notebook', 'notebook_totals'], '32.1': ['flag', 'failTable']}
scope={}
names={d['name'] for d in definitions+theorems}
for i,r in enumerate(results):
    number=r['id']
    r['page']=pages['r'+number]
    if 'solution' in r:
        r['solution_page']=pages['a'+number]
    stop=results[i+1]['line'] if i+1<len(results) else len(src.splitlines())+1
    nearby=[d for d in definitions+theorems if r['line']<d['line']<stop and d['chapter']==r['chapter']]
    related=spans.get(number,[d['name'] for d in sorted(nearby,key=lambda x:x['line'])])
    assert related and set(related)<=names,(number,set(related)-names)
    r['related_lean']=related
    if number in scope:r['scope']=scope[number]
chapters=[dict(number=j,title=p['title'],page=pages['ch'+str(j)],
               sections=[dict(line=l,title=t,page=pages[anchors[l]]) for k,t,l in p['items'] if k=='section'])
          for j,p in enumerate(parts)]
def save(file,data):
    Path(file).write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
save('results.json',dict(source='F22.lean',sha256=codehash,namespace='F22',
    guide='Lines are one-based. Related names and earlier textual references are reading aids. Consult the Lean statement for exact scope.',
    chapters=chapters,results=results,definitions=definitions,proofs=theorems))
entries=re.findall(r"^'(F22\.[^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",Path('axioms.txt').read_text(),re.M)
assert [k for k,_ in entries]==['F22.'+r['name'] for r in theorems]
save('audit.json',dict(source_sha256=codehash,lean='4.36.0',theorems=len(theorems),
    dependencies={k:sorted(d.split(', ')) if d else [] for k,d in entries}))
save('edition.json',dict(code=stem,title=title,status='draft',language='en',
    pdf_pages=pagecount,target_pdf_pages=350,chapters=len(parts)-1,
    exercises=len(problems),solutions=sum('solution' in p for p in problems),
    named_proofs=len(theorems),calculation_tables=len(sheets),glossary_entries=len(gloss),figures=len(figs),sections=len(sec),objects=len(definitions),numbered_items=len(results),
    formal_coverage='See STATUS.md for the scope of the checked propositions.',
    sha256={name:digest(Path(name).read_bytes()) for name in
            ('F22.lean','F22.pdf','F22.epub','F22.html','axioms.txt','proofs.md','results.json','audit.json','glossary.tsv','check.py','review.py','figures.py','publish.py')}))

