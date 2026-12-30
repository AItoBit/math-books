"""Rebuild P15 from its single Verso source. Run from this directory."""
from pathlib import Path
import hashlib, re, subprocess as sp, sys, os, json, zipfile
import xml.etree.ElementTree as ET
import pymupdf
from jacket import jacket
from figures import figures
os.chdir(Path(__file__).resolve().parent)
def get(f):
    return Path(f).read_text(encoding="utf-8").strip()
def put(f,s):
    Path(f).write_bytes((s.strip()+'\n').encode())
def digest(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()
src=get('P15.lean')
stages={1:'Statistical limits',9:'Sparse regression',17:'Matrix models',25:'Inference',33:'Lean proofs'}
def doc(s):
    def chunk(m):
        if m[1]:
            return '$$'+m[1]+'$$'
        if m[2]:
            return '$'+m[2]+'$'
        return re.sub(r'\\([\[\]_@{}|])',r'\1',m[0])
    s=re.sub(r'\$\$\x60([^\x60]+)\x60|\$\x60([^\x60]+)\x60|[^$]+',chunk,s)
    s=re.sub(r'^\*([^\n*]+)\*',r'**\1**',s,flags=re.M)
    return re.sub(r'(?<!\n)\n(?!\n)',' ',s.strip())
def elements():
    fields=re.split(r'/-!(.*?)-/',src,flags=re.S)
    for i,b in enumerate(fields):
        if i%2:
            for p in re.split(r'\n\s*\n',b.strip()):
                yield doc(p)
        elif i and b.strip():
            yield '~~~lean\n'+b.strip()+'\n~~~'
items=list(elements())
items=items[items.index('# Preface'):]
chaps=re.findall(r'^# (\d+)\. (.*)$',src,re.M)
assert [int(i) for i,t in chaps]==list(range(1,40))
def web():
    out=[]
    j=n=0
    idx=False
    for p in items:
        if p=='# Subject index':idx=True
        if idx and ' · ' in p:
            a,b=p.split(' · ')
            p=a+' · '+', '.join('['+x+'](#s'+x.replace('.','-')+')' for x in b.split(', '))
        if p.startswith('## ') and j:
            n+=1
            p+=f' {{#s{j}-{n}}}'
        if p.startswith('# '):
            m=re.match(r'^# (\d+)\. ',p)
            if m:j=int(m[1]);n=0;p+=f' {{#r{m[1]}}}'
        if p.startswith('[A-') or p.startswith('[B-') or p.startswith('[C-') or p.startswith('[D-'):
            p=re.sub(r'^\[([A-D]-\w+)\] (.*) \[Source\]\((.+)\)$',r'**[\1]** \2 [Source](\3)',p)
        if m:=re.match(r'^\*\*Figure (\d+)\. (.*)\.\*\*$',p):
            p=p+'\n\n!['+m[2]+'](fig'+m[1]+'.png){width=95%}'
        out.append(p)
    docfile='\n\n'.join(out)
    put('reader.md',docfile)
    common=['pandoc','reader.md','-f','markdown-raw_tex-smart-implicit_figures','--mathml','--toc','--toc-depth=1','--syntax-highlighting=none','--metadata','title=High-Dimensional Statistics','--metadata','subtitle=Estimation, selection and uncertainty','--metadata','author=AItoBit Mathematics Series','--metadata','lang=en','--metadata','identifier=urn:uuid:68b11854-f157-411c-b9f6-b424fc24842d','--css','reader.css']
    sp.run(common+['--standalone','--embed-resources','-o','P15.html'],check=True)
    put('P15.html','\n'.join(line.rstrip() for line in get('P15.html').splitlines()))
    sp.run(common+['--epub-cover-image=jacket.png','--split-level=1','-o','P15.epub'],check=True)
    with zipfile.ZipFile('P15.epub') as z:
        assert z.testzip() is None and z.read('mimetype')==b'application/epub+zip'
        for n in z.namelist():
            if n.endswith(('.xhtml','.opf','.ncx','.xml')): ET.fromstring(z.read(n))
def latex(p):
    tokens=re.split(r'(\$\$[^$]+\$\$|\$[^$]+\$)',p)
    for i,t in enumerate(tokens):
        if not i%2:
            t=t.replace('--check',r'\texttt{-{}-check}')
            t=re.sub(r'([&#_%])',r'\\\1',t).replace('~',r'\textasciitilde{}')
            t=re.sub(r'\*\*(.*?)\*\*',r'\\lbl{\1}',t)
            t=re.sub(r'\*([^*]+?)\*',r'\\emph{\1}',t)
            t=t.replace('→',r'$\to$').replace('↔',r'$\leftrightarrow$').replace('ℓ',r'$\ell$')
            t=re.sub(r'\[([A-D]-\w+)([,\]])',r'\\hyperlink{ref\1}{[\1}\2',t)
        elif t.startswith('$$'): t=r'\eqfit{'+t[2:-2]+'}'
        tokens[i]=t
    return ''.join(tokens)
def listing(p):
    sym=dict(zip('·⟨⟩∀←↔×≤∧∃→',r'\cdot \langle \rangle \forall \leftarrow \leftrightarrow \times \le \land \exists \to'.split()))
    sym.update(dict(zip('≠∈∉≥⊆∑ℕℚ∪∨∘¬∣∅⊤⊥⟶∩₂₁₀↦λΣΔαβγδ→',r'\ne \in \notin \ge \subseteq \sum \mathbb{N} \mathbb{Q} \cup \vee \circ \neg \mid \emptyset \top \bot \longrightarrow \cap {}_2 {}_1 {}_0 \mapsto \lambda \Sigma \Delta \alpha \beta \gamma \delta \to'.split())))
    def enc(c):
        if c in sym:return r'\makebox[.52em]{\ensuremath{'+sym[c]+'}}'
        if c==' ':return r'\ '
        if c in '#{}&%_$':return '\\'+c
        if c=='^':return r'\textasciicircum{}'
        return c
    lines=p.splitlines()[1:-1]
    units='\n'.join(lines).split('\n\n')
    if len(units)>1 and units[-1].startswith('end P15.'):
        units[-2:]=['\n\n'.join(units[-2:])]
    result=[]
    for unit in units:
        txt=''.join(r'\hbox{'+''.join(map(enc,l))+r'\strut}'+'\n' for l in unit.splitlines())
        result.append(r'\smallskip\noindent\begin{minipage}{\linewidth}\ttfamily\fontsize{8.3}{10.45}\selectfont'+'\n'+txt+r'\end{minipage}\par')
    return '\n'.join(result)
def typeset():
    out=[r'\thispagestyle{empty}\noindent\raisebox{0pt}[0pt][0pt]{\makebox[0pt][l]{\hspace*{-17mm}\raisebox{-\dimexpr\paperheight-19mm-\topskip\relax}{\includegraphics[width=\paperwidth,height=\paperheight]{jacket.pdf}}}}\clearpage',r'{\small\setlength{\parskip}{0pt}\tableofcontents}']
    j=n=0
    for p in items:
        if p=='# Subject index':
            out.append(r'\unit{Subject index}Each page number links to the opening of the relevant section. See the detailed contents for section titles.\par\medskip')
            out.append(r'\begingroup\setlength{\parskip}{1pt}\linespread{1.0}\fontsize{9.6}{11.7}\selectfont')
            for line in items[items.index(p)+2:]:
                a,b=line.split(' · ')
                out.append(latex(a)+r'\nobreak\dotfill '+', '.join(r'\pageref{s'+x+'}' for x in b.split(', '))+r'\par')
            out.append(r'\endgroup')
            break
        if p.startswith('~~~lean'): out.append(listing(p))
        elif m:=re.match(r'^\*\*Figure (\d+)\. (.*)\.\*\*$',p):
            k=m[1]
            out.append(r'\needspace{15\baselineskip}\medskip\par{\sffamily\bfseries\color{rust}\small FIGURE '+k+r'}\par{\raggedright\sffamily\bfseries\large\color{pine}'+m[2]+r'\par}\begin{center}\includegraphics[width=.99\linewidth]{fig'+k+r'.pdf}\end{center}')
        elif p.startswith('# '):
            m=re.match(r'^# (\d+)\. (.+)',p)
            if m:
                j=int(m[1]);n=0
                if j in stages:
                    out.append(r'\renewcommand{\partlabel}{'+stages[j]+'}')
                out.append(r'\chapter{'+latex(m[2])+r'}\label{c'+str(j)+'}')
            else:out.append(r'\unit{'+latex(p[2:])+'}')
        elif p.startswith('## '):
            n+=1
            out.append(r'\section{'+latex(p[3:])+r'}\label{s'+str(j)+'.'+str(n)+'}')
        elif m:=re.match(r'^\[([A-D]-\w+)\] (.*) \[Source\]\((.+)\)$',p):
            out.append(r'\needspace{4\baselineskip}\hypertarget{ref'+m[1]+r'}{}\href{'+m[3]+r'}{\textbf{['+m[1]+']}} '+latex(m[2]))
        else:
            text=latex(p)
            if p.startswith('**'):text=r'\needspace{3\baselineskip}'+text
            out.append(text)

    put('body.tex','\n\n'.join(out))
    with open('typeset.log','wb') as log:
        sp.run(['tectonic','--keep-logs','--keep-intermediates','layout.tex'],stdout=log,stderr=sp.STDOUT,check=True)
    with pymupdf.open('layout.pdf') as d:
        print('Pages',len(d))
        print([x for x in d.get_toc() if x[0]==1][-8:])
        Path('P15.pdf').write_bytes(Path('layout.pdf').read_bytes())
if __name__=='__main__':
    if 'cover' in sys.argv or not Path('jacket.pdf').exists():jacket()
    figures()
    if 'web' in sys.argv:web()
    if 'print' in sys.argv:typeset()
