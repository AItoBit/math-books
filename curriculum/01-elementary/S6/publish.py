"""Rebuild S6 from its single Verso source. Run from this directory."""
from pathlib import Path
import hashlib, re, subprocess as sp, sys, os, json, zipfile
import xml.etree.ElementTree as ET
import pymupdf
from jacket import jacket
from reading import ART, practice
from figures import figures
os.chdir(Path(__file__).resolve().parent)
def get(f):
    return Path(f).read_text(encoding="utf-8").strip()
def put(f,s):
    Path(f).write_bytes((s.strip()+'\n').encode())
def digest(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()
src=get('S6.lean')
stages={1:'Decimal places',6:'Calculating',11:'Per hundred',16:'At the garden club'}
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
assert [int(i) for i,t in chaps]==list(range(1,21))
def notebook(items):
    # Give beginning readers a continuous narrative. Keep the live Lean source interleaved.
    chapter=0
    checks=[]
    lessons=[]
    for p in items:
        if m:=re.match(r'^# (\d+)\. ',p):
            chapter=int(m[1])
            checks.append('## Lesson '+m[1]+' · '+p[m.end():])
        if p=='# Subject index':
            lessons.extend(['# Lean 4 notebook']+checks)
        if p.startswith('~~~lean'):
            checks.append(p)
        elif p.startswith('**Lean.**'):
            if not checks[-1].startswith('~~~lean') and checks[-1].startswith('**Lean.**'):
                checks[-1]=checks[-1][:-1]+', '+p[9:].strip()
            else:
                checks.append(p)
            lessons.append('NOTEBOOK '+str(chapter)+' '+p[9:].strip().split(', ')[-1].rstrip('.'))
        else:lessons.append(p)
    return lessons
items=notebook(items)
# Route a question to the actual code block containing its final check.
def target_blocks():
    targets={}
    ch=0
    for i,p in enumerate(items):
        if p.startswith('## Lesson '):ch=p.split()[2]
        if p.startswith('~~~lean'):
            for nm in re.findall(r'^theorem (\w+)',p,re.M):
                key=(ch,nm)
                assert key not in targets
                targets[key]='check-'+str(i)
    return targets
def web():
    out=[]
    j=n=0
    idx=False
    targets=target_blocks()
    for i,p in enumerate(items):
        if p.startswith('~~~lean') and 'check-'+str(i) in targets.values():
            p=p.replace('~~~lean','~~~{.lean #check-'+str(i)+'}',1)
        if p=='# Subject index':idx=True
        if idx and ' · ' in p:
            a,b=p.split(' · ')
            p=a+' · '+', '.join('['+x+'](#s'+x.replace('.','-')+')' for x in b.split(', '))
        if p.startswith('NOTEBOOK '):
            _,k,nm=p.split(' ')
            p='[Check '+chr(96)+nm+chr(96)+' in the notebook](#'+targets[k,nm]+')'
        if p.startswith('## Lesson '):
            p+=' {#proof-'+p.split()[2]+'}'
        elif p.startswith('## ') and j:
            n+=1
            p+=f' {{#s{j}-{n}}}'
        if p.startswith('# '):
            m=re.match(r'^# (\d+)\. ',p)
            if m:j=int(m[1]);n=0;p+=f' {{#r{m[1]}}}'
        if p.startswith('[A-') or p.startswith('[B-') or p.startswith('[C-') or p.startswith('[D-') or p.startswith('[E-') or p.startswith('[F-') or p.startswith('[G-'):
            p=re.sub(r'^\[([A-G]-\w+)\] (.*) \[Source\]\((.+)\)$',r'**[\1]** \2 [Source](\3)',p)
        if p.startswith('**Lean.**'):
            p='**Lean.** '+', '.join(chr(96)+x+chr(96) for x in p[9:].strip().rstrip('.').split(', '))+'.'
        if m:=re.match(r'^\*\*Figure (\d+)\. (.*)\.\*\*$',p):
            p=p+'\n\n!['+ART[int(m[1])-1]+'](fig'+m[1]+'.png){width=95%}'
        out.append(p)
    docfile='\n\n'.join(out)
    put('reader.md',docfile)
    common=['pandoc','reader.md','-f','markdown-raw_tex-smart-implicit_figures','--mathml','--toc','--toc-depth=1','--syntax-highlighting=none','--metadata','title=Decimals and Percent','--metadata','subtitle=A season at the garden club','--metadata','author=AItoBit Mathematics Series','--metadata','lang=en','--metadata','identifier=urn:uuid:16861f98-18d7-4976-8541-5a982b78db44','--css','reader.css']
    sp.run(common+['--standalone','--embed-resources','-o','S6.html'],check=True)
    page=practice(get('S6.html'))
    pos=page.index('<h2 id="s18-3"')
    page=page[:pos]+get('tank.html')+'\n'+page[pos:]
    put('S6.html','\n'.join(line.rstrip() for line in page.splitlines()))
    sp.run(common+['--epub-cover-image=jacket.png','--split-level=1','-o','S6.epub'],check=True)
    # Pandoc may leave fragments on links to code blocks after splitting by
    # chapter. Resolve those links against their actual XHTML spine item.
    import posixpath
    with zipfile.ZipFile('S6.epub') as z:
        entries=[(i,z.read(i)) for i in z.infolist()]
    location={}
    for info,data in entries:
        if info.filename.endswith('.xhtml'):
            for key in re.findall(rb' id="(check-\d+)"',data):
                assert key not in location
                location[key]=info.filename
    assert set(location)=={v.encode() for v in targets.values()}
    with zipfile.ZipFile('S6.epub','w') as z:
        for info,data in entries:
            if info.filename.endswith('.xhtml'):
                def fix(m):
                    path=posixpath.relpath(location[m[1]],posixpath.dirname(info.filename))
                    return b'href="'+path.encode()+b'#'+m[1]+b'"'
                data=re.sub(rb'href="#(check-\d+)"',fix,data)
            z.writestr(info,data)
    with zipfile.ZipFile('S6.epub') as z:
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
            t=re.sub(r'\[([A-G]-\w+)([,\]])',r'\\hyperlink{ref\1}{[\1}\2',t)
        elif t.startswith('$$'): t=r'\eqfit{'+t[2:-2]+'}'
        elif t.startswith('$'):t=t.replace(r'\frac',r'\dfrac')
        tokens[i]=t
    return ''.join(tokens)
def listing(p,lesson):
    sym=dict(zip('·⟨⟩∀←↔×≤∧∃→',r'\cdot \langle \rangle \forall \leftarrow \leftrightarrow \times \le \land \exists \to'.split()))
    sym.update(dict(zip('≠∈∉≥⊆∑ℕℚ∪∨∘¬∣∅⊤⊥⟶∩₂₁₀↦λΣΔαβγδ→',r'\ne \in \notin \ge \subseteq \sum \mathbb{N} \mathbb{Q} \cup \vee \circ \neg \mid \emptyset \top \bot \longrightarrow \cap {}_2 {}_1 {}_0 \mapsto \lambda \Sigma \Delta \alpha \beta \gamma \delta \to'.split())))
    sym.update({'⁻':r'{}^{-}','¹':r'{}^{1}','⊢':r'\vdash','▸':r'\blacktriangleright','₃':r'{}_3','ℝ':r'\mathbb{R}','≃':r'\simeq','₊':r'{}_+','∥':r'\Vert','≡':r'\equiv'})
    sym.update({'₄':r'{}_4','₅':r'{}_5','₆':r'{}_6','₇':r'{}_7','₈':r'{}_8','₉':r'{}_9','ε':r'\epsilon','σ':r'\sigma','τ':r'\tau','⊕':r'\oplus','⊗':r'\otimes','⊂':r'\subset','≈':r'\approx','∏':r'\prod','≍':r'\asymp','⦃':r'\{','⦄':r'\}'})
    sym.update({'ℤ':r'\mathbb{Z}', '∣':r'\mid','÷':r'\div','⊕':r'\oplus','₁':r'{}_1','₂':r'{}_2','₃':r'{}_3','ᵢ':r'{}_i','₀':r'{}_0','⟷':r'\longleftrightarrow','∸':r'\dotminus','≡':r'\equiv','∃':r'\exists','▸':r'\blacktriangleright'})
    def enc(c):
        if c==chr(92):return r'\textbackslash{}'
        if c=='~':return r'\textasciitilde{}'

        if c in sym:return r'\makebox[.52em]{\ensuremath{'+sym[c]+'}}'
        if c==' ':return r'\ '
        if c in '#{}&%_$':return '\\'+c
        if c=='^':return r'\textasciicircum{}'
        return c
    lines=p.splitlines()[1:-1]
    units='\n'.join(lines).split('\n\n')
    if len(units)>1 and units[-1].startswith('end S6.'):
        units[-2:]=['\n\n'.join(units[-2:])]
    if len(units)>1 and units[-1]=='end':
        n=3 if len(units)>=3 and len(('\n'.join(units[-3:])).splitlines())<=20 else 2
        units[-n:]=['\n\n'.join(units[-n:])]
    result=[]
    def blocks():
        for part in units:
            lines=part.splitlines()
            while len(lines)>24:
                k=min(22,(len(lines)+1)//2)
                k=min(range(k-4,k+3),key=lambda j:(len(lines[j])-len(lines[j].lstrip()),abs(k-j)))
                yield '\n'.join(lines[:k])
                lines=lines[k:]
            yield '\n'.join(lines)
    for unit in blocks():
        def tag(line):
            m=re.match(r'^theorem (\w+)',line)
            return r'\phantomsection\label{decl'+lesson+'-'+m[1]+'}' if m else ''
        txt=''.join(r'\hbox{'+tag(l)+r'\adjustbox{max width=\linewidth}{'+''.join(map(enc,l))+r'\strut}}'+'\n' for l in unit.splitlines())
        result.append(r'\smallskip\noindent\begin{minipage}{\linewidth}\ttfamily\fontsize{9.35}{12.6}\selectfont'+'\n'+txt+r'\end{minipage}\par')
    return '\n'.join(result)
def print_order():
    # Let a child attempt the whole exercise set before turning to the solutions.
    answers,solving=[],False
    for p in items:
        if p.startswith('# ') and answers:
            assert len([a for a in answers if a.startswith('**Solution ')])==4
            yield 'SOLUTIONS'
            yield from answers
            answers,solving=[],False
        if p.startswith('**Exercise '):
            solving=False
        if p.startswith('**Solution '):
            solving=True
        if solving:answers.append(p)
        else:yield p

def typeset():
    out=[r'\thispagestyle{empty}\noindent\raisebox{0pt}[0pt][0pt]{\makebox[0pt][l]{\hspace*{-17mm}\raisebox{-\dimexpr\paperheight-19mm-\topskip\relax}{\includegraphics[width=\paperwidth,height=\paperheight]{jacket.pdf}}}}\clearpage',r'{\linespread{1.105}\small\setlength{\parskip}{0pt}\tableofcontents}']
    j=n=0
    for p in print_order():
        if p=='SOLUTIONS':
            out.append(r'\clearpage\section*{Solutions for Chapter '+str(j)+'}')
            continue
        if p=='# Subject index':
            out.append(r'\unit{Subject index}Each page number links to the opening of the relevant section. See the detailed contents for section titles.\par\medskip')
            out.append(r'\begingroup\setlength{\parskip}{1pt}\linespread{1.0}\fontsize{9.6}{11.95}\selectfont')
            for line in items[items.index(p)+2:]:
                a,b=line.split(' · ')
                out.append(latex(a)+r'\nobreak\dotfill '+', '.join(r'\pageref{s'+x+'}' for x in b.split(', '))+r'\par')
            out.append(r'\endgroup')
            break
        if p.startswith('NOTEBOOK '):
            _,k,nm=p.split(' ')
            out.append(r'\nopagebreak[4]{\small\color{rust}Notebook, p. \pageref{decl'+k+'-'+nm+r'}\quad '+latex(nm)+r'\par}')
        elif p.startswith('## Lesson '):
            lesson=p.split()[2]
            out.append(('' if p.startswith('## Lesson 1 ·') else r'\needspace{12\baselineskip}')+r'\section{'+latex(p[3:])+r'}\label{nb'+p.split()[2]+r'}')
        elif p.startswith('~~~lean'): out.append(listing(p,lesson))
        elif p.startswith('**Lean.**'):
            labels=p[9:].strip().rstrip('.').split(', ')
            keys=', '.join(latex(t) for t in labels)
            out.append(r'\needspace{6\baselineskip}{\raggedright\color{rust}\sffamily\footnotesize\textbf{LEAN}\hspace{.7em}'+keys+r'\par}')
        elif m:=re.match(r'^\*\*Figure (\d+)\. (.*)\.\*\*$',p):
            k=m[1]
            out.append(r'\needspace{14\baselineskip}\medskip\par{\sffamily\bfseries\color{rust}\small FIGURE '+k+r'}\par{\raggedright\sffamily\bfseries\large\color{pine}'+m[2]+r'\par}\begin{center}\includegraphics[width=.99\linewidth]{fig'+k+r'.pdf}\end{center}')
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
            reserve='' if out[-1].startswith(r'\chapter{') else r'\needspace{6\baselineskip}'
            out.append(reserve+r'\section{'+latex(p[3:])+r'}\label{s'+str(j)+'.'+str(n)+'}')
        elif m:=re.match(r'^\[([A-G]-\w+)\] (.*) \[Source\]\((.+)\)$',p):
            out.append(r'\needspace{4\baselineskip}\hypertarget{ref'+m[1]+r'}{}\href{'+m[3]+r'}{\textbf{['+m[1]+']}} '+latex(m[2]))
        else:
            text=latex(p)
            if re.match(r'^\*\*(Exercise|Solution) \d+\.4\.',p):text=r'\needspace{8\baselineskip}'+text
            elif p.startswith('**Exercise '):text=r'\needspace{6\baselineskip}'+text
            elif p.startswith('**'):text=r'\needspace{3\baselineskip}'+text
            out.append(text)

    put('body.tex','\n\n'.join(out))
    with open('typeset.log','wb') as log:
        sp.run(['tectonic','--keep-logs','--keep-intermediates','layout.tex'],stdout=log,stderr=sp.STDOUT,check=True)
    with pymupdf.open('layout.pdf') as d:
        print('Pages',len(d))
        print([x for x in d.get_toc() if x[0]==1][-8:])
        Path('S6.pdf').write_bytes(Path('layout.pdf').read_bytes())
if __name__=='__main__':
    if 'cover' in sys.argv or not Path('jacket.pdf').exists():jacket()
    figures()
    if 'web' in sys.argv:web()
    if 'print' in sys.argv:typeset()
