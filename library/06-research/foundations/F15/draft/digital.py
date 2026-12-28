"""Create the F15 reading EPUB and a checked, annotated Lean 4 laboratory sequence."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import hashlib,re,json,zipfile,sys,html
from lxml import etree as ET
root=Path(__file__).resolve().parent
P=root/'print' if (root/'print').exists() else root
src=(root/'proofs'/'History.lean' if root!=P else root/'History.lean').read_text()
def read(name):return (P/name).read_text()
def plain(text):
    text=re.sub(r'\\emph\{(.*?)\}',r'\1',text)
    text=text.replace(r'\sqrt{2}','√2').replace('T_0','T₀').replace('^{n+1}','ⁿ⁺¹').replace('^{-1}','⁻¹')
    for k,v in [(r'\cdots','⋯'),(r'\cdot','·'),(r'\pm','±'),(r'\sqrt','√'),(r'\le','≤'),(r'\ne','≠'),('^2','²'),('^3','³'),('^n','ⁿ'),('_n','ₙ'),('$','')]:
        text=text.replace(k,v)
    return re.sub(r'[\w()+-]*[_^{}][\w()+^{}-]*',lambda m:chr(96)+m[0]+chr(96),text)
def clean(s):
    s=re.sub(r'\\vadjust\{.*?\{(\d+a)\.pdf\}.*?\}\s*\n',r'\n\n\\includegraphics{\1.png}\n\n',s)
    s=re.sub(r'\\begin\{center\}\s*\\footnotesize.*?\\end\{center\}',r"""\\begin{quote}“Nature and Nature's laws lay hid in night,\\\\
God said, ‘Let Newton be,’ and all was light.”\\end{quote}""",s,flags=re.S)
    s=re.sub(r'\\begin\{center\}\s*\\begin\{minipage\}.*?\\end\{center\}',r"""\\begin{quote}\\textit{The Bernoulli family, transcribed from the diagram.} The sons of Nicolaus were Jacob (1654–1705), Nicolaus and Johann (1667–1748). The second Nicolaus had a son Nicolaus (1687–1759). Johann's sons were Nicolaus (1695–1726), Daniel (1700–1782) and Johann (1710–1790). The last Johann's sons were Daniel, Johann (1744–1807) and Jacob (1758–1789).\\end{quote}""",s,flags=re.S)
    s=re.sub(r'\\resizebox\{0.96\\linewidth\}\{!\}\{\$(.*?)\$\}',r'\1',s)
    s=re.sub(r'\\Fstr(?:\[\d+pt\])?', '',s)
    s=re.sub(r'\\Reference(?:\[.*?\])?\{(\d+)\}',r'\\textsuperscript{[\1]}',s)
    s=re.sub(r'\\BookRef\{(\d+)\}',r'\\textbf{[\1]} ',s)
    s=re.sub(r'\\(?:Ger|Fre|Lat|Ita)(?=\{)', '',s)
    s=re.sub(r'\\(?:DPtypo|Change)\{[^{}]*\}\{([^{}]*)\}',r'\1',s)
    s=s.replace(r'\ednote{',r'\footnote{\textbf{Editorial note.} ').replace(r'\minor{',r'\subsection{')
    s=s.replace(r'\omn',r'\mathrm{omn.}').replace(r'\ie ', 'i.e. ').replace(r'\dotsb',r'\dots').replace(r'\dotsm',r'\dots')
    s=s.replace(r'\begin{alignedat}{4}',r'\begin{aligned}').replace(r'\end{alignedat}',r'\end{aligned}')
    s=s.replace(r'\intertext{But $y = \mathrm{omn.} l$; hence}',r'\end{align*} But $y = \mathrm{omn.} l$, hence \begin{align*}')
    s=s.replace(r'\mathstrut','').replace(r'\hbox{',r'\mathrm{').replace(r'\ie~','i.e. ')
    s=re.sub(r'\\smash(?:\[[tb]\])?','',s)
    s=re.sub(r'\\DPnote\{[^{}]*\}','',s)
    s=re.sub(r'\\partial([xyz])',r'\\partial \1',s)
    s=s.replace(r'\text{(\textit{omn.}\ meaning \textit{omnia}, all)}',r'\text{(omn. meaning omnia, all)}')
    s=re.sub(r'\\\[\s*6\\,\\textit\{a\\,cc.+?\\\]',r'\\begin{quote}6 a cc d æ, 13 e ff, 7 i, 3 l, 9 n, 4 o, 4 q rr, 4 s, 9 t, 12 v x.\\end{quote}',s,flags=re.S)
    return s
labs=read('labs.txt').strip().split('\n---\n')
bib=re.findall(r'\\reading\{\d+\}\{(.*?)\}\{(.*?)\}\{(.*?)\}',read('readings.tex'))
proofs=re.split(r'(?m)^-- \d\d\n',src.split('\nend History')[0])[1:]
assert len(labs)==len(bib)==len(proofs)==33
guide=read('front.tex')
lead=guide.split(r'\bighead{What counted as modern?}')[1].split(r'\clearpage')[0].split(' Each green page reference')[0]
credits=guide.split(r'\bighead{Whose words are these?}')[1].split(r'\clearpage')[0]
credits=credits.replace('The green questions are editorial.','The reading prompts, solutions and essays are editorial.').replace('Each running head gives the author.','Each reading identifies its author.').replace(r"lead to the author's \hyperref[refs]{reference list on page \pageref*{refs}}", "refer to the author's numbered bibliography at the end of this edition")
book=[r'\documentclass{book}',r'\begin{document}',r'\chapter{What counted as modern?}',lead,r'\section{Whose words are these?}',credits,r'''\section{Reading mathematics in Lean}
Each reading is followed by its question, a worked solution and a checked reconstruction. Read the chapter on its own first. Come back to the code after you have located the exact step the calculation is intended to test. To run the proofs together, use the complete History.lean file in the accompanying repository. Laboratory 8 uses the result of Laboratory 7. The original historical citations retain their printed numbers.''']
lean=['''import Std

set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# History of Modern Mathematics

## How to read a proof from the past

A zero in the denominator of a seventeenth-century argument and a zero in a modern identity can look exactly alike. One may stand for a quantity about to disappear and the other for a value already substituted. The difference is the subject of the second laboratory. Begin with the author's question and follow it through a small calculation. Only then compare the calculation with the formal statement.

This companion contains thirty-three solved laboratories. The sourcebook pairs each with the historical reading named at its beginning. Cajori follows people and problems, Smith organizes subjects, Poincaré examines mathematical invention and Hilbert sets questions for the coming century. The mathematics here tests specific modern reconstructions. Establishing priority and dating a discovery require historical evidence.

An integer may be positive, negative or zero. A natural number starts at zero. The symbol ↔ asks for both implications. Lean's word theorem introduces a proposition with its proof. The word by starts a sequence of proof steps. The tactic intro takes an assumption, rw replaces equals by equals and rfl checks whether both sides reduce to the same expression. The procedures grind and omega construct proof terms for the kernel to check.
-/

namespace History
''']
for i,(lab,(name,author,key),proof) in enumerate(zip(labs,bib,proofs),1):
    title,prompt,q,a,more=lab.splitlines()
    book.extend([r'\chapter{'+str(i)+'. '+name+'}',r'\textbf{'+author+'}',r'\textit{Reading question.} '+prompt,read(key+'.tex'),r'\section{Laboratory '+str(i)+'. '+title+'}',q,r'\subsection{Solution}',a,r'\subsection{Lean 4}',r'\begin{verbatim}'+'\n'+proof.strip()+'\n'+r'\end{verbatim}',r'\subsection{What follows}',more])
    lean.append('/-!\n## '+str(i)+'. '+title+'\n\n'+author+' · '+name+'\n\n'+plain(prompt)+'\n\n**Problem.** '+plain(q)+'\n\n**Solution.** '+plain(a)+'\n-/\n\n'+proof.strip()+'\n\n/-!\n**What follows.** '+plain(more)+'\n-/\n')
lean.append('end History\n')
out=root/'HistoryVerso.lean'
out.write_text('\n'.join(lean))
names=re.findall(r'^theorem (\w+)',src,re.M)
assert len(names)==34
probe=out.read_text()+'\n'.join('#print axioms History.'+n for n in names)+'\n'
a=run(['lean','-Ddoc.verso=true','-DwarningAsError=true','--stdin'],input=probe,text=True,capture_output=True)
if a.returncode:sys.exit(a.stdout[:2200]+a.stderr[:500])
assert all("'History."+n+"'" in a.stdout for n in names)
assert 'sorryAx' not in a.stdout
print('Verso checked',len(names),'theorems')
essays=read('essays.tex')
for k,title,body in re.findall(r'\\essay\{(\d+)\}\{(.*?)\}(.*?)(?=\\essay\{|\Z)',essays,re.S):
    book.extend([r'\chapter{Essay '+k+'. '+title+'}',body.replace(r'\phantomsection\label{essays}','')])
book.extend([r"\chapter{Cajori's references}",'The raised numbers in the opening five readings correspond to these entries. An asterisk marks a history Cajori used extensively.',read('references.tex')])
notes=read('sources.tex').split(r'\bighead{How the readings were made}')[1].replace('on page 5','at the beginning of this edition')
notes=notes.split(r'\clearpage')[0]+r'\section{Following the arguments}'+notes.split(r'\bighead{Following the arguments}')[1]
book.extend([r'\chapter{Source notes}',notes,r'\end{document}'])
with TemporaryDirectory() as temp:
    d=Path(temp)
    for fig in ['212a','224a']:
        run(['pdftoppm','-r','210','-singlefile','-png',str(P/(fig+'.pdf')),str(d/fig)],check=True)
    (d/'text.tex').write_text(clean('\n\n'.join(book)))
    (d/'style.css').write_text('body{font-family:serif;line-height:1.57;margin:5%}h1,h2,h3{line-height:1.2;break-after:avoid}h2,h3{color:#00675e;font-family:sans-serif}h2{font-size:1.3em}h3{font-size:1.1em}pre{font-size:.79em;white-space:pre-wrap;overflow-wrap:anywhere;padding:1em;background:#edf5f3;color:#142e41}img{max-width:90%;display:block;margin:1em auto}a{color:#00675e}math[display=block]{overflow:auto;max-width:100%}')
    run(['pandoc','text.tex','-f','latex','-t','epub3','--mathml','--toc','--toc-depth=2','--css=style.css','-M','title=History of Modern Mathematics','-M','author=Math Books','-M','lang=en','-M','date=2026-12-28','-o',str(root/'F15.epub')],cwd=d,check=True)
with zipfile.ZipFile(root/'F15.epub') as z:
    assert z.testzip() is None
    parts=[ET.fromstring(z.read(n)) for n in z.namelist() if n.endswith('.xhtml')]
    text=' '.join(' '.join(p.itertext()) for p in parts)
    assert all('theorem '+n in text for n in names)
    from posixpath import dirname,normpath,join
    from urllib.parse import unquote
    xmlfiles={k:ET.fromstring(z.read(k)) for k in z.namelist() if k.endswith(('.xhtml','.xml','.opf','.ncx'))}
    ids={k:set(t.xpath('//@id')) for k,t in xmlfiles.items()}
    for k,t in xmlfiles.items():
        for url in t.xpath('//@href|//@src'):
            if url.startswith(('http:','https:','mailto:')):continue
            file,_,anchor=unquote(url).partition('#')
            target=normpath(join(dirname(k),file)) if file else k
            assert target in z.namelist(),(k,url)
            if anchor:assert anchor in ids[target],(k,url,anchor)
    codes=[''.join(node.itertext()).strip() for doc in parts for node in doc.xpath('//*[local-name()="pre"]')]
    assert len(codes)==33
    for n,(c,p) in enumerate(zip(codes,proofs),1):assert c==p.strip(),(n,c,p)
    assert len([x for x in z.namelist() if x.endswith('.png')])==2
    print('EPUB',len(parts),'documents,',len(text.split()),'words,',text.count('theorem '),'theorem occurrences')
