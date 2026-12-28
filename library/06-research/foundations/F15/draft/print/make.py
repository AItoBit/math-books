"""Typeset the reading guide and each solution from the actual Lean file."""
from pathlib import Path
import re
from subprocess import run
def put(path,s):
    Path(path).write_text(s,encoding='utf8')
def read(path):
    return Path(path).read_text(encoding='utf8')
def check():
    source=read("History.lean")
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',source)
    names=re.findall(r'^theorem (\w+)',source,re.M)
    assert len(set(names))==len(names)==34
    q=''.join('\n#print axioms History.'+n for n in names)
    r=run(['lean','-DwarningAsError=true','--stdin'],input=source+q+'\n',capture_output=True,text=True)
    if r.returncode: raise SystemExit(r.stdout+r.stderr)
    assert all("'History."+n+"'" in r.stdout for n in names)
    assert 'sorryAx' not in r.stdout
    for ax in re.findall(r'depends on axioms: \[([^\]]*)\]',r.stdout):
        assert set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'},ax
    put('axioms.txt',run(['lean','--version'],capture_output=True,text=True).stdout+r.stdout)
def prepare():
    groups=read('labs.txt').strip().split('\n---\n')
    readings=re.findall(r'\\reading\{\d+\}\{(.*?)\}\{(.*?)\}\{(.*?)\}',read('readings.tex'))
    code=read('History.lean').split('\nend History')[0].splitlines()
    begin=[j for j,t in enumerate(code) if re.fullmatch(r'-- \d\d',t)]+[len(code)]
    assert len(groups)==len(readings)==len(begin)-1==33
    notes=[]; body=[]; toc=[]
    for i,(g,(r,a,key)) in enumerate(zip(groups,readings),1):
        title,note,question,answer,more=g.splitlines()
        lo,hi=begin[i-1]+2,begin[i]
        # Trim only blank separators. The last region ends at the proof itself.
        while hi>=lo and not code[hi-1].strip():
            hi-=1
        assert code[lo-2]=='-- %02d'%i and code[hi-1]
        label='lab%02d'%i
        if i in (1,6,25,30):toc.append(r'\minor{'+a+'}')
        if i==18:toc.append(r'\clearpage\kicker{CONTENTS\qquad / \qquad 2 OF 2}\bighead{Readings and laboratories}\minor{David Eugene Smith, continued}')
        toc.append(r'\rowitem{%02d}{%s}{%s}{%s}{%s}'%(i,r,title,key,label))
        notes.append(r'\notefor{%d}{%s \hyperref[%s]{\textbf{Lab %02d} on p.~\pageref*{%s}}.}'%(i,note,label,i,label))
        body.append(r'''\clearpage\def\who{Lean 4}\def\wherein{Laboratory %02d}
\pdfbookmark[1]{Lab %02d. %s}{%s}\phantomsection\label{%s}
\kicker{LAB %02d\qquad / \qquad\hyperref[%s]{READING ON P.~\pageref*{%s}}}
\bighead{%s}
\noindent %s
\minor{Solution}
%s
\minor{History.lean\quad / \quad lines %d--%d}
\VerbatimInput[firstline=%d,lastline=%d,fontsize=\normalsize,baselinestretch=0.96,formatcom=\color{ink}]{History.lean}
\minor{What follows}
%s'''%(i,i,title,label,label,i,key,key,title,question,answer,lo,hi,lo,hi,more))
    put('notes.tex','\n'.join(notes)+'\n')
    put('contents.tex','\n'.join(toc)+'\n')
    put('solutions.tex','\n'.join(body)+'\n')
if __name__=='__main__':
    check()
    prepare()
