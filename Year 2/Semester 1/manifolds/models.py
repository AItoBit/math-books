"""Set theory, exercises and executable code together in each model."""
import re

def plain(text):
    chunks = re.split(r"([\x60][^\x60]+[\x60]|[^\x00-\x7f]+)",text.replace('\n',' '))
    def mono(t):
        s=''.join(r'\char"'+format(ord(c),'04X')+'{}' if c in '\\{}#%$_^~&' else c for c in t.strip(chr(96)))
        return r'{\ttfamily\fontsize{10.2}{13}\selectfont '+s+'}'
    return ''.join(mono(t) if i%2 else t.replace('&',r'\&') for i,t in enumerate(chunks))

def render(lessons, cmd, codeblock, page, par, sub, row):
    body = cmd('smalltop','THE FIRST FOURTEEN LESSONS')+cmd('bigtitle','A laboratory of small models')
    body += par('Start with examples whose definitions fit on a single page. A chart in Model 1 needs only two inverse maps. By Unit 41 a chart also has a topology and a domain. Keeping the two stages separate lets us see where continuity first enters the argument.')
    body += sub('Which model should I use?')
    body += r'{\sft{11.5}{17}'
    for i,(title,_,_) in enumerate(lessons,1):
        body += row(f'M{i}', f'{i:02}'+r'\qquad '+title)
    body += r'}\tline'
    body += par(r'The rational numbers are denoted by \texttt{Rat}. The pair $(x,y)$ has first coordinate \texttt{.1} and second coordinate \texttt{.2}. An arrow denotes a function, $\forall$ means for every input and $\exists$ introduces a witness. A list is either empty or a first element followed by a shorter list.')
    body += sub('Continue to real analysis')+row('Units','The 44 units and their workshops')+row('Verify','Verification and scope')
    out = page('Models','Analysis on Manifolds','Contents   /   Models',body,'Fourteen models',0)
    cuts = [[2],[2],[3,4],[2,4],[2],[2],[2],[3],[2],[2],[2],[2],[2],[2]]
    for i,(title,scope,groups) in enumerate(lessons,1):
        bounds = [0,*cuts[i-1],len(groups)]
        for j,(start,stop) in enumerate(zip(bounds,bounds[1:])):
            key = f'M{i}' + (chr(97+j) if j else '')
            body = cmd('smalltop',f'MODEL  {i:02}    /    {j+1} OF {len(bounds)-1}')+cmd('bigtitle', title)
            for k,group in enumerate(groups[start:stop]):
                if k: body+=r'\vfill\tline'
                for kind,t in group:
                    if kind=='code':
                        body+=codeblock(t,9.5)
                        continue
                    m=re.match(r'(Lemma|Theorem|Exercise|Example|Workshop|Hint|Proof|Solution)\. (.*)',t,re.S)
                    if not m:
                        body+=par(plain(t))+r'\vspace{5pt}'
                    elif m[1]=='Hint':
                        body+=cmd('clue',plain(m[2]))
                    elif m[1] in ('Solution','Proof'):
                        body+=cmd('prooftext',m[1],plain(m[2]))
                    else:
                        body+=par(r'{\sffamily\bfseries\color{sea}'+m[1]+r'.\enspace}'+plain(m[2]))+r'\vspace{3pt}'
            body+=r'\vfill\tline'+cmd('scopenote',plain(scope))
            out+=page(key,'Models   /   Analysis on Manifolds',r'\jumpto{Models}{All models}',body,
                      f'{i:02}   {title}' if not j else '',1)
    return out
