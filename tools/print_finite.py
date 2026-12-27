"""Printed companion to the literate Std source. Run via print_year2.py."""
import json
import re
from hashlib import sha256
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
from finite_figures import CAPTIONS, print_figure
from year2 import HEADING, LINK, ROOT, THEOREM, inspect, read

MODULE = "FiniteProbability"
FILE = ROOT / "Year 2/Semester 1/FiniteProbability.pdf"
MAP = ROOT / "tools/print-map/FiniteProbability.json"
TEAL, COPPER, DARK, LIGHT = "#006D67", "#A44222", "#123340", "#D7EBE7"
SUBJECTS = {
    "Acceptance ratio":15, "Additivity":1, "Bayes' rule":4, "Binomial distribution":19,
    "Block means":9, "Chebyshev's inequality":11, "Complement":3, "Conditional expectation":9,
    "Conditional loss":16, "Conditional probability":4, "Concentration":11, "Covariance":8,
    "Distribution of a function":6, "Event":2, "Expectation":2, "First success":13,
    "Frequency, relative":20, "Inclusion and exclusion":3, "Independence":5, "Indicator":2,
    "Joint distribution":8, "Law of total probability":4, "Law of total variance":17,
    "Markov chain":14, "Markov's inequality":10, "Memoryless property":13, "Mixing":22,
    "Monotonicity":1, "Normalization":2, "Pairwise independence":5, "Partial sums":12,
    "Prediction":7, "Probability bounds":2, "Random variable":6, "Random walk":21,
    "Repeated outcomes":1, "Sampling rule":15, "Second moment":7, "Squared error":7,
    "Stationary mass":14, "Survival":13, "Tower formula":9, "Transfer formula":6,
    "Trial, independent":18, "Union bound":3, "Variance":7, "Weak law, finite bound":20,
    "Weighted total":1, "Zero variance":11,
}


def link_source(s, first, end):
    def link(t, n):
        return f"[{t}](books/{MODULE}.pdf#page={n})"
    s = re.sub(r"/-!\s*\[Verification and proof index\].*?-/\s*", "", s, flags=re.S)
    s = LINK.sub("", s)
    s = re.sub(r"^# .+\n", lambda m:m[0]+"\n"+link("Open book",1)+" · "+link("Reading routes",3)+"\n",
               s, count=1, flags=re.M)
    def heading(h):
        pg = first[int(h[1])-1]
        return h[0]+"\n\n"+link(f"Page {pg}",pg)
    s = HEADING.sub(heading,s)
    s = s.replace("end MathBooks.FiniteProbability",
                  "/-!\n"+link("Verification and proof index",end)+"\n-/\n\nend MathBooks.FiniteProbability")
    return re.sub(r"\n{3,}", "\n\n", s).rstrip()+"\n"


def render(p, preview):
    # Use the same registered fonts and expression layout as the Year 2 series.
    label, para, width = p.label, p.paragraph, p.width
    src = read(MODULE)
    entries = inspect(MODULE,src)
    title, intro, lessons = p.sections(src)
    if len(lessons)!=22:
        raise ValueError("Check the reading routes and subject index")
    c = Canvas(str(FILE),pagesize=(600,840),invariant=1,pageCompression=1)
    c.setAuthor("AItoBit")
    c.setTitle(title+" with Lean 4")
    c.setSubject("Finite laws, conditioning, prediction, repeated trials and Markov chains")
    def rect(x,y,w,h,color):
        c.setFillColor(HexColor(color))
        c.rect(x,y,w,h,stroke=0,fill=1)
    def hop(key,x,y,w,h):
        c.linkRect("",key,(x,y,x+w,y+h),thickness=0)
    def header(page,key,heading):
        p.bookmark(c,key,heading)
        c.bookmarkPage(f"p{page}")
        p.nav(c,title,page,TEAL)
        label(c,50,746,heading,"title",26,DARK)
    def figure(k,y,can):
        if can: print_figure(can,k,50,y)
        return para(can,50,y-154,f"Figure {k}   /   "+CAPTIONS[k],"ui",10.8,500,13,TEAL)-15
    def draw(group,y,scale,can):
        if group[0][0]=="figure":
            return figure(group[0][1],y,can)
        return p.draw_group(can,y,group,scale,TEAL)
    def layout(groups,scope):
        # Minimize page count, then avoid a one-line last page. Never break a proof.
        cap = 730-(72+12*len(p.wrap(scope,"ui",9.8,449)))
        options = []
        for scale in (1.08,1.04,1,.97,.94,.91,.88,.85):
            h = [-draw(g,0,scale,None) for g in groups]
            best = {0:(0,0,[])}
            for end in range(1,len(groups)+1):
                for start in range(end):
                    if start not in best: continue
                    chunk = sum(h[start:end])
                    if chunk>cap: continue
                    n,cost,pages=best[start]
                    score=(n+1,cost+(cap-chunk)**2)
                    if end not in best or score<best[end][:2]:
                        best[end]=(*score,pages+[(groups[start:end],scale)])
            if len(groups) in best:
                n,cost,pages=best[len(groups)]
                options.append((n+max(0,.98-scale)*7,-scale,cost,pages))
        if not options: raise ValueError(f"Oversize result in {scope}")
        return min(options)[3]

    pages,first,at = [],[],{}
    for i,(heading,scope,groups) in enumerate(lessons,1):
        first.append(4+len(pages))
        # The opening paragraph is allowed to stand apart from the first formal item.
        g=groups[0]
        if g[0][0]=="prose" and any(t=="prose" and re.match(r"(Lemma|Theorem|Exercise|Example|Workshop)\. ",b)
                                     for t,b in g):
            groups=[[g[0]],g[1:]]+groups[1:]
        if i in CAPTIONS:
            groups.insert(1,[("figure",i)])
        for j,(blocks,scale) in enumerate(layout(groups,scope)):
            for block in blocks:
                for kind,body in block:
                    if kind=="code":
                        for name in THEOREM.findall(body): at[name]=4+len(pages)
            pages.append((i,j,heading,scope,blocks,scale))
    assert set(at)=={e.name for e in entries}
    subject=4+len(pages)
    index=subject+1
    end=index+(len(at)+59)//60
    new=link_source(src,first,end)
    assert link_source(new,first,end)==new
    p.bookmark(c,"cover",title)
    rect(0,0,600,840,DARK)
    rect(50,754,500,1,"#62868B")
    label(c,50,775,"MATHEMATICS     /     YEAR  02      +      SEMESTER  01","bold",11,LIGHT)
    label(c,550,775,"LEAN  4.36","bold",11,LIGHT,"right")
    label(c,48,655,title,"title",48,"#FFFFFF")
    label(c,50,616,"From a single alarm to a random walk","ui",21,LIGHT)
    # A finite binomial tree. Node area is proportional to the path count.
    from math import comb,sqrt
    def coord(n,k):return 65+n*58,396+(2*k-n)*19
    for n in range(8):
        for k in range(n+1):
            for d in (0,1):
                c.setStrokeColor(HexColor("#72968F" if d else "#476875"))
                c.setLineWidth(1)
                c.line(*coord(n,k),*coord(n+1,k+d))
    for n in range(9):
        for k in range(n+1):
            c.setFillColor(HexColor("#EDB282" if k*2==n else "#AFDED3"))
            c.circle(*coord(n,k),2.23*sqrt(comb(n,k)),fill=1,stroke=0)
    para(c,50,191,"Each step adds a failure or a success. The area of a circle counts the paths that end there. Follow the two incoming edges to the recurrence in Lesson 19.","ui",12.5,500,16,LIGHT)
    rect(50,115,500,1,"#62868B")
    label(c,50,76,f"22 lessons    /    {len(at)} proofs    /    {len(CAPTIONS)} figures","bold",13,"#FFFFFF")
    label(c,550,76,"Open contents  ›","bold",13,LIGHT,"right")
    hop("contents",407,62,143,36)
    c.showPage()
    header(2,"contents","Contents")
    for j,(tag,key,pg) in enumerate([("Reading routes","routes",3),("Subject index","subjects",subject),
                                      ("Proof index","index",index),("Verification","verify",end)]):
        x=50+j*127
        label(c,x,710,f"{tag}   {pg}","bold",10.8,TEAL)
        hop(key,x,704,121,22)
    y=676
    for i,((heading,_,_),pg) in enumerate(zip(lessons,first),1):
        if i in [1,6,10,13,16,18]:
            label(c,50,y,{1:"EVENTS AND INFORMATION",6:"RANDOM VARIABLES",10:"CONCENTRATION",
                          13:"WAITING AND TRANSITIONS",16:"PREDICTION",18:"REPEATED TRIALS AND CHAINS"}[i],
                  "bold",9.8,COPPER)
            y-=19
        label(c,50,y,f"{i:02}","bold",11,TEAL)
        label(c,82,y,heading,"ui",12.4,DARK)
        label(c,550,y,str(pg),"bold",11.4,TEAL,"right")
        hop(f"s{i}",50,y-4,500,19)
        y-=21.5
    assert y>50
    c.showPage()
    header(3,"routes","Reading routes and notation")
    y=715
    for text in intro.split("\n\n"):
        y=para(c,50,y,text,"text",12,500,16.3)-11
    y-=9
    for title2,nums in [("A first course",range(1,13)),("Prediction",[7,8,9,16,17]),
                        ("Repeated trials",[10,11,12,13,18,19,20,21]),("Markov chains",[13,14,15,22])]:
        label(c,50,y,title2,"bold",12,TEAL)
        for j,n in enumerate(nums):
            x=202+j*29
            rect(x,y-6,25,21,"#E6F3F0")
            label(c,x+12.5,y,str(n),"bold",11,DARK,"center")
            hop(f"s{n}",x,y-6,25,21)
        y-=30
    assert y>57, y
    c.showPage()
    for pg,(i,j,heading,scope,blocks,scale) in enumerate(pages,4):
        if j==0:p.bookmark(c,f"s{i}",f"{i}. {heading}")
        c.bookmarkPage(f"p{pg}")
        p.nav(c,title,pg,TEAL,scope)
        label(c,50,753,f"{i:02}","bold",16,COPPER)
        heading+=("   ·   continued" if j else "")
        label(c,88,753,heading,"title",min(22,461/width(heading,"title",1)),DARK)
        y=730
        for g in blocks:y=draw(g,y,scale,c)
        if y < 70+12*len(p.wrap(scope,"ui",9.8,449)): raise ValueError(pg)
        c.showPage()
    header(subject,"subjects","Subject index")
    label(c,50,712,"Select a term to open the corresponding lesson.","ui",12,TEAL)
    for n,(name,i) in enumerate(sorted(SUBJECTS.items())):
        x=50+(n//25)*259
        y=676-23*(n%25)
        label(c,x,y,name,"ui",11.6)
        label(c,x+234,y,str(first[i-1]),"bold",11,TEAL,"right")
        hop(f"s{i}",x,y-5,236,21)
    c.showPage()
    names=sorted(at,key=str.lower)
    for j in range(end-index):
        header(index+j,"index" if not j else f"idx{j}","Proof index"+("   ·   continued" if j else ""))
        label(c,50,712,"Select a Lean declaration to open its proof and English argument.","ui",12,TEAL)
        page_names=names[60*j:60*(j+1)]
        rows=(len(page_names)+1)//2
        for n,name in enumerate(page_names):
            x=50+(n//rows)*259
            y=678-(n%rows)*19.8
            label(c,x,y,name,"code",min(9.8,206/width(name,"code",1)))
            label(c,x+234,y,str(at[name]),"bold",10.5,TEAL,"right")
            hop(f"p{at[name]}",x,y-4,238,18)
        c.showPage()
    header(end,"verify","Verification and proof index")
    y=710
    for heading,text in [
        ("Coverage",f"Each of the {len(at)} named statements has an English argument and a Lean proof. This includes every worked example and all {sum(e.kind in ('Exercise','Workshop') for e in entries)} exercises and workshops. Definitions specify the objects used in those statements. Figures illustrate the computations."),
        ("Reading a declaration","Open sampleBound in Lesson 12. Its first n measurements have specified moments and zero covariance with their respective earlier sums. Read the bound after the final colon. The theorem twoReadingTest checks a concrete case in which measurements beyond that range have different moments."),
        ("Reproduce the checks","Use the pinned Lean 4.36.0 toolchain. From the repository root, build the chapter source and run the second-year audit. The index in Verification.md records what Lean reports for each declaration. The online project download uses only Std.")]:
        label(c,50,y,heading,"bold",14,TEAL)
        y=para(c,50,y-11,text,"text",12.1,500,16.2)-25
    y=p.codebox(c,y+8,"lake build MathBooks.FiniteProbability\npython tools/year2.py",1.08,TEAL)
    y=para(c,50,y-3,"The audit accepts propext, Classical.choice and Quot.sound. It checks the formal statements under their stated hypotheses. Choosing a probability model, interpreting data and reading a diagram still require judgment.","text",11.8,500,16)
    assert y>140,y
    for x,tag,key in ((50,"Subject index","subjects"),(205,"Proof index","index"),(390,"Reading routes","routes")):
        label(c,x,101,tag+"  ›","bold",12,TEAL)
        hop(key,x,95,132,22)
    c.showPage()
    c.save()
    print(f"{MODULE} · {end} pages, {len(at)} proofs, {len(CAPTIONS)} figures", first)
    if not preview:
        (ROOT/"MathBooks/FiniteProbability.lean").write_text(new,encoding="utf-8",newline="\n")
        meta=dict(pages=end,chapters=first,subjects=subject,index=index,declarations=at,
                  sha256=sha256(new.encode()).hexdigest(),pdf=sha256(FILE.read_bytes()).hexdigest())
        MAP.write_text(json.dumps(meta,indent=2)+"\n",encoding="utf-8")
