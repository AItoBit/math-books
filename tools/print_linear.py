"""Rebuild the first-semester Linear Algebra PDF and synchronize its live page links.

Use the same four TrueType fonts as print_year4. MathBooks/LinearAlgebra.lean
is the manuscript. Run tools/catalog.py after changing the prose or proofs.
"""
import json
import re
import sys
import textwrap
from io import BytesIO
from pathlib import Path
from collections import defaultdict
from functools import lru_cache

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
from print_year4 import (Edition, fonts, width, W, H, L, R, MUTED, INK, TEAL, PAPER, RUST, LIGHT)
from linear_figures import D, draw
from linear_site import ROUTES

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "MathBooks/LinearAlgebra.lean"
PDF = ROOT / "Year 1/Semester 1/Linear_Algebra.pdf"
DIR = PDF.parent / "linear-algebra"
SITE = "https://github.com/AItoBit/math-books"
PARTS = [
    "Equations and matrices", "Vector spaces and linear maps", "Determinants and spectra",
    "Geometry and approximation", "Algebraic structures", "Matrix and operator analysis",
    "Numerical linear algebra", "Models and applications", "Discrete and exact methods",
    "Scientific computing", "Randomness, tensors and operators", "Research workshops",
]


@lru_cache(maxsize=60000)
def measure(word, font, size):
    return width(word, font, size)


def lines(text, size=11.6, font="Body", room=R-L):
    line = []
    space = measure(" ",font,size)
    left = room
    for word in text.split():
        length = measure(word,font,size)
        if line and length > left:
            yield " ".join(line)
            left, line = room, []
        line.append(word)
        left -= length + space
    if line:
        yield " ".join(line)


def manuscript(src):
    blocks = defaultdict(list)
    titles = {}
    scopes = {}
    chapter = 0
    for fragment in re.split(r"(/-!.*?-/)", src, flags=re.S):
        if fragment.startswith("/-!"):
            for para in re.split(r"\n\n+", fragment[3:-2].strip()):
                para = " ".join(para.split()).replace("\\", "")
                h = re.match(r"## (\d+)\. (.*)",para)
                if h:
                    chapter = int(h[1])
                    titles[chapter] = h[2]
                elif para.startswith("Scope. "):
                    scopes[chapter] = para[7:]
                elif para.startswith("##"):
                    blocks[chapter].append(("sub",para.lstrip("# ")))
                elif para and not para.startswith(("[","# ")):
                    blocks[chapter].append(("para",para))
        elif chapter:
            for chunk in re.split(r"\n(?=theorem )",fragment):
                chunk = re.sub(r"(?m)^(?:end\b.*|section|variable .*)$", "",chunk).strip()
                if chunk:
                    assert chunk.startswith("theorem "), chunk
                    blocks[chapter].append(("code",chunk))
    assert list(titles) == list(range(1,121)) and set(titles)==set(scopes)
    return blocks,titles,scopes


class Linear(Edition):
    def __init__(self, path, source, ref):
        self.c = Canvas(path, pagesize=(W,H),pageCompression=1,invariant=True)
        self.c.setTitle("Linear Algebra · Methods, proofs and applications")
        self.c.setAuthor("AItoBit")
        self.p = self.n = 0
        self.blocks,self.titles,self.scopes = manuscript(source)
        self.ref = ref
        self.found = {}
        self.index = []
        self.keys = {}
        self.answers = defaultdict(list)
        self.workshops = {}
        self.tag = "Linear Algebra"
        self.header = ""
        self.questions = 0

    def page(self, heading="", n=0):
        if self.p:
            self.c.showPage()
        self.p += 1
        self.heading, self.n = heading, n
        self.c.bookmarkPage(f"p{self.p}")
        self.y, self.floor = 731, 68
        if self.p == 1:
            return
        self.put(L,779,self.tag.upper(),"SansB",10,TEAL)
        self.put(R,779,heading,"Sans",10,MUTED,True)
        self.bar(765)
        self.bar(50)
        self.put(L,28,"LINEAR ALGEBRA     /     AITOBIT","SansB",8.6,MUTED)
        self.put(R,28,str(self.p),"SansB",11,INK,True)
        if n:
            foot = list(lines("Scope. "+self.scopes[n],9.1,"Sans"))
            for k,line in enumerate(reversed(foot)):
                self.put(L,62+k*11,line,"Sans",9.1,MUTED)
            self.floor = 75+len(foot)*11

    def mark(self,key,title=None,level=0):
        self.c.bookmarkPage(key)
        self.found[key] = self.p
        if title:
            self.c.addOutlineEntry(title,key,level=level)

    def label(self,s):
        self.need(65)
        self.put(L,self.y,s.upper(),"SansB",10,RUST)
        self.y -= 21

    def topic(self,s):
        self.need(82)
        self.y -= 4
        for line in lines(s,17,"SansB"):
            self.put(L,self.y,line,"SansB",17,TEAL)
            self.y -= 21
        self.y -= 3

    def para(self,s):
        parts = re.match(r"^(Theorem|Lemma|Definition|Solution|Proof|Example|Reading note|Workshop|Hint|Prerequisites|Exercise \d+\.\d+)\. (.*)",s)
        if parts:
            label,s = parts.groups()
            self.need(20+16*min(len(list(lines(s,11.65))),6))
            self.put(L,self.y,label.upper(),"SansB",9.8,RUST if label.startswith(("Exercise","Workshop","Hint")) else TEAL)
            self.y -= 16
        size=11.65
        wrapped=list(lines(s,size))
        self.need(16*min(len(wrapped),6)+4)
        for k,line in enumerate(wrapped):
            self.need(31 if len(wrapped)-k==2 else 15)
            self.put(L,self.y,line,"Body",size)
            self.y-=15.4
        self.y-=8

    def row(self,text,key,prefix="",height=18):
        self.need(height)
        if prefix:
            self.put(L,self.y,prefix,"SansB",10,RUST)
        pos=L+36 if prefix else L
        self.put(pos,self.y,text,"Sans",11.4)
        self.put(R,self.y,str(self.ref.get(key,"")),"SansB",11,TEAL,True)
        self.c.linkRect("",key,(L,self.y-4,R,self.y+12),thickness=0)
        self.y-=height

    def front(self):
        self.page()
        self.mark("front","Linear Algebra")
        c=self.c
        c.setFillColor(HexColor(INK))
        c.rect(0,0,W,H,fill=1,stroke=0)
        white="#FFFFFF"
        mint="#94E0D0"
        gold="#F6BE79"
        self.put(L,754,"MATHEMATICS     /     YEAR 1                                     SEMESTER 1","SansB",12,mint)
        self.put(L,638,"Linear Algebra","Body",62,white)
        self.put(L,592,"Methods, proofs and applications","Sans",23,white)
        def xy(i,j):
            return 115+93*i+36*j,244+26*i+84*j
        c.saveState()
        p=c.beginPath()
        p.rect(0,175,W,355)
        c.clipPath(p,stroke=0)
        for i in range(-10,11):
            for a,b in [((i,-12),(i,12)),((-12,i),(12,i))]:
                c.setLineWidth(.6)
                c.setStrokeColor(HexColor("#366173"))
                c.line(*xy(*a),*xy(*b))
        for i,j,name,col,dx,dy in [(3,0,"u",11,-7,0),(0,2,"v",12,-12,1),(3,2,"u + v",14,8,2)]:
            color=[gold,mint,white][dy]
            x,y=xy(i,j)
            c.setStrokeColor(HexColor(color))
            c.setLineWidth(2.5)
            c.line(*xy(0,0),x,y)
            c.setFillColor(HexColor(color))
            c.circle(x,y,4,fill=1,stroke=0)
            self.put(x+dx,y+col,name,"Body",20,color)
        c.restoreState()
        self.put(L,137,"Vector addition in a skew coordinate grid","Sans",11,mint)
        self.put(L,91,"120 chapters   ·   72 workshops   ·   Lean 4","SansB",17,white)
        self.put(L,55,"AItoBit     /     December 2026     /     GPL-3.0","Sans",11,mint)
        self.put(R,55,"github.com/AItoBit/math-books","Sans",10,white,True)
        c.linkURL(SITE,(335,45,R,70),relative=0,thickness=0)

    def contents(self):
        self.page("Guide")
        self.mark("contents","Contents")
        self.title_line("How to use this book")
        for _,s in self.blocks[0][:3]:
            self.para(s)
        for key,title in [("routes","Seven study routes"),("ch0","Chapter 0 · Logic, sets and notation")]:
            self.row(title,key)
        self.y-=8
        for p,title in enumerate(PARTS):
            self.row(title,"part"+str(p+1),f"{p+1:02}")
        self.y-=8
        for key,title in [("answers","Solutions and formal proofs"),("verify","Verification and proof index"),
                          ("refs","Further reading"),("topics","Subject index")]:
            self.row(title,key)
        for p,title in enumerate(PARTS):
            if p%3==0:
                self.page("Contents")
            self.topic(f"{p+1:02}   {title}")
            for n in range(10*p+1,10*p+11):
                self.row(self.titles[n],f"ch{n}",str(n),16.7)
            self.y-=13
        for i,(title,required,stops) in enumerate(ROUTES):
            if i%2==0:
                self.page("Study routes")
                if not i:
                    self.mark("routes","Seven study routes")
            self.topic(title)
            self.put(L,self.y,"Preparation   /   "+required,"Sans",10.8,MUTED)
            self.y-=20
            for n in map(int,stops.split()):
                self.row(self.titles[n],f"ch{n}",str(n),15.6)
            self.y-=18
        self.para("Each route selects stops for a particular purpose. For a first reading, fill in any missing prerequisite from the named chapters. A stop in Part 12 is an application of an earlier idea, so return to its proof before generalizing the example.")
        self.page("Chapter 0")
        self.mark("ch0","Chapter 0 · Foundations")
        for kind,s in self.blocks[0][3:]:
            if kind=="sub":
                (self.title_line if s.startswith("Chapter") else self.topic)(s)
            else:
                self.para(s)
        self.topic("A complete first file")
        self.para("A section limits the scope of its variables. A field supplies multiplication, inverses of nonzero elements and cancellation. The following file illustrates all three. The complete chapter source uses narrower imports for faster builds.")
        self.code("import Mathlib\n\nsection\nvariable {K : Type} [Field K]\nexample (a x y : K) (ha : a ≠ 0) (h : a*x = a*y) : x = y := by\n  exact mul_left_cancel₀ ha h\nend")
        self.para("In the printed listings, the active variables and notation are supplied by the following shared context. A local binder takes precedence. The source file repeats the needed variables inside each section, so its blocks can be checked in order.")
        self.code("open Matrix Module\nopen scoped Matrix Kronecker TensorProduct RealInnerProductSpace ComplexOrder\nvariable {K V W U : Type} [Field K]\nvariable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]\nvariable [AddCommGroup U] [Module K U]\nvariable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]\nvariable [DecidableEq m] [DecidableEq n] [DecidableEq p]\nvariable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]")

    def body(self):
        for n,title in self.titles.items():
            group = (n-1)//10
            self.tag = f"Part {group+1:02}   /   {PARTS[group]}"
            self.page(f"Chapter {n:02}",n)
            if (n-1)%10 == 0:
                self.mark(f"part{group+1}",PARTS[group])
            self.mark(f"ch{n}",f"{n}. {title}",1)
            self.label(f"Chapter  {n:02}")
            self.title_line(title)
            answer = False
            count = 0
            figure = n in D
            for kind,s in self.blocks[n]:
                if kind=="para" and s.startswith("Exercise. "):
                    count+=1
                    self.questions+=1
                    self.need(94)
                    self.para(f"Exercise {n}.{count}. "+s[10:])
                    self.answers[n].append((count,[]))
                    answer=True
                    continue
                if answer and ((kind=="para" and s.startswith(("Hint. ","Solution. "))) or kind=="code"):
                    self.answers[n][-1][1].append((kind,s))
                    continue
                answer=False
                if kind=="sub":
                    if s.startswith("Workshop "):
                        self.need(168)
                        self.workshops[s]=self.p
                    self.topic(s)
                elif kind=="code":
                    self.code(s)
                elif s.startswith("Part "):
                    self.para(s.split(". ",1)[1])
                else:
                    self.para(s)
                    if figure and s.startswith("Example."):
                        self.need(194)
                        self.c.saveState()
                        self.c.translate(L+59,self.y-146)
                        self.c.scale(.75,.75)
                        draw(self.c,n,DIR/f"figure-{n}.svg" if self.ref else None)
                        self.c.restoreState()
                        self.y-=159
                        for row in lines(f"Figure {n}. "+D[n][0],9.5,"Sans"):
                            self.put(L,self.y,row,"Sans",9.5,MUTED)
                            self.y-=12
                        self.y-=8
                        figure=False
            assert count>=4 and not figure
            self.row(f"Solutions to Chapter {n}",f"ans{n}")

    def solutions(self):
        self.tag="Solutions and formal proofs"
        for n,entries in self.answers.items():
            self.page(f"Chapter {n:02}",n)
            if n==1:
                self.mark("answers","Solutions and formal proofs")
            self.mark(f"ans{n}",f"Solutions · {n}",1)
            self.title_line(f"{n}   {self.titles[n]}")
            for i,parts in entries:
                assert [v[0] for v in parts[:3]]==["para","para","code"],(n,i,parts)
                self.need(121)
                self.label(f"Solution   {n}.{i}")
                for kind,s in parts:
                    if kind=="code":
                        self.code(s)
                    else:
                        self.para(s.removeprefix("Solution. "))
            self.row(f"Problems in Chapter {n}",f"ch{n}")

    def resources(self):
        self.tag="Reference"
        self.page("Verification")
        self.mark("verify","Verification and proof index")
        self.title_line("Checking the proofs")
        self.para(f"The {len(self.index):,} named declarations in MathBooks.LinearAlgebra include the main results, worked calculations, practice proofs and workshops. The index gives each declaration’s first printed page. The source and the machine-readable audit identify its Lean statement and dependencies.")
        self.para("From the repository root, use the toolchain pinned in lean-toolchain and the revisions in lake-manifest.json. The build uses Lean 4.36.0 and Verso v4.36.0. Mathlib is pinned at the following commit.")
        self.code("fc4f59e577feb1a4956671bc04ac18aaaf8cd842")
        self.code("python tools/build.py")
        self.para("To check only this book after downloading the project dependencies, run the following commands. The audit imports the compiled module, checks each type and requests its transitive axiom dependencies.")
        self.code("lake build MathBooks.LinearAlgebra\npython tools/check_linear.py")
        self.para("The permitted foundational dependencies are propext, Classical.choice and Quot.sound. The audit rejects missing declarations and unexpected dependencies. Lean checks the propositions stated in its own language. Matching those statements with the prose, checking diagrams and assessing the limits of an application require mathematical review.")
        for label,url in [("Project, source history and GPL-3.0 license",SITE),
                          ("Linear Algebra · complete Lean source",SITE+"/blob/main/MathBooks/LinearAlgebra.lean"),
                          ("Build logs and commit identifiers",SITE+"/actions/workflows/books.yml"),
                          ("Proof reports and source checksums",SITE+"/tree/main/Year%201/Semester%201/linear-algebra")]:
            self.put(L,self.y,label,"SansB",12,TEAL)
            self.c.linkURL(url,(L,self.y-4,R,self.y+12),relative=0,thickness=0)
            self.y-=23
        self.para("github.com/AItoBit/math-books")
        self.page("Proof index")
        self.title_line("Proof index")
        self.para("Entries are ordered by chapter and then alphabetically. The left number is the chapter. The right number is the page containing the declaration.")
        self.columns([(n,name,p) for n,_,name,p in sorted(self.index)],"Proof index")
        self.page("Reading")
        self.mark("refs","Further reading")
        self.title_line("Further reading")
        for topic,record,url in REFERENCES:
            self.need(87)
            self.put(L,self.y,topic,"SansB",11.4,TEAL)
            self.c.linkURL(url,(L,self.y-3,R,self.y+11),relative=0,thickness=0)
            self.y-=17
            self.para(record)
        self.page("Subject index")
        self.mark("topics","Subject index")
        self.title_line("Subject index")
        self.para("The first number gives the chapter. The page number points to the chapter opening or the relevant workshop. A workshop number is an identifier within the practice series.")
        entries=[(n,t,self.found[f"ch{n}"]) for n,t in self.titles.items()]
        for t,pg in self.workshops.items():
            n=max(n for n in self.titles if self.found[f"ch{n}"]<=pg)
            entries.append((n,t.split(" · ",1)[1],pg))
        for t,n in ALIASES.items():
            entries.append((n,t,self.found[f"ch{n}"]))
        self.columns(sorted(entries,key=lambda r:r[1].casefold()),"Subject index",False)

    def columns(self,entries,title,proofs=True):
        top=self.y
        col=0
        for n,name,p in entries:
            if self.y<86:
                if col==1:
                    self.page(title)
                    top=self.y
                col=1-col
                self.y=top
            x=L+col*243
            face="Mono" if proofs else "Sans"
            sz=8.5 if proofs else 10.1
            rows=list(lines(name,sz,face,174))
            self.put(x,self.y,str(n),"SansB",9.3,RUST)
            self.put(x+228,self.y,str(p),"SansB",9.3,TEAL,True)
            self.c.linkRect("",f"p{p}",(x,self.y-4,x+228,self.y+10),thickness=0)
            for s in rows:
                self.put(x+24,self.y,s,face,sz)
                self.y-=13.8 if proofs else 14.5

    def render(self):
        self.front()
        self.contents()
        self.body()
        self.solutions()
        self.resources()
        self.c.save()
        return self.found


ALIASES = {"Adjugate":23, "Annihilator":20, "Basis":14, "Barycentric coordinates":3,
           "Cauchy–Schwarz":31, "Cayley–Hamilton theorem":28, "Column space":18,
           "Complex numbers":1, "Conjugate transpose":36, "Determinant":21,
           "Direct sum":15, "Eigenvalue":25, "Eigenspace":25, "Elimination":4,
           "Field":1, "Frobenius norm":60, "Gram matrix":35, "Grassmann formula":15,
           "Householder reflection":63, "Image":16, "Independence":13, "Jordan chain":29,
           "Kernel":16, "Least squares":35, "Linear combination":2, "Nullity":17,
           "Orthogonal complement":32, "Orthogonal projection":33, "Outer product":98,
           "Positive semidefinite (PSD)":38, "Pythagoras":32, "Rank-one completion":98,
           "Rank–nullity theorem":17, "Reduced echelon form":5, "Schur complement":10,
           "Shear":45, "Singular values (SVD)":39, "Span":12, "Tensor product":46,
           "Trace":24, "Woodbury identity":94, "Zero vector":11}

REFERENCES = [
    ("Chapters 1–40   /   Spaces and operators",
     "Sheldon Axler. Linear Algebra Done Right, 4th ed. Springer, 2024. Chapters 2–3 treat bases and linear maps. DOI 10.1007/978-3-031-41026-0.",
     "https://linear.axler.net/"),
    ("Chapters 4–18   /   Elimination",
     "Gilbert Strang. 18.06SC Linear Algebra. MIT OpenCourseWare, Fall 2011. Unit I covers systems of equations and subspaces.",
     "https://ocw.mit.edu/courses/18-06sc-linear-algebra-fall-2011/"),
    ("Chapters 61–70   /   Numerical methods",
     "Steven G. Johnson. 18.335J Introduction to Numerical Methods. MIT OpenCourseWare, Spring 2019. See the lectures on conditioning and stability.",
     "https://ocw.mit.edu/courses/18-335j-introduction-to-numerical-methods-spring-2019/"),
    ("Chapter 98   /   Matrix completion",
     "R. H. Keshavan, A. Montanari and S. Oh. Matrix Completion from a Few Entries. IEEE Transactions on Information Theory 56 (2010), 2980–2998. arXiv:0901.3150.",
     "https://arxiv.org/abs/0901.3150"),
    ("Chapter 103   /   Concentration",
     "J. A. Tropp. An Introduction to Matrix Concentration Inequalities. Foundations and Trends in Machine Learning 8 (2015), 1–230. arXiv:1501.01571.",
     "https://arxiv.org/abs/1501.01571"),
    ("Chapter 105   /   Range finding",
     "N. Halko, P.-G. Martinsson and J. A. Tropp. Finding Structure with Randomness. SIAM Review 53 (2011), 217–288. arXiv:0909.4061.",
     "https://arxiv.org/abs/0909.4061"),
    ("Chapter 107   /   Limits of low rank",
     "V. de Silva and L.-H. Lim. Tensor Rank and the Ill-Posedness of the Best Low-Rank Approximation Problem. SIAM Journal on Matrix Analysis and Applications 30 (2008), 1084–1127. DOI 10.1137/06066518X.",
     "https://doi.org/10.1137/06066518X"),
    ("Chapter 111   /   Trace estimates",
     "R. A. Meyer, C. Musco, C. Musco and D. P. Woodruff. Hutch++: Optimal Stochastic Trace Estimation. Proceedings of SOSA (2021), 142–155. arXiv:2010.09649.",
     "https://arxiv.org/abs/2010.09649"),
    ("Chapter 112   /   Block Krylov methods",
     "C. Musco and C. Musco. Randomized Block Krylov Methods for Stronger and Faster Approximate Singular Value Decomposition. NeurIPS 28 (2015). arXiv:1504.05477.",
     "https://arxiv.org/abs/1504.05477"),
    ("Chapter 114   /   Graph energy",
     "D. A. Spielman and N. Srivastava. Graph Sparsification by Effective Resistances. SIAM Journal on Computing 40 (2011), 1913–1926. arXiv:0803.0929.",
     "https://arxiv.org/abs/0803.0929"),
    ("Chapter 115   /   Tensor conditioning",
     "Y. Zhang and E. Solomonik. On Stability of Tensor Networks and Canonical Forms. 2020 preprint, arXiv:2001.01191.",
     "https://arxiv.org/abs/2001.01191"),
    ("Chapter 116   /   Low-rank adaptation",
     "E. J. Hu et al. LoRA: Low-Rank Adaptation of Large Language Models. ICLR 2022. arXiv:2106.09685.",
     "https://arxiv.org/abs/2106.09685"),
    ("Chapter 117   /   Attention",
     "T. Dao et al. FlashAttention: Fast and Memory-Efficient Exact Attention with IO-Awareness. NeurIPS 35 (2022). arXiv:2205.14135.",
     "https://arxiv.org/abs/2205.14135"),
    ("Chapter 118   /   Quantization",
     "T. Dettmers et al. QLoRA: Efficient Finetuning of Quantized LLMs. NeurIPS 36 (2023). arXiv:2305.14314.",
     "https://arxiv.org/abs/2305.14314"),
    ("Chapter 119   /   Arithmetic models",
     "B. Valpey, X. Li, S. Pai and G. Gopalakrishnan. An SMT Formalization of Mixed-Precision Matrix Multiplication: Modeling Three Generations of Tensor Cores. 2025 preprint, arXiv:2502.15999.",
     "https://arxiv.org/abs/2502.15999"),
]


def publish(path):
    fonts(path)
    DIR.mkdir(exist_ok=True)
    src = SOURCE.read_text(encoding="utf-8")
    first = Linear(BytesIO(),src,{})
    ref = first.render()
    volume = Linear(str(PDF),src,ref)
    assert volume.render()==ref
    for i in volume.titles:
        src = re.sub(rf"(\[Read chapter {i}\]\(books/LinearAlgebra.pdf#page=)\d+",
                     lambda m: m[1]+str(ref[f"ch{i}"]),src)
    src = re.sub(r"(\[Proof index and verification\]\(books/LinearAlgebra.pdf#page=)\d+",
                 lambda m: m[1]+str(ref["verify"]),src)
    SOURCE.write_text(src,encoding="utf-8",newline="\n")
    record = dict(pages=volume.p, figures={n:v[0] for n,v in D.items()},
                  chapters=[ref[f"ch{n}"] for n in volume.titles],
                  verification=ref["verify"], exercises=volume.questions, workshops=len(volume.workshops),
                  solutions=[ref[f"ans{n}"] for n in volume.titles],
                  declarations={name:p for _,_,name,p in volume.index})
    (DIR/"edition.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
    print(volume.p,len(volume.index),volume.questions,len(volume.workshops))


if __name__=="__main__":
    publish(Path(sys.argv[1]))
