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
from reportlab.pdfbase import ttfonts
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
    "Scientific computing", "Randomness, tensors and operators", "Research introductions",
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
                    blocks[chapter].append(("para",para))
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
        self.module = "LinearAlgebra"
        self.ref = ref
        self.labs = {}
        self.listings = []
        self.items = {}
        self.tally = defaultdict(int)
        for n in self.titles:
            for kind, body in self.blocks[n]:
                if item := re.match(r"(Theorem|Lemma|Exercise|Example) (\d+\.\d+)\. ", body):
                    role, number = item.groups()
                    self.tally[role] += 1
                elif kind == "code":
                    self.items[body.split()[1]] = (role, number)
        self.proofs = defaultdict(list)
        for name, (role, number) in self.items.items():
            self.proofs[role+" "+number].append(name)
        self.supplement = []
        for i, (kind, body) in enumerate(self.blocks[0]):
            if body.startswith("Appendix A"):
                back = self.blocks[0][i:]
                k = back.index(("sub","Further reading by subject"))
                self.supplement = back[:k]
                self.readings = back[k+1:]
                self.blocks[0] = self.blocks[0][:i]
                break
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
        self.put(205,28,"Contents","SansB",10,TEAL)
        self.c.linkRect("", "contents", (199,21,250,40), thickness=0)
        if n and self.tag.startswith("Part "):
            scope = f"scope{n}"
            self.put(272,28,"Scope  /  "+str(self.ref.get(scope,"")), "SansB",10,TEAL)
            self.c.linkRect("", scope, (266,21,340,40), thickness=0)
            self.put(R-42,28,"Solutions  /  "+str(self.ref.get(f"ans{n}","")), "SansB",10,TEAL,True)
            self.c.linkRect("", f"ans{n}", (R-160,21,R-35,40), thickness=0)

    def mark(self,key,title=None,level=0):
        self.c.bookmarkHorizontalAbsolute(key, min(765,self.y+23))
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
        parts = re.match(r"^((?:Theorem|Lemma|Example|Exercise) \d+\.\d+|Definition|Calculation|Solution|Proof|Notation|Scope|Reading note|Hint|Prerequisites)\. (.*)",s)
        if parts:
            label,s = parts.groups()
            reserved = 190 if label.startswith(("Theorem ", "Lemma ")) else 0
            self.need(20+16*min(len(list(lines(s,11.65))),10)+reserved)
            if label.startswith(("Theorem ", "Lemma ", "Example ", "Exercise ")):
                self.mark(label)
                if label.startswith("Exercise "):
                    anchor = "sol-" + label.split()[1]
                    link = "Hint and solution   /   " + str(self.ref.get(anchor, "")) + "  →"
                    self.put(R, self.y, link, "SansB", 9.5, TEAL, True)
                    self.c.linkRect("", anchor, (R-135,self.y-4,R,self.y+11), thickness=0)
                else:
                    names = self.proofs[label]
                    if names:
                        name = names[0]
                        suffix = f"   +{len(names)-1}" if len(names)>1 else ""
                        self.put(R, self.y, name+suffix, "Mono", 9, MUTED, True)
                        self.c.linkRect("", "decl-"+name, (R-265,self.y-4,R,self.y+11), thickness=0)
            if label == "Scope":
                self.mark(f"scope{self.n}")
            self.put(L,self.y,label.upper(),"SansB",9.8,RUST if label.startswith(("Exercise","Workshop","Hint")) else TEAL)
            self.y -= 16
        size=11.65
        wrapped=list(lines(s,size))
        self.need(16*min(len(wrapped),4)+4)
        for k,line in enumerate(wrapped):
            self.need(31 if len(wrapped)-k==2 else 15)
            self.put(L,self.y,line,"Body",size)
            for match in re.finditer(r"\b(?:(?:Exercise|Lemma|Theorem|Example) \d+\.\d+|Figure \d+|Chapter \d+|Appendix [A-C])\b",line):
                key=match[0].replace("Figure ","fig").replace("Chapter ","ch").replace("Appendix ","app")
                x=L+width(line[:match.start()],"Body",size)
                self.c.linkRect("",key,(x,self.y-4,x+width(match[0],"Body",size),self.y+11),thickness=0)
            self.y-=15.4
        self.y-=8

    def row(self,text,key,prefix="",height=18):
        self.need(height)
        if prefix:
            self.put(L,self.y,prefix,"SansB",10,RUST)
        pos=L+36 if prefix else L
        sz=min(11.4,11.4*(R-pos-32)/width(text,"Sans",11.4))
        self.put(pos,self.y,text,"Sans",sz)
        self.put(R,self.y,str(self.ref.get(key,"")),"SansB",11,TEAL,True)
        self.c.linkRect("",key,(L,self.y-4,R,self.y+12),thickness=0)
        self.y-=height

    def code(self, v):
        # Bookmark the start of the actual listing, after any page break.
        if v.startswith("theorem "):
            lengths = [1 if len(line) <= 90 else len(textwrap.wrap(
                line, width=90, subsequent_indent=" " * min(20, len(line)-len(line.lstrip())+4),
                break_on_hyphens=False)) for line in v.splitlines()]
            self.need(min(sum(lengths),43)*11.5+21)
            self.mark("decl-"+v.split()[1])
        super().code(v)

    def front(self):
        self.page()
        self.mark("front","Linear Algebra")
        c=self.c
        c.setFillColor(HexColor(INK))
        c.rect(0,0,W,H,fill=1,stroke=0)
        white="#FFFFFF"
        mint="#94E0D0"
        gold="#F6BE79"
        self.put(L,754,"MATHEMATICS     /     PROOFS FORMALIZED IN LEAN 4","SansB",12,mint)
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
        self.put(L,141,"I    First course   ·   Chapters 1–40","SansB",14,mint)
        self.put(L,119,"II   Advanced introductions   ·   Chapters 41–120","SansB",14,mint)
        self.put(L,91,f"120 chapters   ·   72 workshops   ·   80 practice labs   ·   {self.tally['Exercise']} exercises","SansB",13,white)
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
            self.row(title,"part"+str(p+1),f"{p+1:02}",16)
        self.y-=8
        a,b = self.ref.get("answers",0),self.ref.get("formal",1)-1
        for key,title in [("activities","Workshop and practice lab directory"),("figures","List of figures"),
                          ("appA","Appendix A · Analysis"), ("appB","Appendix B · Finite probability"),
                          ("appC","Appendix C · Lean notation and tactics"),
                          ("answers",f"Solutions to {self.tally['Exercise']} exercises   /   pp. {a}–{b}"),
                          ("formal","Appendix D · Extended Lean proofs"),
                          ("verify","Verification and proof index"),
                          ("refs","Further reading"),("topics","Subject index")]:
            self.row(title,key,height=16)
        for p,title in enumerate(PARTS):
            if p%3==0:
                self.page("Contents")
            level = "First course" if p < 4 else "Introduction"
            self.topic(f"{p+1:02}   {title}   /   {level}")
            for n in range(10*p+1,10*p+11):
                self.row(self.titles[n],f"ch{n}",str(n),16.7)
            self.y-=13
        for i,(title,required,stops) in enumerate(ROUTES):
            if i%2==0:
                self.page("Study routes")
                self.put(L,self.y,"Chapters 1–40 form the core course. Chapters 41–120 are short introductions.",
                         "Sans",10.9,MUTED)
                self.y-=26
                if not i:
                    self.mark("routes","Seven study routes")
            self.topic(title)
            self.put(L,self.y,"Preparation   /   "+required,"Sans",10.8,MUTED)
            self.y-=20
            for n in map(int,stops.split()):
                self.row(self.titles.get(n,"Logic, sets and notation"),f"ch{n}",str(n),15.6)
            self.y-=18
        self.topic("How the chapters depend on one another")
        for branch in ("2   Vectors    →    4   Elimination    →    5   Pivots    →    6   Matrices",
                       "11   Subspaces    →    12   Span    →    13   Independence    →    14   Bases",
                       "14   Bases    →    16   Maps    →    17   Rank    →    18   Products",
                       "21   Determinants    →    25   Eigenvectors    →    27   Diagonalization",
                       "31   Inner products    →    33   Projections    →    35   Least squares",
                       "37   Spectral theorem    →    39   Singular values    →    40   Inversion"):
            self.put(L,self.y,branch,"SansB",11,TEAL)
            self.y-=24
        self.para("These are selected paths. Use each chapter’s prerequisites to fill gaps. Read Appendix A before the analytic arguments and B before random models. Appendix C decodes the Lean notation.")
        self.page("Activities")
        self.mark("activities","Workshop and practice lab directory")
        self.title_line("Workshops and practice labs")
        self.para("The first number is the chapter. W marks a workshop and L a practice lab. The number on the right links to its first page.")
        for n in self.titles:
            for kind,t in self.blocks[n]:
                if kind=="sub" and t.startswith(("Workshop ","Practice lab ")):
                    label,subject=t.split(" · ",1)
                    self.row(("W" if label.startswith("Workshop") else "L")+label.split()[-1]+"    "+subject,t,str(n),16.25)
        self.page("Figures")
        self.mark("figures","List of figures")
        self.title_line("List of figures")
        self.para("Figures use the number of their chapter. Follow a page number to the drawing and caption.")
        for n in sorted(D):
            self.row(self.titles[n],f"fig{n}",str(n),20)
        self.page("Chapter 0")
        self.mark("ch0","Chapter 0 · Foundations")
        for kind,s in self.blocks[0][3:]:
            if kind=="sub":
                (self.title_line if s.startswith("Chapter") else self.topic)(s)
            else:
                self.para(s)
        self.need(320)
        self.topic("Symbols at a glance")
        for math,lean,description in (
            ("Kⁿ","Fin n → K","Columns indexed from zero"),
            ("T : V → W","T : V →ₗ[K] W","A K-linear map"),
            ("ker T","T.ker","Inputs mapped to zero"),
            ("im T","T.range","Attainable outputs"),
            ("dim V","finrank K V","Dimension in finite dimension"),
            ("S + T","S ⊔ T","The span of two subspaces"),
            ("S ∩ T","S ⊓ T","Common vectors"),
            ("V/S","V ⧸ S","Cosets modulo a subspace"),
            ("Ax","A *ᵥ x","Matrix acting on a column"),
            ("Aᴴ","Aᴴ","Conjugate transpose"),
            ("tr A","Matrix.trace A","Sum along the main diagonal"),
            ("χ(t)","A.charpoly","Determinant of tI−A"),
        ):
            self.put(L,self.y,math,"Body",11.7,TEAL)
            self.put(L+95,self.y,lean,"Mono",10)
            self.put(L+252,self.y,description,"Sans",11)
            self.y-=20
        self.y-=8
        self.need(204)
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
            self.label(f"Chapter  {n:02}   /   " + ("First course" if n<=40 else "Introduction"))
            self.title_line(title)
            answer = False
            count = 0
            figure = n in D
            tail = [s for kind,s in self.blocks[n] if s.startswith("Exercise ")]
            last_cost = sum(27+16*len(list(lines(t,11.65))) for t in tail[-2:]) + 27+16*len(list(lines(self.scopes[n],11.65)))
            for kind,s in self.blocks[n]:
                if kind=="para" and s.startswith("Exercise "):
                    count+=1
                    self.questions+=1
                    if count==len(tail)-1:
                        self.need(min(450,last_cost))
                    self.need(25+16*len(list(lines(s,11.65))))
                    self.para(s)
                    self.answers[n].append((count,[]))
                    answer=True
                    continue
                if answer and ((kind=="para" and s.startswith(("Hint. ","Solution. "))) or kind=="code"):
                    self.answers[n][-1][1].append((kind,s))
                    continue
                answer=False
                if kind=="sub":
                    if s.startswith(("Workshop ","Practice lab ")):
                        self.need(306 if s.startswith("Practice lab ") else 192)
                        self.mark(s)
                        group = self.workshops if s.startswith("Workshop ") else self.labs
                        group[s]=self.p
                    self.topic(s)
                elif kind=="code":
                    if len(s.splitlines())<=5:
                        self.code(s)
                    else:
                        name=s.split()[1]
                        self.listings.append((n,name,s))
                        self.need(24)
                        self.put(L,self.y,"LEAN 4     /     "+name,"Mono",9.1,TEAL)
                        self.put(R,self.y,"Proof   ·   "+str(self.ref.get("lean-"+name,""))+"  →","SansB",10,TEAL,True)
                        self.c.linkRect("","lean-"+name,(L,self.y-4,R,self.y+11),thickness=0)
                        self.y-=23
                elif s.startswith("Part "):
                    self.para(s.split(". ",1)[1])
                else:
                    self.para(s)
                    if figure and s.startswith("Example "):
                        self.need(170+12*len(list(lines(f"Figure {n}. "+D[n][0],9.5,"Sans"))))
                        self.mark(f"fig{n}")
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

    def appendices(self):
        self.tag="Reference"
        for kind,s in self.supplement:
            if kind=="sub":
                label=s.split()[1]
                self.page("Appendix "+label)
                self.mark("app"+label,s)
                self.title_line(s)
            else:
                self.para(s)

    def solutions(self):
        self.tag="Solutions and formal proofs"
        for n,entries in self.answers.items():
            def layout(parts):
                assert [v[0] for v in parts[:3]]==["para","para","code"],(n,parts)
                hint=parts[0][1].removeprefix("Hint. ")
                reply=parts[1][1].removeprefix("Solution. ")
                cost=49+15*(len(list(lines(hint,10.6,"Sans")))+len(list(lines(reply,11))))
                cost+=sum(24+11.5*len(s.splitlines()) for k,s in parts[2:])
                return hint,reply,min(425,cost)

            heading=12+21*len(list(lines(f"{n}   {self.titles[n]}",17,"SansB")))
            if n==1 or self.y-self.floor<max(310,heading+layout(entries[0][1])[2]):
                self.page("Exercises",n)
            self.n=n
            if n==1:
                self.mark("answers","Solutions and formal proofs")
            self.mark(f"ans{n}",f"Solutions · {n}",1)
            self.y-=5
            self.c.linkRect("",f"ch{n}",(L,self.y-24,R,self.y+14),thickness=0)
            self.topic(f"{n}   {self.titles[n]}")
            for i,parts in entries:
                hint,reply,cost=layout(parts)
                self.need(cost)
                if i==1:
                    assert self.p==self.found[f"ans{n}"], f"Orphan solution heading {n}"
                self.mark(f"sol-{n}.{i}")
                self.put(L,self.y,f"SOLUTION   {n}.{i}","SansB",10,RUST)
                prompt = f"Exercise {n}.{i}"
                self.put(R,self.y,f"←  {prompt}    /    {self.ref.get(prompt,'')}","SansB",9.5,TEAL,True)
                self.c.linkRect("",prompt,(R-140,self.y-4,R,self.y+11),thickness=0)
                self.y-=16
                for text,face,size,color in [("Hint. "+hint,"Sans",10.6,TEAL),(reply,"Body",11,INK)]:
                    for line in lines(text,size,face):
                        self.need(15)
                        self.put(L,self.y,line,face,size,color)
                        self.y-=14.5
                    self.y-=4
                for kind,s in parts[2:]:
                    assert kind=="code"
                    self.code(s)
        self.tag="Appendix D   /   Extended Lean proofs"
        self.page("Formal listings")
        self.mark("formal","Appendix D · Extended Lean proofs")
        self.title_line("Extended Lean proofs")
        self.para("Follow the numbered heading back to the exact statement. The listed signatures use the local hypotheses in the corresponding chapter source. Appendix C explains the symbols and inferred arguments.")
        for n,name,s in self.listings:
            self.n=n
            self.need(min(560,54+11.5*sum(max(1,(len(line)+89)//90) for line in s.splitlines())))
            self.mark("lean-"+name)
            self.put(L,self.y,"  ".join(self.items[name])+"    /    "+name,"SansB",10.4,TEAL)
            self.put(R,self.y,"←  Statement","SansB",9.5,TEAL,True)
            self.c.linkRect(""," ".join(self.items[name]),(L,self.y-3,R,self.y+13),thickness=0)
            self.y-=17
            self.code(s)

    def resources(self):
        self.tag="Reference"
        self.page("Verification")
        self.mark("verify","Verification and proof index")
        self.title_line("Checking the proofs")
        self.para(f"The {len(self.index):,} named declarations in MathBooks.LinearAlgebra include the main results, worked calculations, practice proofs and workshops. The index gives each declaration’s first printed page. The source and the machine-readable audit identify its Lean statement and dependencies.")
        self.para("From the repository root, use the toolchain pinned in lean-toolchain and the revisions in lake-manifest.json. The build uses Lean 4.36.0 and Verso v4.36.0. Mathlib is pinned at the following commit.")
        self.code("fc4f59e577feb1a4956671bc04ac18aaaf8cd842")
        self.code("git clone https://github.com/AItoBit/math-books.git\ncd math-books\nlake exe cache get\npython3 tools/build.py")
        self.para("To check only this book after downloading the project dependencies, run the following commands. The audit imports the compiled module, checks each type and requests its transitive axiom dependencies.")
        self.code("lake build MathBooks.LinearAlgebra\npython tools/check_linear.py")
        self.para("The audit permits propext for equality of equivalent propositions, Classical.choice to select witnesses and Quot.sound to identify equivalent representatives. Verso renders the manuscript. Lean checks its formal propositions. The correspondence with the prose, diagrams and model assumptions requires separate review.")
        self.put(L,self.y,"TYPE","SansB",10,TEAL)
        for i,title in enumerate(["ITEMS","DECLARATIONS","SUPPORTING"]):
            self.put(L+202+119*i,self.y,title,"SansB",10,TEAL,True)
        self.y-=18
        for label in ("Theorem","Lemma","Example","Exercise"):
            a=self.tally[label]
            b=sum(item[0]==label for item in self.items.values())
            self.put(L,self.y,label,"SansB",11)
            for i,value in enumerate((a,b,b-a)):
                self.put(L+202+119*i,self.y,str(value),"Sans",11,INK,True)
            self.y-=16
        self.y-=6
        self.need(120)
        for label,url in [("Project, source history and GPL-3.0 license",SITE),
                          ("Linear Algebra · complete Lean source",SITE+"/blob/main/MathBooks/LinearAlgebra.lean"),
                          ("Build logs and commit identifiers",SITE+"/actions/workflows/books.yml"),
                          ("Proof reports and source checksums",SITE+"/tree/main/Year%201/Semester%201/linear-algebra")]:
            self.put(L,self.y,label,"SansB",12,TEAL)
            self.c.linkURL(url,(L,self.y-4,R,self.y+12),relative=0,thickness=0)
            self.y-=23
        from reportlab.graphics.barcode.qr import QrCodeWidget
        from reportlab.graphics import renderPDF
        from reportlab.graphics.shapes import Drawing
        qr=QrCodeWidget(SITE)
        _,_,w,h=qr.getBounds()
        graphic=Drawing(84,84,transform=[84/w,0,0,84/h,0,0])
        graphic.add(qr)
        renderPDF.draw(graphic,self.c,R-85,self.y+8)
        self.para("github.com/AItoBit/math-books")
        self.page("Proof index")
        self.title_line("Proof index")
        self.para("Entries are ordered by chapter and then alphabetically. T, L, X and E identify a theorem, lemma, worked example and exercise. Each number is the chapter and item. Supporting declarations share the same reference. The right column links to the first line of the full proof.")
        assert len(self.index)==len(self.items)
        symbol={"Theorem":"T", "Lemma":"L", "Example":"X", "Exercise":"E"}
        self.columns([(symbol[self.items[name][0]]+self.items[name][1],name,p)
                      for n,_,name,p in sorted(self.index)],"Proof index")
        self.page("Reading")
        self.mark("refs","Further reading")
        self.title_line("Further reading")
        for _,text in self.readings:
            subject,record=text.split(". ",1)
            self.need(125)
            self.put(L,self.y,subject,"SansB",11.4,TEAL)
            self.y-=17
            self.para(record)
        self.page("Reading")
        self.title_line("Open resources and papers")
        for topic,record,url in REFERENCES:
            self.need(95)
            self.put(L,self.y,topic,"SansB",11.4,TEAL)
            self.c.linkURL(url,(L,self.y-3,R,self.y+11),relative=0,thickness=0)
            self.y-=17
            self.para(record)
        self.page("Subject index")
        self.mark("topics","Subject index")
        self.title_line("Subject index")
        self.para("The left column gives a chapter, appendix letter or reference section. The right column links to the first relevant page. Named workshops and labs carry their own numbers.")
        entries=[(n,t,self.found[f"ch{n}"]) for n,t in self.titles.items()]
        for t,pg in {**self.workshops, **self.labs}.items():
            n=max(n for n in self.titles if self.found[f"ch{n}"]<=pg)
            label,subject=t.split(" · ",1)
            entries.append((n,subject+" ("+label+")",pg))
        for t,n in ALIASES.items():
            if t not in self.titles.values():
                key = "Theorem 17.1" if t == "Rank–nullity theorem" else f"ch{n}"
                entries.append((n,t,self.found[key]))
        for key,terms in {
            "ch0":["Characteristic of a field","Finite field","Induction","Polynomial ring"],
            "appA":["Compactness","Continuity","Heine–Borel","Norm","Rayleigh quotient, variation"],
            "appB":["Expectation","Independence of events","Rademacher variable","Variance"],
            "appC":["Lean 4","Mathlib","Tactics","ring","linarith","simp","rw","exact",
                    "field_simp","noncomm_ring","linear_combination","omega","positivity","ext",
                    "funext","norm_num","fin_cases","congrArg","obtain","refine","nlinarith"],
            "verify":["Axiom dependencies","Verso","Verification"],
            "refs":["Ky Fan norms, further reading"],
        }.items():
            for term in terms:
                entries.append((key[-1] if key.startswith("app") else "0" if key=="ch0" else "Ref",
                                term,self.found[key]))
        self.columns(sorted(entries,key=lambda r:r[1].casefold()),"Subject index",False)

    def columns(self,entries,title,proofs=True):
        top=self.y
        col=0
        for n,name,p in entries:
            face="Mono" if proofs else "Sans"
            sz=8.5 if proofs else 10.1
            if proofs:
                sz=min(sz,181*sz/width(name,face,sz))
            rows=[name] if proofs else list(lines(name,sz,face,174))
            if self.y < 62+len(rows)*14.5:
                if col==1:
                    self.page(title)
                    top=self.y
                col=1-col
                self.y=top
            x=L+col*243
            self.put(x,self.y,str(n),"SansB",8.6 if proofs else 9.3,RUST)
            self.put(x+228,self.y,str(p),"SansB",9.3,TEAL,True)
            key = "decl-"+name if proofs else f"p{p}"
            self.c.linkRect("",key,(x,self.y-4,x+228,self.y+10),thickness=0)
            for s in rows:
                self.put(x+(31 if proofs else 24),self.y,s,face,sz)
                self.y-=13.8 if proofs else 14.5

    def render(self):
        self.front()
        self.contents()
        self.body()
        self.appendices()
        self.solutions()
        self.resources()
        save_pdf(self.c)
        return self.found


ALIASES = {"Adjugate":23, "Annihilator":20, "Basis":14, "Barycentric coordinates":3,
           "Consistency":4, "Free parameters":5, "Affine fiber":17, "Pivot column":5,
           "Normal equations":35, "Stationary distribution":72, "Stable rank":116,
           "Forward error":62, "Backward error":62, "Lyapunov function":92,
           "Penrose equations":40, "Variance of trace probes":111, "Loewner order":52,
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
           "Trace, see also cyclic products":24, "Woodbury identity":94, "Zero vector":11,
           "Courant–Fischer":39, "Dual norm":51, "Givens rotations":63, "Pseudospectrum":56,
           "Fredholm operators, context":59, "Deflation":64, "GMRES":68, "Effective resistance":71,
           "Convolution":73, "DFT":73, "Kalman reachability":75, "PCA":77, "Hodge decomposition":85,
           "Barcode":86, "Sherman–Morrison":94, "Galerkin method":96, "Semicircle law, context":101,
           "Bernstein inequality, context":103, "Johnson–Lindenstrauss, context":104,
           "Hutch++":111, "LoRA":116, "Effective rank":116, "Softmax":117, "FlashAttention":117,
           "Interval arithmetic":120, "Moore–Penrose inverse":40, "Bessel’s inequality":32,
           "Sylvester’s rank inequality":18, "Cramer’s rule":23, "Cauchy–Binet, two rows":23}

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


def save_pdf(canvas):
    """Preserve supplementary Lean identifiers such as 𝕜 and 𝕂 on copy and paste."""
    original = ttfonts.makeToUnicodeCMap

    def unicode_map(*args, **kwargs):
        # Older ReportLab versions emit five hex digits for these code points.
        # PDF ToUnicode destinations are sequences of UTF-16BE code units.
        def encode(match):
            char = chr(int(match[1], 16))
            return "<" + char.encode("utf-16-be").hex().upper() + ">"

        return re.sub(r"<([A-Fa-f0-9]{5,6})>", encode, original(*args, **kwargs))

    ttfonts.makeToUnicodeCMap = unicode_map
    try:
        canvas.save()
    finally:
        ttfonts.makeToUnicodeCMap = original


def publish(path):
    fonts(path)
    DIR.mkdir(exist_ok=True)
    src = SOURCE.read_text(encoding="utf-8")
    first = Linear(BytesIO(),src,{})
    ref = first.render()
    volume = Linear(str(PDF),src,ref)
    assert volume.render()==ref
    for _,_,name,page in volume.index:
        assert ref["decl-"+name] == page, name
        if "lean-"+name in ref:
            assert ref["lean-"+name] == page, name
    for n, entries in volume.answers.items():
        assert ref[f"ch{n}"] <= ref[f"scope{n}"] < ref.get(f"ch{n+1}", ref["appA"])
        for i, _ in entries:
            assert ref[f"Exercise {n}.{i}"] <= ref[f"scope{n}"]
            assert ref[f"ans{n}"] <= ref[f"sol-{n}.{i}"] < ref["formal"]
    for i in volume.titles:
        src = re.sub(rf"(\[Read chapter {i}\]\(books/LinearAlgebra.pdf#page=)\d+",
                     lambda m: m[1]+str(ref[f"ch{i}"]),src)
    src = re.sub(r"(\[Proof index and verification\]\(books/LinearAlgebra.pdf#page=)\d+",
                 lambda m: m[1]+str(ref["verify"]),src)
    SOURCE.write_text(src,encoding="utf-8",newline="\n")
    record = dict(pages=volume.p, figures={n:v[0] for n,v in D.items()},
                  chapters=[ref[f"ch{n}"] for n in volume.titles],
                  verification=ref["verify"], exercises=volume.questions, workshops=len(volume.workshops),
                  labs=len(volume.labs),
                  solutions=[ref[f"ans{n}"] for n in volume.titles],
                  problems={key.split()[1]: {"question": page, "solution": ref["sol-"+key.split()[1]]}
                            for key,page in ref.items() if key.startswith("Exercise ")},
                  statements={key: page for key,page in ref.items()
                              if key.startswith(("Example ","Lemma ","Theorem ","Exercise "))},
                  declarations={name:p for _,_,name,p in volume.index})
    (DIR/"edition.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
    print(volume.p,len(volume.index),volume.questions,len(volume.workshops))


if __name__=="__main__":
    publish(Path(sys.argv[1]))
