"""Typeset the live Physics manuscript. Run with the print_year4 font directory."""
import math
import sys
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

from figures import Plate, CAPTIONS, PAPER, INK, RUST, TEAL, LIGHT
from print_year4 import fonts, flow, runs, width, MUTED
from physics import PDF, DIR, FIGURES, PAGES, ROUTES, manuscript

SITE = "https://aitobit.github.io/math-books/"
W, H, L, R = 600, 846, 54, 546
PARTS = {1:"Quantities and motion", 5:"Forces, work and rotation", 12:"Matter and waves",
         18:"Heat and electricity", 26:"Circuits and magnetic fields", 33:"Optics and relativity",
         38:"Quantum and nuclear models", 45:"Calculus investigations"}


def diagram(pdf, n):
    CAPTIONS[n] = FIGURES[n]
    g = Plate(pdf, n)
    line, dot, lab = g.line, g.dot, g.label

    def plot(f, color, a=0, b=1):
        for i in range(64):
            line(f(a+(b-a)*i/64), f(a+(b-a)*(i+1)/64), color, 2)

    def axes(left, bottom, right, top, xlabel, ylabel):
        line((left, bottom), (right, bottom))
        line((left, bottom), (left, top))
        lab((left+35, top+6), ylabel)
        lab((right-36, bottom-17), xlabel)

    if n == 4:
        axes(42, 30, 444, 182, "distance", "height")
        for r, col in [(1.8, TEAL), (1/1.8, RUST)]:
            plot(lambda u: (42+362*u, 30+r*310*u*(1-u)), col)
        dot((404, 30))
        lab((277, 176), "steep launch", TEAL)
        lab((223, 51), "shallow launch", RUST)
    if n == 11:
        axes(46, 34, 447, 180, "inertia", "speed")
        plot(lambda i: (46+46*i, 34+300/i), TEAL, 2.1, 8)
        for i in [3, 6]:
            x, y = 46+46*i, 34+300/i
            line((x, 34), (x, y), LIGHT)
            line((46, y), (x, y), LIGHT)
            dot((x, y))
            lab((x, 17), str(i))
            lab((31, y-4), str(6//i))
        lab((326, 148), "angular momentum = 6", TEAL, 14)
    if n == 17:
        for y, a, offset, col in [(137, 550, 0, TEAL), (64, 570, 20, RUST)]:
            lab((57, y-4), "observed" if offset else "original", col)
            line((109, y), (425, y), LIGHT, 1.8)
            for x, label in [(121, "450 Hz"), (335+offset*2.14, f"{a} Hz")]:
                dot((x, y), col)
                lab((x, y+11), label, col)
        lab((121, 21), "recession")
        lab((364, 21), "approach")
        lab((238, 181), "approach error = +20 Hz", RUST, 14)
    if n == 25:
        for cx, v, t in [(115, 0, "A"), (235, 3, "B"), (355, 9, "C")]:
            g.rect(cx-20, 34, 40, 15*v, TEAL)
            lab((cx, 54 if v == 3 else 43+15*v), f"{v} V", "#FFFFFF" if v == 3 else TEAL)
            lab((cx, 14), t)
        line((32, 34), (440, 34))
        line((35, 94), (435, 94), RUST, 2)
        lab((131, 105), "final voltage = 4 V", RUST)
    if n == 32:
        axes(42, 30, 436, 180, "time", "flux")
        for y, col, t in [(48, TEAL, "true"), (107, RUST, "offset")]:
            a, b = (94, y), (359, y+64)
            line(a, b, col, 2.6)
            dot(a, col)
            dot(b, col)
            lab((399, y+60), t, col)
            line((94, y), (359, y), LIGHT)
            line((359, y), b, col)
    if n == 37:
        axes(72, 26, 390, 181, "x", "time")
        plot(lambda x: (72+30*x, 26+30*math.hypot(x, 4)), TEAL, 0, 4)
        line((72, 26), (222, 176), LIGHT)
        for x,t in [(3,5),(0,4)]:
            dot((72+30*x, 26+30*t))
            lab((48+30*x, 19+30*t), f"({t}, {x})", RUST)
        lab((316, 151), "t² − x² = 16", TEAL, 14)
        lab((315, 124), "pairs written as (t, x)")
    if n == 38:
        axes(63, 54, 437, 183, "frequency", "energy")
        line((147, 54), (414, 182), TEAL, 2.2)
        for i in range(6):
            line((75+i*12, 19.48+i*5.753), (81+i*12, 22.36+i*5.753), RUST)
        for x, t in [(216, "(a, x)"), (358, "(b, y)")]:
            y = 54+(x-147)*128/267
            dot((x, y))
            lab((x-19, y+11), t)
        lab((162, 34), "threshold", RUST)
        lab((340, 75), "slope = (y − x)/(b − a)", TEAL)
    if n == 48:
        for y, cx, col, t in [(124, 166, TEAL, "earlier"), (38, 315, RUST, "later")]:
            line((45, y), (429, y), LIGHT)
            plot(lambda x: (x, y+52*math.exp(-((x-cx)/43)**2)), col, 45, 429)
            dot((cx, y+52), col)
            lab((72, y+19), t, col)
        lab((345, 160), "same signal", INK, 14)
        lab((388, 16), "position")
    (DIR / f"figure-{n}.svg").write_text("\n".join(g.svg + ["</svg>"]) + "\n", encoding="utf-8")


class Book:
    def __init__(self):
        self.pdf = Canvas(str(PDF), pagesize=(W, H), invariant=1, pageCompression=1)
        self.pdf.setAuthor("AItoBit")
        self.pdf.setTitle("Physics in Lean 4 | From measurement to matter")
        self.pdf.setSubject("Mathematical models, worked problems and formal proofs")
        self.page = 0

    def box(self, x, y, w, h, color):
        self.pdf.setFillColor(HexColor(color))
        self.pdf.rect(x, y, w, h, fill=1, stroke=0)

    def text(self, x, y, s, font="Body", size=12, color=INK, align="left"):
        w = width(s, font, size)
        x -= w*(1 if align == "right" else .5 if align == "center" else 0)
        if x < 20 or x+w > W-20 or y < 15:
            raise ValueError((self.page, x, y, s))
        self.pdf.setFillColor(HexColor(color))
        for f, chunk, z in runs(s, font, size):
            self.pdf.setFont(f, z)
            self.pdf.drawString(x, y, chunk)
            x += width(chunk, f, z)

    def goto(self, n, x, y, w, h=18):
        self.pdf.linkRect("", f"p{n}", (x, y-4, x+w, y+h-4), relative=0, thickness=0)

    def start(self, band, name, outline=True):
        if self.page:
            self.pdf.showPage()
        self.page += 1
        self.pdf.bookmarkPage(f"p{self.page}")
        if outline:
            self.pdf.addOutlineEntry(name, f"p{self.page}", 0, False)
        self.text(L, 802, band.upper(), "SansB", 10.5, TEAL)
        self.text(R, 802, "PHYSICS IN LEAN 4", "SansB", 10, MUTED, "right")
        self.box(L, 790, R-L, 1, LIGHT)
        self.box(L, 53, R-L, .8, LIGHT)
        for x,s,p in [(L,"Contents",3),(143,"Study routes",2),(249,"Verification",159),(360,"Index",160)]:
            self.text(x, 32, s, "SansB", 10.8, TEAL)
            self.goto(p,x,32,78)
        self.text(R, 32, f"{self.page:03}", "SansB", 12, INK, "right")
        self.text(L, 745, name, "Body", min(27, 27*(R-L)/width(name,"Body",27)))
        self.y = 708

    def para(self, s, font="Body", size=12.4, color=INK, after=13, lead=1.35):
        for line in flow(s, R-L, font, size):
            self.text(L, self.y, line, font, size, color)
            self.y -= size*lead
        self.y -= after

    def label(self, s, col=TEAL):
        self.para(s,"SansB",13.5,col,3,1.3)

    def code(self, e, size=10.35, leading=13.2):
        lines = e["code"].splitlines()
        size = min(size, (R-L-22)/max(width(t, "Mono", 1) for t in lines))
        self.box(L,self.y-leading*(len(lines)-1)-8,R-L,leading*len(lines)+9,PAPER)
        for line in lines:
            self.text(L+10,self.y,line,"Mono",size)
            self.y -= leading
        self.y -= 16

    def finish(self):
        if self.y < 48:
            raise ValueError(f"Check bottom margin on p. {self.page} ({self.y})")

    def front(self, guide, units):
        self.page = 1
        c = self.pdf
        c.bookmarkPage("p1")
        c.addOutlineEntry("Physics in Lean 4","p1",0)
        self.box(0,0,W,H,INK)
        self.text(L,772,"AItoBit     /     MATHEMATICAL PHYSICS                                     YEAR ONE", "SansB",13,"#95DED1")
        self.text(L,649,"Physics in","Body",69,"#FFFFFF")
        self.text(L,569,"Lean 4","Body",69,"#FFFFFF")
        self.text(L,509,"From measurement to matter","Sans",25,"#A5DFDA")
        self.box(L,224,R-L,1,"#86AAAA")
        for k in range(12):
            q = (k+2)/16
            c.setStrokeColor(HexColor(["#4D8A93","#8DCBC1","#F1AD7C"][k%3]))
            c.setLineWidth(1.45)
            end = L+492*2*math.sqrt(q*(1-q))
            c.bezier(L,224,L+(end-L)/3,224+300*q,L+2*(end-L)/3,224+300*q,end,224)
        self.text(L,188,"At a fixed speed, which launch travels farthest?    /    Chapter 4", "Sans",13,"#C8DCDD")
        self.goto(16,L,188,464)
        self.text(L,86,"48 CHAPTERS     /     96 EXERCISES     /     8 WORKSHOPS", "SansB",14,"#FFFFFF")
        self.text(L,57,"Study routes   →", "SansB",12,"#95DED1")
        self.goto(2,L,57,125)
        self.start("Getting started", "What did the instruments tell us?")
        for s in guide[2:4]:
            self.para(s)
        for name, nums in ROUTES:
            self.label(name)
            for j, number in enumerate(nums.split()):
                x = L + j*36
                self.text(x,self.y,number,"SansB",13,INK)
                self.goto(units[int(number)-1]["page"],x,self.y,27)
            self.y -= 36
        self.label("Before you begin", RUST)
        self.para("You will need arithmetic, elementary algebra and graphs. Chapters 45–48 assume elementary differential calculus. Choose consistent units. An equation can be true as algebra and still give a meaningless reading if the measurements use incompatible units.")
        self.finish()
        for start in [0,24]:
            self.start("Contents   /   select a chapter", "Models and motion" if start == 0 else "Fields and matter")
            for u in units[start:start+24]:
                n = u["n"]
                if n in PARTS or n == 25:
                    self.label(PARTS.get(n, "Heat and electricity, continued").upper())
                self.text(L,self.y,f"{n:02}","SansB",12,TEAL)
                self.text(L+34,self.y,u["title"],"Body",12.3)
                if n in FIGURES:
                    self.text(480,self.y,"Workshop","SansB",10,RUST,"right")
                self.text(R,self.y,str(u["page"]),"SansB",12,INK,"right")
                self.goto(u["page"],L,self.y,R-L)
                self.y -= 21
            self.finish()
        for j, (s,t) in enumerate([(4,8),(8,13)]):
            self.start("Foundations   /   0"+str(j+1),guide[s][3:])
            for k, body in enumerate(guide[s+1:t]):
                self.label([["Signs and boundaries","The law comes first","From English to Lean"],
                            ["Elimination","A square measures the gap","Witnesses and induction","Rates of change"]][j][k])
                self.para(body, after=20)
            if j == 0:
                self.label("A dimensional check",RUST)
                self.para("The metre (m), second (s), kilogram (kg), ampere (A) and kelvin (K) are basic units here. Force has units of kg m/s², called newtons (N). Energy is measured in joules (J), or N m. One watt (W) is one J/s. Charge in coulombs (C) equals current times time, and one volt (V) is one J/C. The prefixes k, m, μ and n multiply units by 1000, 0.001, one millionth and one billionth.")
                self.para("For example, the product of acceleration and displacement has units m²/s². Squared velocity can equal a multiple of that product. Velocity alone cannot.")
            else:
                self.label("How precise is the prediction?", RUST)
                self.para("Suppose a gate separation is between 9.9 and 10.1 m and the travel time is between 1.9 and 2.1 s. The smallest possible speed uses the smallest distance and longest time. The largest uses the opposite endpoints. The exact interval runs from 9.9/2.1 to 10.1/1.9 m/s. A nominal 5 m/s reading hides this uncertainty.")
            self.finish()

    def unit(self,u):
        n = u["n"]
        items = u["entries"]
        p = u["page"]
        self.start(f"Chapter {n:02}   /   {PARTS[max(k for k in PARTS if k <= n)]}", u["title"])
        assert p == self.page
        self.para(u["background"],"Sans",12.3,MUTED)
        self.para(u["question"])
        self.y -= 13
        self.box(L,self.y-14,R-L,42,PAPER)
        eq = u["formula"]
        self.text(W/2,self.y,eq,"SansB",min(15,15*(R-L-20)/width(eq,"SansB",15)),TEAL,"center")
        self.y -= 44
        for e in items[:2]:
            self.label(e["label"])
            self.para(e["prompt"], after=6)
            self.para("Proof. "+e["answer"], after=16)
        self.label("Scope",RUST)
        self.para(u["scope"],"Sans",12,MUTED,after=3)
        self.finish()
        self.start(f"Chapter {n:02}   /   Worked problems", "Practice and solutions",False)
        example = items[2]
        self.label(example["label"])
        self.para(example["prompt"],after=5)
        self.para("Solution. "+example["answer"],after=18)
        for e in items[3:5]:
            self.label(e["label"])
            self.para(e["prompt"],after=15)
        self.box(L,self.y+4,R-L,1,LIGHT)
        self.y -= 16
        self.label("Hints",RUST)
        for j,e in enumerate(items[3:5],1):
            self.para(f"{j}.  {e['hint']}","Sans",12.3,MUTED,after=7)
        self.y -= 6
        self.label("Solutions")
        for j,e in enumerate(items[3:5],1):
            self.para(f"{j}.  {e['answer']}",after=9)
        self.finish()
        self.start(f"Chapter {n:02}   /   Formal proofs", "Lean 4   ·   "+u["ns"],False)
        self.text(R,746,"Back to the model","SansB",11,TEAL,"right")
        self.goto(p,R-110,746,110)
        lead = min(15,446/sum(len(e["code"].splitlines()) for e in items[:5]))
        for e in items[:5]:
            self.text(L,self.y,e["label"],"SansB",12,TEAL)
            self.y -= 25
            self.code(e,10.8,lead)
        self.finish()
        if n in FIGURES:
            e = items[5]
            self.start(e["label"].split(" · ")[0]+f"   /   Chapter {n:02}", e["title"])
            self.pdf.saveState()
            self.pdf.translate(88,539)
            self.pdf.scale(.90,.90)
            diagram(self.pdf,n)
            self.pdf.restoreState()
            self.y = 518
            self.para(FIGURES[n],"Sans",11.4,MUTED)
            self.para(e["prompt"])
            self.para("Hint. "+e["hint"],"Sans",12,TEAL)
            self.para("Solution. "+e["answer"])
            self.y -= 10
            self.code(e,10.4,13.3)
            self.finish()

    def back(self,units):
        self.start("Verification", "What did Lean check?")
        for title, body in [
            ("The 248 statements","Each of the 48 chapters has five named results. Eight workshops add a sixth result to their chapters. Read a declaration from left to right. Its variables and hypotheses come before the conclusion. Lean checks the deduction for every input satisfying those hypotheses. It does not measure nature or test the quality of an approximation."),
            ("Reading a proof","A rewrite with rw replaces one side of an equality by the other. The tactic ring collects polynomial terms, field_simp clears denominators, and norm_num evaluates numerical expressions. Linear arithmetic uses linarith. Its nonlinear relative nlinarith can also use products and squares. The tactic omega handles integer and natural number constraints."),
            ("Reproducing the check","Use the repository’s pinned Lean 4.36.0 and Mathlib. Run these commands from the root of AItoBit/math-books after installing Lean, Lake and Python. The last command asks Lean for every type and its transitive axiom dependencies, then compares them with the saved report."),
        ]:
            self.label(title)
            self.para(body)
        for command in ["lake exe cache get","lake build MathBooks.Physics","python3 tools/physics.py"]:
            self.para(command,"Mono",11,TEAL,after=5)
        self.y -= 8
        self.para("The standard foundations allowed here are propositional extensionality, classical choice and quotient soundness. A physical assumption occurs as an explicit condition or as a chosen model. The report lists each result separately.")
        for label,url in [("Open the proof index and checksums",SITE+"verification/Physics/"),
                          ("Read by chapter and download the Lean files",SITE+"read/physics/"),
                          ("Inspect the full source","https://github.com/AItoBit/math-books/blob/main/MathBooks/Physics.lean")]:
            self.pdf.linkURL(url,(L,self.y-4,R,self.y+14),relative=0,thickness=0)
            self.label(label)
        self.finish()
        for start in range(0,48,12):
            self.start("Proof index   /   Names follow the chapter namespace", f"Chapters {start+1}–{start+12}")
            for u in units[start:start+12]:
                self.text(L,self.y,f'{u["n"]:02}    {u["ns"]}    /    {u["title"]}',"SansB",12.5,TEAL)
                self.goto(u["page"],L,self.y,412)
                self.text(R,self.y,f'p. {u["page"]+2}',"SansB",12,TEAL,"right")
                self.goto(u["page"]+2,R-48,self.y,48)
                self.y -= 17
                names = "  ".join(e["name"].split(".")[1] for e in u["entries"])
                self.text(L,self.y,names,"Mono",min(10,10*(R-L)/width(names,"Mono",10)),MUTED)
                self.goto(u["page"]+2,L,self.y,R-L)
                self.y -= 31
            self.para("Select a title for the model or the page number for the proofs. Names follow the order of the lemma, theorem, example and two exercises. A sixth name refers to the workshop printed on the following page.","Sans",11.7,MUTED)
            self.finish()
        assert self.page == PAGES
        self.pdf.save()


if __name__ == "__main__":
    fonts(Path(sys.argv[1]))
    _, guide, units = manuscript()
    book = Book()
    book.front(guide, units)
    for unit in units:
        book.unit(unit)
    book.back(units)
