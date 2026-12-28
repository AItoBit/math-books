"""Rebuild the English study editions. Requires reportlab and a directory of TTFs.

Run python tools/print_courses.py FONT_DIRECTORY after editing the literate sources.
The required fonts are Source Serif 4, Source Sans 3 and JuliaMono.
"""
from functools import lru_cache
from pathlib import Path
from curves_figures import LIMITS
import json
import hashlib
import re
import sys
import textwrap

from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics, ttfonts
from reportlab.pdfbase.ttfonts import TTFont
from third_year import ROOT, inventory
from applied_notes import NOTES
from fourier_figures import PAGE_SCOPE
from third_year_figures import plates, FIGURES, drawing, SEA, RUST, INK, GRID

W, H = 612, 864
LEFT, RIGHT = 55, 557
WIDTH = RIGHT - LEFT
BODY, SANS, BOLD, TITLE, MONO = "Body", "Sans", "Bold", "Title", "Mono"
LIGHT = "#eef5f4"
DIM = "#496470"

def unicode_cmap(original):
    """Emit UTF-16BE surrogate pairs when ReportLab writes raw non-BMP codepoints."""
    def corrected(fontname, subset):
        cmap = original(fontname, subset)
        for i, cp in enumerate(subset):
            if cp > 0xFFFF:
                pair = chr(cp).encode("utf-16-be").hex().upper()
                cmap = cmap.replace(f"<{i:02X}> <{cp:04X}>", f"<{i:02X}> <{pair}>")
        return cmap
    return corrected


def fonts(folder):
    for key, file in [(BODY,"SourceSerif4-Regular"), (TITLE,"SourceSerif4-Semibold"),
                      (SANS,"SourceSans3-Regular"), (BOLD,"SourceSans3-Semibold"),
                      (MONO,"JuliaMono-Regular")]:
        pdfmetrics.registerFont(TTFont(key, str(folder / (file+".ttf"))))


@lru_cache(maxsize=12000)
def runs(text, font):
    pieces = []
    chars = pdfmetrics.getFont(font).face.charWidths
    for ch in text:
        use = font if ord(ch) in chars else MONO
        if ord(ch) not in pdfmetrics.getFont(use).face.charWidths:
            raise ValueError(f"Missing glyph {ch}")
        if pieces and pieces[-1][0] == use:
            pieces[-1][1] += ch
        else:
            pieces.append([use,ch])
    return pieces


@lru_cache(maxsize=16000)
def width(text, font, size):
    return sum(pdfmetrics.stringWidth(s, f, size) for f,s in runs(text,font))


def wrap(text, font, size, maximum=WIDTH):
    line = ""
    space = width(" ", font, size)
    used = 0
    for word in text.split():
        length = width(word, font, size)
        if length > maximum:
            raise ValueError(word)
        if line and used + space + length > maximum:
            yield line
            line,used = "",0
        if line:
            line += " "
            used += space
        line += word
        used += length
    if line:
        yield line


TOPOLOGY_SCOPE = [
    "Arbitrary sets and functions",
    "No separation assumption",
    "Hausdorff only where indicated",
    "Countable local bases suffice for the sequence test",
    "Product topology and choice",
    "Separation and cover hypotheses vary",
    "Metric completeness where stated",
    "Dimension via finite open covers",
    "Pay attention to empty index sets",
    "Boundary in the ambient space",
    "Joint and separate continuity differ",
    "Connected includes nonempty",
    "Only finitely many coordinates constrained",
    "Real normed spaces for the path examples",
    "Components taken in the indicated space",
    "Surjectivity is part of quotient",
    "Uniform radii and attained extrema",
]

TOPOLOGY_TOPICS = {
    "Antipodal values": "antipodalValues", "Baire category": "completeBaire",
    "Basis, local criterion": "localBasisTest", "Boundary and interior": "boundaryRules",
    "Cantor diagonal argument": "diagonalObstruction", "Closed maps": "closedFromCompact",
    "Closure by sequences": "sequentialClosure", "Closure via neighborhoods": "closureByBasis",
    "Compact products (Tychonoff)": "compactProduct", "Compactness in metric spaces": "compactCriterion",
    "Completeness": "closedComplete", "Completion": "completionProperties",
    "Components": "componentPartition", "Connected products": "allConnectedProducts",
    "Connected unions": "connectedStar", "Continuous images": "connectedImage",
    "Countable dense sets": "countableSample", "Countable obstructions to paths": "avoidCountable",
    "Dense range and uniqueness": "uniqueContinuation", "Diagonal and separation": "diagonalTest",
    "Dimension zero": "clopenBasis", "Equalizers": "agreementClosed",
    "Extreme values": "extremePair", "Fibers and descent": "quotientDescent",
    "Finite coordinate changes": "denseChanges", "Fixed points on an interval": "intervalFixedPoint",
    "Fixed points, lost endpoint": "moveTowardOne", "Hausdorff targets": "inverseFromCompact",
    "Homeomorphisms": "affineHomeomorphism", "Images and preimages": "roundTrips",
    "Intermediate values": "betweenValues", "Interior and complement": "interiorTests",
    "Inverse continuity, failure": "discreteLineFailure", "Lebesgue number": "commonRadius",
    "Lindelöf property": "countableSubcover", "Local connectedness": "localComponentTest",
    "Local finiteness": "closeUnion", "Metrization (Urysohn)": "countableMetrization",
    "Nearest point": "nearestOutside", "Normal subgroups": "normalIdentityComponent",
    "Open covers and refinements": "metricRefinements", "Order convexity": "orderConvexTest",
    "Pasting, closed cover": "pasteClosedPieces", "Pasting, open cover": "openPasting",
    "Path components": "pathPartition", "Projection as quotient": "projectionQuotient",
    "Punctured spaces": "puncturedPaths", "Quotient and connectedness": "connectedQuotientSource",
    "Quotient continuity": "quotientContinuity", "Rational numbers": "rationalPieces",
    "Separate continuity": "jointFailure", "Subspaces": "closedTransitivity",
    "Tube lemma": "openTube", "Ultrafilter criterion": "compactByUltrafilters",
    "Uniform continuity": "uniformOnCompactSpace", "Uniform convergence": "uniformLimit",
    "Uniformity, counterexample": "squaresFailGlobally", "Urysohn separation": "separateByFunction",
}


EQUATIONS_SCOPE = {
    1: "global real solutions", 2: "logistic profile and local signs",
    3: "fixed coefficients p and q", 4: "finite order", 5: "formal coefficients",
    6: "absolute integrability", 7: "finite real system", 8: "scalar stability",
    9: "pointwise energy laws", 10: "single modes", 11: "closed interval",
    12: "affine fields", 13: "constant rates", 14: "stated test domains",
    15: "trial families", 16: "specified force laws", 17: "continuous coefficients",
    18: "unit oscillator", 19: "local and global existence",
}


class Book:
    def __init__(self, module, info):
        self.module, self.info = module,info
        self.title = info["title"]
        self.tag = f'YEAR 3    /    SEMESTER {info["semester"]}'
        self.chapters = info["chapters"]
        self.pages = []
        self.starts, self.scope, self.results = {},{},{}
        self.ch = 0
        self.edition = module in ("Numerical","Operations")
        self.diagrams = plates(module)
        self.practice = []
        self.seen = {}
        self.constructions = {}
        self.loops_practice = {}
        self.sec = "Reading routes"

    def new(self):
        self.pages.append((self.ch,self.sec,[]))
        self.y = 74

    def need(self,h):
        if self.y+h > {"Loops": 785, "Inference": 783}.get(self.module, 800):
            self.new()

    def emit(self,*op):
        self.pages[-1][2].append(op)

    def text(self,x,y,s,f=SANS,z=10,c=INK):
        if x+width(s,f,z) > W-34 or x < 30 or y > H-20:
            raise ValueError((x,y,s))
        self.emit("text",x,y,s,f,z,c)

    def para(self,text):
        if not text:
            return
        text = " ".join(text.split())
        mat = re.match(r"^(Lemma|Theorem|Exercise|Example|Solution|Proof|Scope|Hint|Workshop|Definition|Corollary|Reading routes|Conventions|Prerequisites|Notation|Proposition)\. ",text)
        if self.module == "Loops" and not mat:
            mat = re.match(r"^(Reading note)\. ",text)
        tag = mat[1] if mat else ""
        if tag:
            text = text[mat.end():]
        tone = RUST if tag in {"Hint","Workshop","Exercise"} else SEA
        lines = list(wrap(text,BODY,11.6,WIDTH-14))
        height = 15.6*len(lines)+(16 if tag else 0)+10
        # Keep each final application with its proof and scope note.
        if self.module == "Curves":
            if self.ch == 6 and (tag == "Theorem" and "Euclidean speed" in text
                                 or tag == "Exercise" and "escape to infinity" in text):
                self.need(704)
            if self.ch == 10 and tag == "Exercise":
                self.need(525)
        if (self.edition or self.module == "Topology") and tag in {"Hint","Theorem","Exercise","Lemma","Workshop","Example"}:
            self.need(min(height+56,565))
        else:
            reserve = 0
            if self.module == "Fourier":
                reserve = {"Exercise": 105, "Workshop": 105, "Hint": 62,
                           "Lemma": 62, "Theorem": 62, "Example": 62, "Corollary": 62}.get(tag, 0)
            self.need(min(height + reserve, 565))
        if self.module == "Loops" and tag in {"Exercise", "Workshop"}:
            self.loops_practice.setdefault(self.ch, []).append((tag, len(self.pages)))
        if tag == "Scope":
            self.scope[self.ch] = len(self.pages)
        if tag:
            label = tag.upper()
            if (self.edition or self.module == "Topology") and tag in {"Exercise","Workshop","Solution","Hint"}:
                if tag in {"Exercise","Workshop"}:
                    self.seen[self.ch] = self.seen.get(self.ch,0)+1
                    self.practice.append([len(self.pages),self.y])
                if tag == "Solution":
                    self.practice[-1].extend([len(self.pages),self.y])
                label += f"  {self.ch}.{self.seen[self.ch]}"
            self.text(LEFT,self.y,label,BOLD,10.4,tone)
            self.y += 16
        for line in lines:
            self.need(16)
            self.text(LEFT,self.y,line,BODY,11.6)
            self.y += 15.6
        self.y += 8 if self.module == "Fourier" else 10

    def code(self,text):
        if not self.ch or not text.strip():
            return
        text = re.sub(r"^--.*\n?", "", text.strip(), flags=re.M)
        if not text.strip() or re.fullmatch(r"(end[^\n]*\s*)+",text):
            return
        # Give long proofs more room in the finite-experiments edition.
        larger = self.module == "Inference"
        step, size, limit = (13, 9.2, 89) if larger else (12, 8.05, 100)
        if self.module == "Fourier":
            step = 11.4
        lines = []
        for line in text.splitlines():
            lines.extend(textwrap.wrap(line, width=limit, subsequent_indent="    ",
                                       replace_whitespace=False, drop_whitespace=True,
                                       break_on_hyphens=False) or [""])
        for j in range(0,len(lines),54):
            block = lines[j:j+54]
            self.need(step*len(block)+(14 if self.module == "Fourier" else 22))
            self.emit("box",LEFT-6,self.y-11,WIDTH+12,len(block)*step+10,LIGHT)
            self.y += 2
            for line in block:
                name = re.match(r"^(?:theorem|lemma) ([^\s(:{]+)",line)
                obj = re.match(r"^(?:noncomputable )?(?:def|abbrev|inductive) ([^\s(:{]+)", line)
                if self.module == "Loops" and obj:
                    self.constructions[obj[1]] = len(self.pages)
                if name:
                    self.results[name[1]] = len(self.pages)
                self.text(LEFT+2,self.y,line,MONO,size,SEA if name else INK)
                self.y += step
            self.y += 17

    def figure(self):
        key,title,caption = self.diagrams[self.ch]
        number = list(self.diagrams).index(self.ch)+1
        self.need(225)
        self.text(LEFT,self.y,f"FIGURE  {number}     /     "+title.upper(),BOLD,10,SEA)
        self.emit("figure",self.y+8,key)
        self.y += 169
        for line in wrap(caption,SANS,10.6,WIDTH-10):
            self.text(LEFT,self.y,line,SANS,10.6,DIM)
            self.y += 14
        self.y += 18

    def layout(self):
        self.new()
        self.new()
        self.new()
        self.text(LEFT,91,"Reading routes",TITLE,25)
        self.y = 125
        src = (ROOT / "MathBooks" / (self.module+".lean")).read_text(encoding="utf-8")
        blocks = re.split(r"/-!(.*?)-/",src,flags=re.S)
        for idx,block in enumerate(blocks):
            if idx%2 == 0:
                for chunk in re.split(r"\n\n+",block.strip()):
                    self.code(chunk)
                continue
            paragraphs = re.split(r"\n\s*\n",block.strip())
            if self.module == "Inference" and self.ch and not block.strip().startswith("##"):
                # Measure the actual typeset argument and its code before deciding
                # whether to keep them on the same page. Discard the trial layout.
                from copy import copy
                trial = copy(self)
                trial.pages, trial.results, trial.scope = [], {}, {}
                trial.new()
                for paragraph in paragraphs:
                    trial.para(paragraph)
                for chunk in re.split(r"\n\n+",blocks[idx+1].strip()):
                    trial.code(chunk)
                if len(trial.pages) == 1 and (trial.y <= 610 or "Scope." in block):
                    self.need(trial.y - 74 - 5)
            for j,part in enumerate(paragraphs):
                if self.module == "Loops" and re.match(r"^(Theorem|Exercise|Example|Lemma|Workshop|Proposition|Corollary)\. ",part):
                    # Reserve enough space for a short argument and its Lean listing.
                    group = []
                    for para in paragraphs[j:]:
                        if group and re.match(r"^(Theorem|Exercise|Example|Lemma|Workshop|Proposition|Corollary)\. ", para):
                            break
                        group.append(para)
                    height = sum(26 + 15.6*len(list(wrap(para, BODY, 11.6, WIDTH-14))) for para in group)
                    if len(group) + j == len(paragraphs):
                        code = blocks[idx+1].strip()
                        extra = 12 * sum(max(1, (len(l)+94)//95) for l in code.splitlines()) + 26
                        if height + extra <= 490:
                            height += extra
                    if height > 485:
                        height = 60 + sum(26 + 15.6*len(list(wrap(para, BODY, 11.6, WIDTH-14))) for para in group[:2])
                    self.need(min(height, 485))
                if part.startswith("# "):
                    continue
                if part.startswith("## "):
                    self.ch += 1
                    self.sec = self.chapters[self.ch-1]["heading"]
                    self.new()
                    self.starts[self.ch] = len(self.pages)
                    self.text(LEFT,86,f"CHAPTER   /   {self.ch:02}",BOLD,11,RUST)
                    self.y = 119
                    for ln in wrap(self.sec,TITLE,23):
                        self.text(LEFT,self.y,ln,TITLE,23)
                        self.y += 28
                    self.y += 8
                    if self.ch in self.diagrams:
                        self.figure()
                else:
                    self.para(part)
        assert len(self.starts)==len(self.scope)==len(self.chapters)
        assert set(self.results) == {n for c in self.chapters for n in c["names"]}
        self.ch = 0
        for q, y, a, z in self.practice:
            for start, top, end, label in [(q, y, a, "Solution"), (a, z, q, "Question")]:
                self.pages[start-1][2].extend([
                    ("text", RIGHT-97, top, f"{label}   /   p. {end}", SANS, 9.4, DIM),
                    ("link", RIGHT-101, top-11, 99, 14, end)])
        if self.module == "Topology":
            self.sec = "Subject index"
            self.subjects = len(self.pages) + 1
            self.new()
            self.text(LEFT,94,"Subject index",TITLE,25)
            self.text(LEFT,123,"Choose a topic to open its proof. The Lean names follow on the next page.",SANS,11,DIM)
            for i,(term,name) in enumerate(sorted(TOPOLOGY_TOPICS.items())):
                x,y = LEFT + (i // 30)*256, 161 + (i % 30)*20
                self.text(x,y,term,BODY,11.2)
                self.text(x+220,y,str(self.results[name]),BOLD,10.5,SEA)
                self.emit("link",x,y-13,241,18,self.results[name])
        if self.module == "Equations":
            self.sec = "Subject index"
            self.subject = len(self.pages)+1
            self.new()
            self.text(LEFT,94,"Subject index",TITLE,25)
            self.text(LEFT,123,"Choose a topic to return to its chapter. The next pages index the Lean proofs.",SANS,11,DIM)
            topics = [
                ("Affine equation", 1), ("Attraction and repulsion", 12),
                ("Backward Euler, singular step", 8), ("Boundary resonance", 18),
                ("Characteristic polynomial", 3), ("Cooling", 13),
                ("Damping", 9), ("Derivative list", 4), ("Direction field", 12),
                ("Dirichlet data", 10), ("Eigenvector", 7), ("Energy conservation", 16),
                ("Euler equation for powers", 15), ("Extinction time", 13),
                ("Finite lifetime", 19), ("Flux", 11), ("Formal series", 5),
                ("Gaussian integral", 14), ("Half-life", 13), ("Heat equation", 10),
                ("Heun method", 8), ("Initial data", 1), ("Integrating factor", 2),
                ("Lagrange identity", 11), ("Laplace transform", 6),
                ("Linear response", 17), ("Lipschitz bound", 19), ("Logistic growth", 2),
                ("Lyapunov function", 9), ("Orthogonality", 11), ("Oscillator", 18),
                ("Pendulum", 16), ("Picard iteration", 19), ("Residual", 14),
                ("Robin conditions", 11), ("Stability interval", 8),
                ("Superposition", 3), ("Uniqueness for variable rates", 17),
                ("Wave equation", 16), ("Zero frequency", 10)]
            for j,(topic,chapter) in enumerate(topics):
                x,y = LEFT + 259*(j//20), 163 + 30*(j%20)
                self.text(x,y,topic,BODY,11.8)
                self.text(x+214,y,str(self.starts[chapter]),BOLD,11,SEA)
                self.emit("link",x,y-16,236,23,self.starts[chapter])
        if self.module == "Loops":
            self.loops_reference()
        self.sec = "Declaration index"
        self.idx = len(self.pages)+1
        sheets = (len(self.results)+67)//68
        rows = (len(self.results)+2*sheets-1)//(2*sheets)
        for i,(n,p) in enumerate(sorted(self.results.items(),key=lambda t:t[0].lower())):
            j = i % (rows * 2)
            if j == 0:
                self.new()
                self.text(LEFT,94,"Declaration index",TITLE,25)
                self.text(LEFT,123,"Select a Lean name to jump to its statement and proof.",SANS,11,DIM)
                self.text(RIGHT-55,94,f"{i//(rows*2)+1} / {sheets}",BOLD,12,SEA)
            x,y = LEFT+256*(j//rows),154+18*(j%rows)
            z=min(8.7,210/width(n,MONO,1))
            self.text(x,y,n,MONO,z,SEA)
            self.text(x+221,y,str(p),BOLD,10)
            self.emit("link",x,y-12,239,17,p)
        if self.module == "Inference":
            self.sec = "Subject index"
            self.subject = len(self.pages)+1
            self.new()
            self.text(LEFT,94,self.sec,TITLE,25)
            self.text(LEFT,124,"Select a topic to go to its mathematical argument and formal proof.",SANS,11,DIM)
            topics = [
                ("Analysis of variance", "lab_anova"), ("Bayes’ rule", "test_posterior"),
                ("Bernoulli moments", "bernoulli_moments"), ("Bias and variance", "pair_risk_decomposition"),
                ("Binomial recognition", "recognize_binomial_pair"), ("Calibration", "lab_calibration"),
                ("Conditional distribution", "pair_conditional_order"), ("Confidence level", "trial_confidence"),
                ("Consistency", "risk_uniform_cutoff"), ("Covariance", "count_variance"),
                ("Curvature", "line_second_difference"), ("Identifiability", "recover_prevalence"),
                ("Independence", "binary_independence"), ("Least squares", "line_unique_fit"),
                ("Likelihood factorization", "pair_count_factorization"), ("Mean squared error", "pair_risk_split"),
                ("Pooling", "pair_pooling_gain"), ("Power", "most_powerful_pair"),
                ("Randomized test", "quarter_randomization"), ("Residuals", "line_normal_equations"),
                ("Sample variance", "pair_sample_variance"), ("Sufficiency", "first_observation_insufficient"),
                ("Tail bound", "risk_tail_bound"), ("Weighted average", "mean_affine"),
            ]
            for j,(topic,name) in enumerate(topics):
                y=162+26*j
                page=self.results[name]
                self.text(LEFT,y,topic,BODY,11.8)
                self.text(282,y,name,MONO,9,SEA)
                self.text(RIGHT-20,y,str(page),BOLD,11,RUST)
                self.emit("link",LEFT,y-15,WIDTH,24,page)
        self.sec = "Verification"
        self.new()
        self.ver = len(self.pages)
        self.text(LEFT,94,"Verification",TITLE,25)
        self.y = 138
        self.para(f"This volume contains {len(self.results)} named results in {len(self.chapters)} chapters. The shaded blocks reproduce the Lean declarations and their proofs. The English arguments explain the mathematics. Lean checks the formal statements, including every explicit assumption, with the imported library.")
        if self.module == "Loops":
            self.para(f"The subject guide lists {len(self.constructions)} constructions separately. The audit checks these too. The product and circle isomorphisms are constructions, so they contribute no extra theorems to the headline total.")
        self.para("In the project root run the following commands. The first fetches compiled dependencies. The second checks the library. The third asks Lean to list axiom dependencies for every indexed result across both semesters.")
        for cmd in ["lake exe cache get","lake build","python tools/third_year.py"]:
            self.text(LEFT,self.y,cmd,MONO,10,SEA)
            self.y+=18
        self.y+=13
        self.para("The report is written to .lake/build/third-year.json. It records individual results and their dependencies. The check allows only propext, Classical.choice and Quot.sound. Mathematical equivalence between prose and Lean still requires reading both statements.")
        self.para("Scope. The index counts named results in this edition. Definitions, illustrations and explanatory prose are outside the count. The chapter notes identify restrictions such as a special domain, regularity condition or finite model.")
        if self.module == "Curves":
            self.para("Reading note. A time derivative and a coordinate derivative can look alike. In Chapter 16, compare the given radial slope d with the derivative of the time signal g. The factor p in the chain rule is exactly what makes the conservation proof work. In Chapter 17 the final integral is a weighted parameter integral for each displayed metric.")
        self.text(LEFT,self.y,"SOURCE MODULE",BOLD,10,RUST)
        self.text(LEFT,self.y+20,"MathBooks/"+self.module+".lean",MONO,10.4)
        self.text(LEFT,self.y+41,"Lean 4.36.0    /    Mathlib v4.36.0    /    Verso v4.36.0",SANS,11)
        if self.edition:
            self.y += 88
            self.para("Reading the report. Find a result in the alphabetical index, follow its page number and compare the assumptions with the English statement. In particular, check the domain of every variable. The web index gives the dependencies from the published build. To check a different revision, run the commands above on that revision.")
            self.para("The exercises and workshops share a sequence of numbers within each chapter. Follow a solution link to its page and the question link to return. The chapter scope link in the footer gives the conditions to carry forward.")
            self.text(LEFT,self.y+10,"READ ONLINE",BOLD,10,RUST)
            for i, (name,url) in enumerate([("Reader", "read/"+self.module.lower()+"/"), ("Verso", "MathBooks/"+self.module+"/"), ("Proof index", "verification/#"+self.module)]):
                x = LEFT+140*i
                self.text(x,self.y+32,name,SANS,12,SEA)
                self.emit("web",x,self.y+18,100,21,"https://aitobit.github.io/math-books/"+url)
        if self.module == "Equations":
            self.y += 95
            self.para("Each chapter links to its scope note in the footer. For an example of a dependency chain, begin with the integrating factor in Chapter 2. Chapter 17 turns it into a uniqueness theorem. Chapter 19 uses that theorem to rule out a global solution of a nonlinear equation.")
            self.text(LEFT,self.y,"ONLINE EDITION AND PROOF REPORT",BOLD,10,RUST)
            self.text(LEFT,self.y+21,"aitobit.github.io/math-books/read/equations/",SANS,11,SEA)
            self.text(LEFT,self.y+40,"aitobit.github.io/math-books/verification/#Equations",SANS,11,SEA)
            for offset, path in [(21, "read/equations/"), (40, "verification/#Equations")]:
                self.emit("web", LEFT, self.y+offset-12, 280, 15, "https://aitobit.github.io/math-books/"+path)
        if self.module == "Loops":
            self.y += 74
            self.para("To check this volume alone after fetching dependencies, run lake build MathBooks.Loops. For a full audit use the commands above. If you have only this PDF, follow the source link to obtain the repository.")
            self.text(LEFT,self.y,"Open the source module",BOLD,11,SEA)
            self.emit("web",LEFT,self.y-13,158,17,"https://github.com/AItoBit/math-books/blob/main/MathBooks/Loops.lean")
            self.text(240,self.y,"Inspect the axiom report",BOLD,11,SEA)
            self.emit("web",240,self.y-13,160,17,"https://aitobit.github.io/math-books/verification/#Loops")
            self.y+=31
            self.text(LEFT,self.y,"Source SHA-256   "+hashlib.sha256(src.encode()).hexdigest(),MONO,8.25,DIM)
            for dep in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
                if dep["name"] in ("mathlib", "verso"):
                    self.y+=15
                    self.text(LEFT,self.y,dep["name"].ljust(16)+dep["rev"],MONO,8.25,DIM)
            assert self.y < 800 and len(self.pages) == self.ver
        self.sec = "Contents"
        self.pages[1]=(0,self.sec,self.pages[1][2])
        rest = self.pages[2:]
        self.pages = self.pages[:2]
        self.text(LEFT,99,"Contents",TITLE,27)
        self.text(LEFT,138,"Select a chapter or use the PDF bookmarks to navigate.",SANS,11,DIM)
        rows=[("","Reading routes",3)]+[(f"{n:02}",self.chapters[n-1]["heading"],p) for n,p in self.starts.items()]
        if self.module == "Topology":
            rows.append(("", "Subject index", self.subjects))
        if self.module == "Equations":
            rows.append(("","Subject index",self.subject))
        if self.module == "Loops":
            rows.extend([("", "Practice by chapter", self.work), ("", "Subjects and constructions", self.guide)])
        rows.extend([("","Declaration index",self.idx),("","Verification",self.ver)])
        if self.module == "Inference":
            rows.insert(-1, ("","Subject index",self.subject))
        for i,(label,title,page) in enumerate(rows):
            y=185+i*min(39, 585 // (len(rows)-1))
            self.emit("box",LEFT,y-22,WIDTH,.7,GRID)
            self.text(LEFT,y,label,BOLD,12,RUST)
            self.text(LEFT+38,y,title,BODY,min(13,425/width(title,BODY,1)))
            self.text(RIGHT-20,y,str(page),BOLD,12,SEA)
            self.emit("link",LEFT,y-18,WIDTH,min(30, 585 // (len(rows)-1)),page)
        self.pages+=rest
        self.pages[0]=(0,self.title,self.pages[0][2])

    def loops_reference(self):
        self.sec = "Practice by chapter"
        self.new()
        self.work = len(self.pages)
        self.text(LEFT,92,self.sec,TITLE,25)
        self.text(LEFT,127,"Choose a problem. E marks an exercise and W a workshop. Each link opens the question.",SANS,11,DIM)
        self.text(LEFT,147,"Try a proof before uncovering the hint. In study mode the hint and solution open separately.",SANS,11,DIM)
        for i,ch in enumerate(self.chapters,1):
            y = 193+50*(i-1)
            self.emit("box",LEFT,y-22,WIDTH,.7,GRID)
            self.text(LEFT,y,f"{i:02}",BOLD,11,RUST)
            self.text(LEFT+32,y,ch["heading"],TITLE,13)
            for j,(tag,p) in enumerate(self.loops_practice[i]):
                assert j < 8
                x = LEFT+32+j*58
                self.text(x,y+17,f"{tag[0]}{j+1}  ·  p. {p}",SANS,10,SEA)
                self.emit("link",x,y+5,53,16,p)
        self.sec = "Subjects and constructions"
        self.new()
        self.guide = len(self.pages)
        self.text(LEFT,92,self.sec,TITLE,25)
        self.text(LEFT,127,"Follow a topic to its chapter, or choose a Lean construction below to inspect its definition.",SANS,11,DIM)
        subjects = [
            ("Affine loops and winding",1),("Base point, change of",8),("Circle complement",2),
            ("Compatibility on overlaps",3),("Contractibility",7),("Covering, comparison of",5),
            ("Deck transformations",10),("Disk, no retraction",11),("Edges, paired",4),
            ("Fiber transport",9),("Forest extension",6),("Free basis",12),
            ("Homotopy of maps",7),("Index of a subgroup",12),("Lifting criterion",10),
            ("Monodromy",10),("Path lifting",9),("Pointed equivalence",5),
            ("Product of spaces",11),("Pushout of groups",3),("Quotient topology",4),
            ("Retractions",8),("Spanning trees",6),("Torus, two models",11)]
        for col,entries in enumerate((subjects[:12],subjects[12:])):
            for i,(name,ch) in enumerate(entries):
                x,y = LEFT+258*col,167+22*i
                self.text(x,y,name,BODY,11.4)
                self.text(x+208,y,str(self.starts[ch]),BOLD,11,SEA)
                self.emit("link",x,y-14,230,18,self.starts[ch])
        self.text(LEFT,467,"Lean constructions",TITLE,19)
        self.text(LEFT,492,"Includes equivalences, auxiliary types and maps. Named theorems have a separate index.",SANS,11,DIM)
        entries = sorted(self.constructions.items(), key=lambda e:e[0].lower())
        rows = (len(entries)+1)//2
        for i,(name,p) in enumerate(entries):
            x,y = LEFT+258*(i//rows),527+21*(i%rows)
            self.text(x,y,name,MONO,min(9,203/width(name,MONO,1)),SEA)
            self.text(x+208,y,str(p),BOLD,11)
            self.emit("link",x,y-14,230,18,p)

    def save(self):
        dest=ROOT/"Year 3"/f'Semester {self.info["semester"]}'/(self.module+".pdf")
        dest.parent.mkdir(parents=True,exist_ok=True)
        if self.module == "Loops":
            from loops_figures import scope_notes
            text_pages = {i for i, (ch, _, _) in enumerate(self.pages, 1) if ch}
            loops_notes = scope_notes(self.starts, self.results, self.constructions, text_pages)
            for pg, note in loops_notes.items():
                if width(note, SANS, 9) > WIDTH:
                    raise ValueError(f"Shorten the Loops note on page {pg}")
        pdf=Canvas(str(dest),pagesize=(W,H),pageCompression=1,invariant=1)
        pdf.setTitle(self.title)
        pdf.setAuthor("Mathematics Degree")
        def txt(x,y,s,font=SANS,size=10,color=INK):
            pdf.setFillColor(HexColor(color))
            for use,chunk in runs(s,font):
                pdf.setFont(use,size)
                pdf.drawString(x,H-y,chunk)
                x+=pdfmetrics.stringWidth(chunk,use,size)
        def box(x,y,w,h,color):
            pdf.setFillColor(HexColor(color))
            pdf.rect(x,H-y-h,w,h,fill=1,stroke=0)
        def link(x,y,w,h,pg):
            pdf.linkRect("",f"p{pg}",(x,H-y-h,x+w,H-y),thickness=0)
        def figure(y,key=None):
            for kind,*args in drawing(key or self.module):
                if kind=="text":
                    a,b,color,t=args
                    txt(81+a,y+b,t,BOLD,11,color)
                elif kind=="dot":
                    a,b,color,r,fill=args
                    pdf.setFillColor(HexColor(fill))
                    pdf.setStrokeColor(HexColor(color))
                    pdf.setLineWidth(1.3)
                    pdf.circle(81+a,H-y-b,r,stroke=1,fill=1)
                else:
                    pts,color,w,fill=args
                    path=pdf.beginPath()
                    for i,(a,b) in enumerate(pts):
                        (path.lineTo if i else path.moveTo)(81+a,H-y-b)
                    pdf.setLineWidth(w)
                    pdf.setStrokeColor(HexColor(color))
                    if fill!="none":
                        pdf.setFillColor(HexColor(fill))
                    pdf.drawPath(path,stroke=1,fill=int(fill!="none"))
        page_notes = {}
        for pg,(ch,title,ops) in enumerate(self.pages,1):
            pdf.bookmarkPage(f"p{pg}")
            if (pg in [1,2,3,self.idx,self.ver,getattr(self,"subject",None),getattr(self,"subjects",None)] or pg in self.starts.values()
                    or (self.module == "Loops" and pg in [self.work, self.guide])):
                pdf.addOutlineEntry((f"{ch}. " if ch else "")+title, f"p{pg}")
            if pg==1:
                box(0,0,W,H,"#f6f7f2")
                box(0,0,15,H,SEA)
                txt(LEFT,72,"MATHEMATICS DEGREE",BOLD,13,SEA)
                txt(LEFT,94,self.tag,BOLD,11,DIM)
                y=210
                for l in wrap(self.title,TITLE,35):
                    txt(LEFT,y,l,TITLE,35)
                    y+=45
                subtitle = {"Fourier":"From a vibrating string to spectral recovery",
                            "Numerical":"From error bounds to stopping rules",
                            "Operations":"From feasible plans to optimal decisions"}.get(
                                self.module, "Proofs, examples and workshops in Lean 4")
                txt(LEFT,y+17,subtitle,BODY,17,SEA)
                if self.edition:
                    txt(LEFT,337,"LEAN 4     /     WORKED EXAMPLES AND PROOF WORKSHOPS",BOLD,11,RUST)
                if self.module == "Fourier":
                    txt(LEFT,y+58,"SECOND EDITION      /      ENGLISH PROOFS AND LEAN 4",BOLD,11,RUST)
                box(LEFT,390,WIDTH,213,"#ffffff")
                figure(419)
                if self.module == "Loops":
                    txt(LEFT,636,"ONE TURN OR TWO?     /     CHAPTER 1",BOLD,10,RUST)
                    txt(LEFT,664,"The path closes on the circle. Where does its lift end?",BODY,15)
                    txt(LEFT,700,"SECOND EDITION     /     DECEMBER 2026     /     LEAN 4.36.0",BOLD,10,SEA)
                else:
                    label = "HAUSDORFF SEPARATION    /    CHAPTER 4" if self.module == "Topology" else "FIGURE  1    /    "+FIGURES[self.module][1].upper()
                    txt(LEFT,636,label,BOLD,10,RUST)
                    if self.module == "Topology":
                        txt(LEFT,665,"Two distinct points lie in disjoint open neighborhoods.",BODY,13,DIM)
                if self.edition:
                    question = ("How many cuts guarantee the requested accuracy?" if self.module == "Numerical"
                                else "How can one plan rule out every better rival?")
                    txt(LEFT,668,question,BODY,14,INK)
                txt(LEFT,739,f"{len(self.chapters)} chapters     /     {len(self.results)} named results",BOLD,14)
                box(LEFT,763,WIDTH,1,GRID)
                txt(LEFT,791,"Contents   /   Reading routes   /   Declaration index   /   Verification",SANS,12,SEA)
                link(LEFT,766,68,31,2)
                link(124,766,94,31,3)
                link(220,766,110,31,self.idx)
                link(332,766,115,31,self.ver)
            else:
                txt(LEFT,35,f"{ch:02}    /    {title}" if ch else title,BOLD,10.6)
                txt(428,35,self.tag,BOLD,9,SEA)
                box(LEFT,46,WIDTH,.7,GRID)
                for kind,*args in ops:
                    if kind=="web":
                        x,y,w,h,url=args
                        pdf.linkURL(url,(x,H-y-h,x+w,H-y),thickness=0)
                    else:
                        {"figure":figure,"box":box,"text":txt,"link":link}[kind](*args)
                if self.module == "Topology" and pg == self.ver:
                    txt(LEFT,623,"CHECK ONE RESULT",BOLD,10,RUST)
                    txt(LEFT,645,"#print axioms MathBooks.Topology.diagonalObstruction",MONO,10,SEA)
                    txt(LEFT,668,"Lean reports no axioms for this proof. For each other result consult the linked report.",SANS,11,DIM)
                    for i,(label,url) in enumerate([
                        ("Read by chapter", "https://aitobit.github.io/math-books/read/topology/"),
                        ("Source and proofs", "https://github.com/AItoBit/math-books/blob/main/MathBooks/Topology.lean"),
                        ("Axiom report", "https://aitobit.github.io/math-books/verification/#Topology"),
                        ("Offline project", "https://aitobit.github.io/math-books/study/Year3/Year3_Study_Project.zip")
                    ]):
                        x=LEFT+i*126
                        txt(x,720,label,BOLD,11,SEA)
                        pdf.linkURL(url,(x,H-726,x+113,H-705),thickness=0)
                if ch and self.module == "Inference":
                    scope = [
                        "Conditioning requires positive report mass.",
                        "Interpret weights as probabilities only for 0 ≤ p ≤ 1.",
                        "Repeated trials use a common success probability and independent draws.",
                        "A binary joint law needs four nonnegative cell masses.",
                        "Two ordered independent observations share a common success rate.",
                        "Condition only on counts with positive probability.",
                        "Squared loss for an estimator based on a pair of trials.",
                        "Two simple hypotheses with rejection probabilities between zero and one.",
                        "Coverage averages over records at a fixed parameter.",
                        "Check both the risk hypothesis and the order of the quantifiers.",
                        "Two groups of two readings. The identity requires no distributional model.",
                        "Least squares at the three fixed inputs −1, 0 and 1.",
                    ][ch-1]
                    txt(LEFT,801,"SCOPE    /    "+scope,SANS,9.3,DIM)
                if ch and self.module == "Loops":
                    txt(LEFT,802,loops_notes[pg],SANS,9,DIM)
                box(LEFT,808,WIDTH,.7,GRID)
                for x,s,p in [(LEFT,"Contents",2),(116,"Index",self.idx),(157,"Verification",self.ver)]:
                    if self.module == "Loops" and pg == p:
                        s,p = ("Subjects",self.guide)
                    txt(x,829,s,BOLD,10,SEA)
                    link(x,813,36 if s == "Index" else 56,21,p)
                if ch:
                    if self.module == "Topology":
                        note = f"{TOPOLOGY_SCOPE[ch-1]}   /   p. {self.scope[ch]}"
                        txt(234,829,note,SANS,min(10,259/width(note,SANS,1)),DIM)
                        link(232,813,263,21,self.scope[ch])
                    elif self.module == "Curves":
                        txt(230,829,f"{LIMITS[ch-1]}   /   p. {self.scope[ch]}",SANS,9.7,DIM)
                        link(229,813,268,21,self.scope[ch])
                    elif self.module == "Fourier":
                        note = f"Scope p. {self.scope[ch]}   /   {PAGE_SCOPE[ch]}"
                        assert width(note, SANS, 9.5) < 269
                        txt(234,829,note,SANS,9.5,DIM)
                        link(232,813,270,21,self.scope[ch])
                    elif self.module == "Equations":
                        txt(237,829,f"{EQUATIONS_SCOPE[ch]}   /   p. {self.scope[ch]}",SANS,10,DIM)
                        link(236,813,246,21,self.scope[ch])
                    else:
                        txt(246,829,f"Chapter scope   /   p. {self.scope[ch]}",SANS,10,DIM)
                        link(245,813,120,21,self.scope[ch])
                    if self.edition:
                        lookup = NOTES[self.module]
                        note = next((lookup[n] for n,p in self.results.items()
                                     if p==pg and n in lookup),lookup.get(ch))
                        if not note:
                            raise ValueError(f"Check the scope note for {self.module} p. {pg}")
                        page_notes[str(pg)] = note
                        txt(LEFT,849,"SCOPE",BOLD,8.9,RUST)
                        txt(LEFT+40,849,note,SANS,min(9.8,(WIDTH-41)/width(note,SANS,1)),DIM)
                if self.module == "Loops" and ch:
                    txt(391,829,"Practice",BOLD,10,SEA)
                    link(390,813,60,21,self.work)
                txt(512,829,f"{pg} / {len(self.pages)}",BOLD,10)
            pdf.showPage()
        pdf.save()
        def digest(data):
            return hashlib.sha256(data).hexdigest()
        source = (ROOT / "MathBooks" / (self.module + ".lean")).read_text(encoding="utf-8")
        route = {"chapters":list(self.starts.values()), "index":self.idx, "pages":self.ver,
                 "source":digest(source.encode("utf-8")), "pdf":digest(dest.read_bytes())}
        if self.edition:
            route["notes"] = page_notes
            route["declarations"] = self.results
            route["scope"] = list(self.scope.values())
            route["practice"] = [[q,a] for q,_,a,_ in self.practice]
        if self.module == "Curves":
            route["declarations"] = self.results
            route["scope"] = list(self.scope.values())
            route["notes"] = {str(i): LIMITS[ch-1] for i,(ch,_,_) in enumerate(self.pages,1) if ch}
        if self.module == "Loops":
            route.update(theorems=self.results, constructions=self.constructions, practice=self.work, subjects=self.guide)
        maps = ROOT / "tools/print-map"
        maps.mkdir(exist_ok=True)
        (maps/(self.module+".json")).write_text(json.dumps(route,indent=2)+"\n",encoding="utf-8")
        print(self.module,len(self.pages),len(self.results),dest.stat().st_size)


if __name__=="__main__":
    ttfonts.makeToUnicodeCMap = unicode_cmap(ttfonts.makeToUnicodeCMap)
    fonts(Path(sys.argv[1]))
    for name,book in inventory().items():
        if len(sys.argv)>2 and name not in sys.argv[2:]:
            continue
        if name == "Probability":
            from print_probability import render
            render(book, (runs, width, wrap))
            continue
        volume=Book(name,book)
        volume.layout()
        volume.save()
