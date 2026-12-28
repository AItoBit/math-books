"""Typeset the same prose and complete proof blocks used by the Verso reader.

Requires ReportLab 4.4.9 and a directory with JuliaMono-Regular, SourceSerif4-Regular,
SourceSans3-Regular and SourceSans3-Semibold (TrueType, SIL Open Font License).
"""

import argparse
from io import BytesIO
import json
from pathlib import Path
import re
import textwrap
from unittest.mock import patch

from reportlab.pdfbase import ttfonts

from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

import smooth
from figures import CAPTIONS, INK, LIGHT, PAPER, RUST, TEAL, Plate
from year4 import COURSES, DECL, HEADER, SEMESTER, digest, source

W, H, L, R = 580, 820, 54, 526
MUTED = "#456170"
BOOK_LINK = re.compile(r"^\[(?:Read|Open|Check) [^\]]*\]\(books/[^)]+\)\n\n", re.M)
KEYS = ("Lemma", "Theorem", "Proof", "Example", "Exercise", "Solution", "Hint",
        "Workshop", "Definition", "Problem", "Construction", "Counterexample",
        "Reading routes", "Conventions", "Scope")
TITLES = {
    "TopologySeminar": "Which information survives a deformation?",
    "SmoothManifolds": "How does velocity change with coordinates?",
    "ComplexAnalysis": "What does one complex derivative determine?",
    "MeasureIntegration": "When does the integral commute with a limit?",
    "StochasticProcesses": "What can we predict from the arrivals so far?",
}


def fonts(directory):
    for tag, name in {"Mono": "JuliaMono-Regular", "Body": "SourceSerif4-Regular",
                      "Sans": "SourceSans3-Regular", "SansB": "SourceSans3-Semibold"}.items():
        pdfmetrics.registerFont(TTFont(tag, str(directory / (name + ".ttf"))))


def runs(s, font, size):
    last, buf = None, ""
    face = pdfmetrics.getFont(font).face
    for ch in s:
        tag = font if ord(ch) in face.charWidths else "Mono"
        if ord(ch) not in pdfmetrics.getFont(tag).face.charWidths:
            raise ValueError(f"No glyph for {ch!r} in {s}")
        if last and last != tag:
            yield last, buf, size
            buf = ""
        last, buf = tag, buf + ch
    if buf:
        yield last, buf, size


def width(s, font="Body", size=11.6):
    return sum(pdfmetrics.stringWidth(b, f, z) for f, b, z in runs(s, font, size))


def flow(s, w, font="Body", size=11.6):
    lines, line = [], ""
    for word in s.split():
        trial = (line + " " + word).lstrip()
        if line and width(trial, font, size) > w:
            lines.append(line)
            line = word
        else:
            line = trial
    return lines + [line] if line else lines


def parse(text):
    """Keep declarations together, even across blank lines in tactic proofs."""
    for part in re.split(r"(/-!.*?-/)", text, flags=re.S):
        if part.startswith("/-!"):
            for para in re.split(r"\n\s*\n", part[3:-2].strip()):
                if para.startswith("# "):
                    continue
                m = HEADER.match(para)
                if m:
                    yield "chapter", (int(m[1]), m[2])
                    para = para[m.end():].strip()
                if not para:
                    continue
                para = " ".join(para.split()).replace(r"\_", "_").replace("1\\.", "1.")
                yield "text", para
        else:
            code = re.sub(r"/--.*?-/", "", part, flags=re.S)
            code = re.sub(r"^(?:--.*|module|(?:public )?import .*|@\[expose\] public section|namespace .*|end MathBooks\..*|set_option doc\.verso .*)$", "", code, flags=re.M)
            for block in re.split(r"\n(?=(?:noncomputable |protected |private )*(?:def|theorem|lemma|abbrev|structure|instance|section|end|open|variable|universe)\b)", code):
                if block.strip():
                    yield "code", block.strip()


def unicode_map(fontname, subset):
    # ReportLab 4.4 emits a five-digit code point for non-BMP glyphs. PDF
    # readers expect the destination to be UTF-16BE, including surrogate pairs.
    cmap = original_map(fontname, subset)
    for cp in subset:
        if cp > 0xFFFF:
            encoded = chr(cp).encode("utf-16-be").hex().upper()
            cmap = cmap.replace(f"<{cp:04X}>", f"<{encoded}>")
    return cmap


original_map = ttfonts.makeToUnicodeCMap


class Edition:
    def __init__(self, module, text, dest, first=None):
        self.module = module
        self.title = COURSES[module][0]
        self.items = list(parse(text))
        if module == "StochasticProcesses":
            # Keep mathematical declarations intact. The section delimiters and local
            # imports are available in the linked executable module.
            self.items = [(k, v) for k, v in self.items if k != "code" or
                          not re.match(r"^(?:section|end|open|variable)\b", v)]

        if module == "ComplexAnalysis":
            # Module setup stays in the downloadable source. Keep all declarations.
            self.items = [(k, v) for k, v in self.items
                          if k != "code" or not v.startswith(("open ", "section ", "end "))]
        if module == smooth.MODULE:
            # Merge closing commands into the preceding listing so that they
            # never occupy a page on their own.
            merged = []
            for kind, body in self.items:
                if (kind == "code" and body.startswith("end ") and merged
                        and merged[-1][0] == "code"):
                    merged[-1] = ("code", merged[-1][1] + "\n" + body)
                else:
                    merged.append((kind, body))
            self.items = merged
        self.c = Canvas(dest, pagesize=(W, H), pageCompression=1, invariant=True)
        self.c.setTitle(self.title + " · Mathematics in Lean 4")
        self.c.setAuthor("AItoBit")
        self.p = 0
        self.ref = first or {}
        self.chapters = []
        self.index = []
        self.heading = ""
        self.scopes = {}
        for k, v in self.items:
            if k == "chapter":
                n = v[0]
            if k == "text" and v.startswith("Scope"):
                self.scopes[n] = re.sub(r"^Scope[. ]*", "", v)
        self.n = 0

    def put(self, x, y, s, font="Body", size=11.6, color=INK, right=False):
        if right:
            x -= width(s, font, size)
        self.c.setFillColor(HexColor(color))
        for f, b, z in runs(s, font, size):
            self.c.setFont(f, z)
            self.c.drawString(x, y, b)
            x += pdfmetrics.stringWidth(b, f, z)
        if x > R + 1 or y < 15:
            raise ValueError((self.module, self.p, s, x, y))

    def bar(self, y):
        self.c.setStrokeColor(HexColor(LIGHT))
        self.c.setLineWidth(.6)
        self.c.line(L, y, R, y)

    def anchor(self, key, title):
        self.c.bookmarkPage(key)
        self.c.addOutlineEntry(title, key, level=0)

    def page(self, heading="", n=0):
        if self.p:
            self.c.showPage()
        self.p += 1
        self.n, self.heading = n, heading
        self.y, self.floor = 731, 78
        if self.p == 1:
            return
        self.put(L, 778, self.title.upper(), "SansB", 10, TEAL)
        self.put(R, 778, heading, "Sans", 10, MUTED, True)
        self.bar(765)
        self.bar(56)
        self.put(L, 33, "Contents", "SansB", 10, TEAL)
        self.c.linkRect("", "contents", (L, 24, 110, 50), relative=0, thickness=0)
        self.put(L + 70, 33, "Lean index", "SansB", 10, TEAL)
        self.c.linkRect("", "verify", (L + 65, 24, 195, 50), relative=0, thickness=0)
        self.put(R, 33, f"{self.p:02}", "SansB", 12, INK, True)
        if n:
            lines = flow("Scope  /  " + self.scopes[n], R - L, "Sans", 9.5)
            for i, line in enumerate(reversed(lines)):
                self.put(L, 71 + 12 * i, line, "Sans", 9.5, MUTED)
            self.floor = 83 + len(lines) * 12

    def need(self, h):
        if self.y - h < self.floor:
            self.page(self.heading, self.n)

    def title_line(self, s):
        for line in flow(s, R - L, "Body", 24):
            self.put(L, self.y, line, "Body", 24)
            self.y -= 30
        self.y -= 6

    def cover(self):
        self.page()
        self.anchor("front", self.title)
        self.put(L, 750, "MATHEMATICS     /     YEAR 4                                     SEMESTER 2", "SansB", 12, TEAL)
        self.bar(732)
        sz = min(43, 42 * (R - L) / width(self.title, "Body", 42))
        self.put(L, 636, self.title, "Body", sz)
        self.put(L, 591, TITLES[self.module], "Sans", 18, MUTED)
        self.c.saveState()
        self.c.translate(L, 305)
        Plate(self.c, self.module).draw(SEMESTER / "figures" / (self.module + ".svg"))
        self.c.restoreState()
        for i, line in enumerate(flow(CAPTIONS[self.module], R - L, "Sans", 12)):
            self.put(L, 280 - 16 * i, line, "Sans", 12, MUTED)
        self.bar(120)
        self.put(L, 86, "Lean 4   /   Verso", "SansB", 14, TEAL)
        self.put(R, 86, "Study guide, proofs and solved problems", "Sans", 13, INK, True)

    def contents(self):
        self.page("Reading routes")
        self.anchor("contents", "Contents")
        self.title_line("Contents")
        for kind, data in self.items:
            if kind != "chapter":
                continue
            n, title = data
            self.put(L, self.y, f"{n:02}", "SansB", 11.5, RUST)
            self.put(L + 37, self.y, title, "Sans", 12)
            self.put(R, self.y, str(self.ref.get(n, "")), "SansB", 11.5, TEAL, True)
            self.c.linkRect("", f"ch{n}", (L, self.y - 6, R, self.y + 13), thickness=0)
            self.y -= 22
        self.put(L + 37, self.y, "Verification and declaration index", "SansB", 12, TEAL)
        self.put(R, self.y, str(self.ref.get("verify", "")), "SansB", 11.5, TEAL, True)
        self.c.linkRect("", "verify", (L, self.y - 6, R, self.y + 13), thickness=0)
        self.y -= 23
        if self.module in {"ComplexAnalysis", "StochasticProcesses"}:
            self.put(L + 37, self.y, "Subject index", "SansB", 12, TEAL)
            self.put(R, self.y, str(self.ref.get("subjects", "")), "SansB", 11.5, TEAL, True)
            self.c.linkRect("", "subjects", (L, self.y - 6, R, self.y + 13), thickness=0)
            self.y -= 23
        if self.module == smooth.MODULE:
            for title, key in [("Study routes and notation", "routes"), ("Subject index", "subjects")]:
                self.put(L + 37, self.y, title, "SansB", 12, TEAL)
                self.put(R, self.y, str(self.ref.get(key, "")), "SansB", 11.5, TEAL, True)
                self.c.linkRect("", key, (L, self.y - 6, R, self.y + 13), thickness=0)
                self.y -= 21
        self.bar(self.y)
        self.y -= 29
        if self.y < 330:
            self.page("Reading routes")
        if self.module == "ComplexAnalysis":
            self.page("Reading routes")
            self.anchor("guide", "How to read this book")
        self.routes = self.p
        if self.module == smooth.MODULE:
            self.anchor("routes", "Study routes and notation")
        self.title_line("How to read this book")

    def illustration(self, name):
        lines = flow(CAPTIONS[name], R - L, "Sans", 10.5)
        self.need(224 + 14 * len(lines))
        self.c.saveState()
        self.c.translate(L, self.y - 202)
        Plate(self.c, name).draw(SEMESTER / "figures" / (name + ".svg"))
        self.c.restoreState()
        self.y -= 219
        for line in lines:
            self.put(L, self.y, line, "Sans", 10.5, MUTED)
            self.y -= 14
        self.y -= 9

    def prose(self, v):
        if v.startswith("Scope"):
            return
        if v == "Four questions to ask of a theorem":
            self.need(50)
            self.put(L, self.y, v, "SansB", 13, TEAL)
            self.y -= 24
            return
        v = v.replace(chr(96), "")
        label = next((k for k in KEYS if v.startswith(k + ". ")), "")
        lines = flow(v, R - L)
        if self.module == "ComplexAnalysis":
            from complex_analysis_figures import FIGURES, draw
            item = FIGURES.get(self.n)
            if item and v.startswith(item[0]):
                cap = flow(item[2], R - L, "Sans", 10.4)
                self.need(300 + len(cap) * 14 + len(lines) * 17)
                draw(self, SEMESTER / "figures" / f"ComplexAnalysis-{self.n}.svg", item)
                for line in cap:
                    self.put(L, self.y, line, "Sans", 10.4, MUTED)
                    self.y -= 14
                self.y -= 12
            if label in ("Workshop", "Exercise", "Theorem", "Hint", "Lemma"):
                self.need(17 * len(lines) + (125 if label == "Workshop" else 85))
        self.need(17 * len(lines) + (35 if label in ("Lemma", "Theorem", "Exercise", "Hint") else 0))
        color = RUST if label in ("Exercise", "Workshop", "Problem") else TEAL
        for i, line in enumerate(lines):
            x = L
            if label and not i:
                self.put(x, self.y, label + ".", "SansB", 12.2, color)
                x += width(label + ". ", "SansB", 12.2)
                line = line[len(label) + 2:]
            self.put(x, self.y, line)
            self.y -= 16.2
        self.y -= 8

    def code(self, v):
        lines = []
        for line in v.splitlines():
            if len(line) > 90:
                indent = min(20, len(line) - len(line.lstrip()) + 4)
                lines.extend(textwrap.wrap(line, width=90, subsequent_indent=" " * indent, break_on_hyphens=False))
            else:
                lines.append(line)
        if not lines:
            return
        self.need(min(len(lines), 43) * 11.5 + 21)
        for k, name in DECL.findall(v):
            self.index.append((self.n, k, name, self.p))
        while lines:
            avail = int((self.y - self.floor - 14) / 11.5)
            if avail < 1:
                self.page(self.heading, self.n)
                continue
            if self.module == "ComplexAnalysis" and 0 < len(lines) - avail < 6:
                avail = max(1, len(lines) - 6)
            batch, lines = lines[:avail], lines[avail:]
            h = len(batch) * 11.5 + 11
            self.c.setFillColor(HexColor(PAPER))
            self.c.rect(L, self.y - h + 8, R - L, h, fill=1, stroke=0)
            self.y -= 5
            for line in batch:
                self.put(L + 10, self.y, line, "Mono", 8.3, TEAL if DECL.match(line) else INK)
                self.y -= 11.5
            self.y -= 12

    def verification(self):
        self.page("Verification")
        self.verify = self.p
        self.anchor("verify", "Verification and declaration index")
        self.title_line("Verification")
        proofs = sum(k in ("theorem", "lemma") for _, k, _, _ in self.index)
        self.prose(f"The index covers {proofs} named proofs and {len(self.index)-proofs} supporting declarations in MathBooks.{self.module}. Each entry points to the first line of its Lean block. Definitions specify objects and constructions. Only entries marked theorem or lemma count as proofs.")
        if self.module == "StochasticProcesses":
            self.prose("Use Lean 4.36.0 and the pinned Mathlib. The printed blocks omit section delimiters, open commands and shared variables. The executable chapter context is in the complete module. Select the link below to read or download it.")
            self.put(L, self.y, "Open the complete Lean source →", "SansB", 11.5, TEAL)
            self.c.linkURL("https://github.com/AItoBit/math-books/blob/main/MathBooks/StochasticProcesses.lean",
                           (L, self.y - 4, L + 190, self.y + 12), thickness=0)
            self.y -= 23
            self.put(L, self.y, "Check dependencies for each entry →", "SansB", 11.5, TEAL)
            self.c.linkURL("https://aitobit.github.io/math-books/verification/StochasticProcesses/",
                           (L, self.y - 4, L + 210, self.y + 12), thickness=0)
            self.y -= 23
        self.prose("From the repository root, run the following commands with the pinned Lean toolchain. The audit asks Lean for the type and transitive axiom dependencies of each declaration across all five courses.")
        self.code("lake build MathBooks." + self.module + "\npython tools/year4.py")
        self.prose("The audit accepts propext, Classical.choice and Quot.sound. It checks the formal statements. Diagrams, motivation and the correspondence between a statement and its explanation require mathematical reading. Consult the scope note at the foot of each chapter page.")
        for pos, (n, k, name, p) in enumerate(self.index):
            if self.module == "StochasticProcesses" and (pos == 0 or self.y - 17 < self.floor):
                self.need(40)
                self.put(L, self.y, "Ch.", "SansB", 9, MUTED)
                self.put(L + 27, self.y, "Kind", "SansB", 9, MUTED)
                self.put(L + 83, self.y, "Declaration", "SansB", 9, MUTED)
                self.put(R, self.y, "Page", "SansB", 9, MUTED, True)
                self.y -= 19
            self.need(17)
            self.put(L, self.y, f"{n:02}", "SansB", 10, TEAL)
            self.put(L + 27, self.y, k, "Sans", 10, MUTED)
            self.put(L + 83, self.y, name, "Mono", 8.8)
            self.put(R, self.y, str(p), "SansB", 10, TEAL, True)
            self.c.linkRect("", f"p{p}", (L, self.y - 4, R, self.y + 10), thickness=0)
            self.y -= 16

    def render(self):
        self.cover()
        self.contents()
        for kind, v in self.items:
            if kind == "chapter":
                n, title = v
                self.page(f"Chapter {n:02}", n)
                self.chapters.append(self.p)
                self.anchor(f"ch{n}", f"{n}. {title}")
                self.title_line(title)
                if self.module == smooth.MODULE and n in smooth.CAPTIONS:
                    smooth.diagram(self, flow)
            elif kind == "text":
                if self.module == "StochasticProcesses":
                    from stochastic_site import ILLUSTRATIONS
                    if self.n in ILLUSTRATIONS:
                        name, phrase = ILLUSTRATIONS[self.n]
                        if phrase in v:
                            self.illustration(name)
                if self.module == smooth.MODULE:
                    # Keep each closing question near its proof, including section closers.
                    if v.startswith(("Workshop. Could a continuously", "Workshop. Move from p",
                                     "Workshop. Two frames", "Workshop. Suppose a velocity",
                                     "Exercise. Give a test on just", "Exercise. Complete the planar")):
                        self.need(510)
                    for part in re.split(r" (?=(?:Proof|Hint|Solution)\. )", v):
                        self.prose(part)
                else:
                    self.prose(v)
            else:
                self.code(v)
            self.c.bookmarkPage(f"p{self.p}")
        self.verification()
        if self.module == "StochasticProcesses":
            self.page("Subject index")
            self.anchor("subjects", "Subject index")
            self.title_line("Subject index")
            entries = [
                ("Bayes’ rule", "bayes"), ("Bridge, maximum variance", "bridge_variance_peak"),
                ("Brownian time inversion", "inverted_marginal"),
                ("Chapman–Kolmogorov equation", "chapman_kolmogorov"),
                ("Clock rate, necessary and sufficient condition", "clock_rate_criterion"),
                ("Coupling and stochastic order", "stochastic_of_coupling"),
                ("Delay, comparison of two queues", "delay_order"),
                ("Detailed balance", "detailed_balance_stationary"),
                ("Epochs, simultaneous arrivals", "bracket_unique"),
                ("Generating function", "poisson_pgf"),
                ("Inventory, normalization of a row", "inventory_transition_sum"),
                ("Lindley recursion", "lindley_reflected_walk"),
                ("Marginal laws and dependence", "marginal_order_does_not_order_sums"),
                ("Martingale, one-step criterion", "martingale_of_one_step"),
                ("Memorylessness", "exponential_memoryless"),
                ("Optional sampling", "bounded_optional_sampling"),
                ("Poisson splitting, conditional events", "conditioned_poisson_events"),
                ("Renewal reward per unit time", "completed_reward_rate"),
                ("Size bias", "poisson_size_bias"),
                ("Strong law of large numbers", "strong_law"),
                ("Tail integral", "mean_from_tail"),
                ("Variance, equality case", "variance_bound_equality"),
                ("Zero successes, approximation error", "independent_zero_count_error"),
            ]
            pages = {name: p for _, _, name, p in self.index}
            for term, name in entries:
                p = pages[name]
                self.put(L, self.y, term)
                self.put(R, self.y, str(p), "SansB", 11, TEAL, True)
                self.c.linkRect("", f"p{p}", (L, self.y - 6, R, self.y + 12), thickness=0)
                self.y -= 25
        if self.module == "ComplexAnalysis":
            self.page("Subject index")
            self.anchor("subjects", "Subject index")
            self.title_line("Subject index")
            for label, key in [
                ("Airy equation, formal solution", "airy_formal_solution"),
                ("Analytic continuation", "analytic_continuation_unique"),
                ("Boundary data, stability and uniqueness", "boundary_stability"),
                ("Cauchy formula", "cauchy_disc"),
                ("Cauchy estimates, all orders", "cauchy_estimates"),
                ("Cayley transform", "cayley_mem_unit_disc"),
                ("Conformal differential", "analytic_conformal"),
                ("Conjugate-linear equations", "solve_conjugate_linear"),
                ("Cross ratio", "crossRatio_mobius"),
                ("Divided differences", "filled_quotient"),
                ("Exponential, fibres", "exponential_fibres"),
                ("Fundamental theorem of algebra", "polynomial_root"),
                ("Geometric series", "geometric_series"),
                ("Holomorphy and analyticity", "holomorphic_iff_analytic"),
                ("Infinite products, binary factors", "binary_product"),
                ("Lattices and periods", "period_int_combination"),
                ("Liouville’s theorem", "liouville"),
                ("Logarithm, principal branch", "principal_strip"),
                ("Maximum modulus", "interior_maximum"),
                ("Minimum modulus", "local_minimum"),
                ("Open mapping theorem", "open_image_alternative"),
                ("Polynomial growth", "polynomial_growth"),
                ("Removable singularities", "repair_bounded_puncture"),
                ("Residue, double pole", "double_pole"),
                ("Schwarz’s lemma", "schwarz_disc"),
                ("Stereographic projection", "stereographic_line"),
                ("Submean inequality", "SubmeanOn"),
                ("Uniform convergence, local", "analytic_locally_uniform_limit"),
                ("Zeta function", "zeta_has_sum"),
            ]:
                pg = next(p for _, _, name, p in self.index if name == key)
                self.put(L, self.y, label, "Body", 11.5)
                self.put(R, self.y, str(pg), "SansB", 11.5, TEAL, True)
                self.c.linkRect("", f"p{pg}", (L, self.y - 5, R, self.y + 11), thickness=0)
                self.y -= 20
        ref = dict(enumerate(self.chapters, 1)) | {"verify": self.verify}
        if self.module == smooth.MODULE:
            self.page("Reference")
            self.anchor("subjects", "Subject index")
            ref.update(routes=self.routes, subjects=self.p)
            self.title_line("Subject index")
            self.prose("Each entry opens the relevant chapter. Use the Lean index to find a particular proof by its declaration name.")
            for term, ns in smooth.SUBJECTS:
                self.need(18)
                self.put(L, self.y, term, "Sans", 11.5)
                for j, n in enumerate(reversed(ns)):
                    x = R - 36*j
                    self.put(x, self.y, str(self.chapters[n-1]), "SansB", 11.5, TEAL, True)
                    self.c.linkRect("", f"ch{n}", (x-28, self.y-4, x+1, self.y+12), thickness=0)
                self.y -= 18
        if self.module == "ComplexAnalysis":
            ref["subjects"] = self.p
        if self.module == "StochasticProcesses":
            ref["subjects"] = self.p
            with patch.object(ttfonts, "makeToUnicodeCMap", unicode_map):
                self.c.save()
        else:
            self.c.save()
        return ref


def publish(module):
    path = source(module)
    text = BOOK_LINK.sub("", path.read_text(encoding="utf-8"))
    pdf = SEMESTER / (module + ".pdf")
    edition = Edition
    if module == "MeasureIntegration":
        from measure_print import MeasureEdition
        edition = MeasureEdition
    elif module == "TopologySeminar":
        from print_seminar import seminar_edition
        edition = seminar_edition(Edition, flow, L, R, MUTED)
    ref = edition(module, text, BytesIO()).render()
    vol = edition(module, text, str(pdf), ref)
    if module == smooth.MODULE:
        from reportlab.pdfbase import ttfonts
        from unittest.mock import patch
        with patch.object(ttfonts, "makeToUnicodeCMap", smooth.unicode_cmap(ttfonts.makeToUnicodeCMap)):
            rendered = vol.render()
    else:
        rendered = vol.render()
    if rendered != ref:
        raise ValueError(f"Unstable pagination in {module}")
    if module == "MeasureIntegration":
        rows = [json.dumps(row, ensure_ascii=False) for row in vol.index]
        (SEMESTER / "measure-index.json").write_text(
            "[\n  " + ",\n  ".join(rows) + "\n]\n", encoding="utf-8")
    url = f"books/{module}.pdf#page="
    text = re.sub(r"^(# [^\n]+\n\n)", rf"\g<1>[Open the book]({url}1)\n\n", text, count=1, flags=re.M)
    text = HEADER.sub(lambda m: m[0] + f"\n\n[Read chapter {m[1]}]({url}{ref[int(m[1])]})", text)
    end = f"end MathBooks.{module}"
    link = f"/-!\n[Check the declaration index]({url}{vol.verify})\n\n-/\n\n"
    text = text.replace("/-!\n\n-/\n\n", "").replace("/-!\n-/\n\n", "")
    text = text.replace(end, link + end)
    path.write_text(text, encoding="utf-8", newline="\n")
    record = {"pages": vol.p, "chapters": vol.chapters, "verification": vol.verify,
              "source": digest(path), "pdf": digest(pdf)}
    if module in {"ComplexAnalysis", smooth.MODULE}:
        record["declarations"] = {name: pg for _, _, name, pg in vol.index}
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("font_directory", type=Path)
    parser.add_argument("--only", choices=COURSES)
    args = parser.parse_args()
    fonts(args.font_directory)
    (SEMESTER / "figures").mkdir(exist_ok=True)
    if args.only:
        records = json.loads((SEMESTER / "edition.json").read_text(encoding="utf-8"))
        records[args.only] = publish(args.only)
    else:
        records = {m: publish(m) for m in COURSES}
    (SEMESTER / "edition.json").write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
