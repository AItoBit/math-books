"""Shared diagrams and print layout for the Measure and Integration course."""

import re
from unittest.mock import patch

from reportlab.pdfbase import ttfonts

from figures import CAPTIONS, Plate, INK, TEAL, RUST
from print_year4 import Edition, flow, L, R, SEMESTER, KEYS, width

FIGURES = {
    2: "Each ray starts one step farther right. A fixed point eventually drops out, even though each ray still has infinite length.",
    3: "Read a column downwards to see eventual zero. Read any row across to see total mass one. The pattern continues beyond the window.",
    5: "The vertical section at x has height d − c inside the base and zero outside. The left and lower endpoints are excluded.",
    8: "The projection lies on the subspace. The residual is perpendicular to it. Only the horizontal component contributes to the coefficient along a horizontal unit vector.",
}


class MeasurePlate(Plate):
    def __init__(self, pdf, n):
        key = f"chapter{n}"
        CAPTIONS[key] = FIGURES[n]
        super().__init__(pdf, key)

    def chapter2(self):
        for i in range(4):
            y, x = 162 - 37 * i, 91 + 62 * i
            self.label((46, y-4), f"n = {i}")
            self.line((x, y), (430, y), TEAL, 2)
            self.dot((x, y), TEAL, 4, False)
            for s in (-1, 1):
                self.line((420, y+s*5), (430, y), TEAL, 2)
            self.label((x, y-18), str(i), TEAL, 11)
        self.label((184, 187), "x = 1.5", RUST)
        for y in range(41, 183, 7):
            self.line((184, y), (184, y+3), RUST, 1)
        for y in [162, 125]:
            self.dot((184, y), RUST, 4)

    def chapter3(self):
        self.label((59, 182), "Time")
        self.label((402, 182), "Row sum")
        for j in range(6):
            self.label((126 + j*43, 182), f"m = {j}", TEAL if j == 2 else INK, 10)
        for i in range(6):
            y = 154 - i*25
            self.label((59, y), f"n = {i}")
            self.label((402, y), "1", RUST, 13)
            for j in range(6):
                x = 126 + j*43
                self.rect(x-20, y-6, 40, 22, RUST if i == j else "#CAEAE4" if j == 2 else "#E1EAEE")
                self.label((x, y), "1" if i == j else "0", "#FFFFFF" if i == j else INK)

    def chapter5(self):
        self.rect(121, 57, 242, 111, "#C6E9E2")
        self.line((53, 30), (440, 30))
        self.line((68, 17), (68, 188))
        self.line((363, 57), (363, 168), TEAL, 2)
        self.line((121, 168), (363, 168), TEAL, 2)
        for x in range(121, 363, 8):
            self.line((x, 57), (x+4, 57), TEAL)
        for y in range(57, 168, 8):
            self.line((121, y), (121, y+4), TEAL)
        for x, name in [(121, "a"), (211, "x"), (363, "b")]:
            self.label((x, 12), name, RUST if name == "x" else INK)
        for y, name in [(57, "c"), (168, "d")]:
            self.label((48, y-3), name)
        self.line((211, 57), (211, 168), RUST, 3)
        self.dot((211, 57), RUST, 4, False)
        self.dot((211, 168), RUST, 4)
        self.label((280, 109), "height d − c", RUST, 13)

    def chapter8(self):
        self.line((32, 46), (440, 46), TEAL, 2)
        self.line((69, 46), (296, 168), INK, 2)
        self.line((296, 46), (296, 168), RUST, 2)
        self.line((282, 46), (282, 60), TEAL)
        self.line((282, 60), (296, 60), TEAL)
        for point, color in [((69, 46), INK), ((296, 168), INK), ((296, 46), TEAL)]:
            self.dot(point, color, 4)
        self.label((69, 24), "0")
        self.label((296, 183), "x")
        self.label((296, 24), "P x", TEAL)
        self.label((349, 105), "x − P x", RUST, 14)
        self.label((399, 58), "Subspace", TEAL)


def unicode_map(original):
    """ReportLab 4.4 emits scalar hex for non-BMP characters, PDF needs UTF-16BE."""
    def corrected(name, subset):
        return re.sub(r"<([0-9A-Fa-f]{5,6})>",
                      lambda m: "<" + chr(int(m[1], 16)).encode("utf-16-be").hex().upper() + ">",
                      original(name, subset))
    return corrected


class MeasureEdition(Edition):
    def __init__(self, module, text, dest, first=None):
        super().__init__(module, text, dest, first)
        expanded = []
        for kind, v in self.items:
            expanded.append((kind, v))
            if kind == "chapter" and v[0] in FIGURES:
                expanded.append(("text", f"Plate {v[0]}"))
        # Consolidate the opening context and keep a section end with the last proof.
        self.items = []
        for kind, v in expanded:
            if kind == "code" and v.startswith(("open ", "variable ")):
                if self.items and self.items[-1][0] == "code" and self.items[-1][1].startswith("section"):
                    self.items[-1] = ("code", self.items[-1][1] + "\n" + v)
                    continue
            if kind == "code" and v == "end":
                idx = next(i for i in reversed(range(len(self.items))) if self.items[i][0] == "code")
                self.items[idx] = ("code", self.items[idx][1] + "\n\nend")
                continue
            self.items.append((kind, v))

    def contents(self):
        super().contents()
        self.put(R, self.y + 36, "Subject index", "SansB", 11.5, TEAL, True)
        self.c.linkRect("", "subjects", (R-85, self.y+32, R, self.y+48), thickness=0)

    def render(self):
        with patch.object(ttfonts, "makeToUnicodeCMap", unicode_map(ttfonts.makeToUnicodeCMap)):
            return super().render()

    def page(self, heading="", n=0):
        super().page(heading, n)
        if self.p > 1:
            self.c.bookmarkPage(f"p{self.p}")

    def prose(self, v):
        if v.startswith("Workshop. On a finite measure space"):
            self.need(460)
        if v.startswith("Reading note. At frequency zero"):
            self.need(320)
        if v.startswith("Scope"):
            return
        if v.startswith("Plate "):
            n = int(v.split()[1])
            self.c.saveState()
            self.c.translate(L, self.y - 196)
            MeasurePlate(self.c, n).draw(SEMESTER / "figures" / f"MeasureIntegration-{n}.svg")
            self.c.restoreState()
            self.y -= 214
            for line in flow(FIGURES[n], R-L, "Sans", 10.6):
                self.put(L, self.y, line, "Sans", 10.6, TEAL)
                self.y -= 14
            self.y -= 14
            return
        label = next((k for k in (*KEYS, "Reading note", "Notation") if v.startswith(k + ". ")), "")
        gap = width(label + ". ", "SansB", 12.2) if label else 0
        lines = []
        for word in (v[len(label)+2:] if label else v).split():
            if not lines or width(lines[-1] + " " + word) > R-L-(gap if len(lines) == 1 else 0):
                lines.append(word)
            else:
                lines[-1] += " " + word
        reserve = {"Exercise": 100, "Workshop": 100, "Hint": 72, "Theorem": 70,
                   "Lemma": 70, "Example": 70}.get(label, 0)
        self.need(16.2 * len(lines) + 8 + reserve)
        if label:
            color = RUST if label in ("Exercise", "Workshop", "Problem") else TEAL
            self.put(L, self.y, label + ".", "SansB", 12.2, color)
        for i, line in enumerate(lines):
            self.put(L + (0 if i else gap), self.y, line)
            self.y -= 16.2
        self.y -= 8

    def verification(self):
        self.heading, self.n = "Lean index", 0
        super().verification()
        self.page("Subject index")
        self.anchor("subjects", "Subject index")
        self.title_line("Subject index")
        self.prose("Select a topic to open its proof. The number on the right is the printed page of the Lean declaration.")
        topics = {
            "Adjoint of a composite": "adjoint_composition",
            "Almost everywhere equality": "ignore_null",
            "Baire category and open maps": "open_mapping",
            "Bessel’s inequality": "bessel",
            "Borel translation": "borel_translate",
            "Cauchy–Schwarz inequality": "cauchy_schwarz",
            "Chebyshev’s inequality": "chebyshev",
            "Continuity of measure from above": "measure_decreasing_intersection",
            "Continuity of measure from below": "measure_increasing_union",
            "Counting measure": "counting_integral",
            "Density of a set": "density",
            "Differentiation of averages": "differentiation_average",
            "Dominated convergence": "dominated_convergence",
            "Egorov’s theorem": "egorov",
            "Escaping mass": "escaped_mass",
            "Fatou’s lemma": "fatou",
            "Fourier inversion": "inversion_at",
            "Fubini and exchanging the order": "exchange_order",
            "Hahn decomposition": "hahn_decomposition",
            "Hölder’s inequality": "holder_product",
            "Independence": "independent_complement_iff",
            "Integration of a simple function": "double_charge",
            "Jordan decomposition": "jordan_reconstruction",
            "Lp completeness": "lp_complete",
            "Markov’s inequality": "markov_power",
            "Monotone convergence": "monotone_convergence",
            "Radon–Nikodym derivative": "signed_radon_nikodym",
            "Riemann integrability": "continuous_integrable",
            "Riesz representation": "riesz_representation",
            "Strong law of large numbers": "strong_law",
            "Tonelli’s theorem": "tonelli",
            "Uniform boundedness": "uniform_boundedness",
        }
        pages = {name: p for _, _, name, p in self.index}
        for topic, name in topics.items():
            p = pages[name]
            self.put(L, self.y, topic, "Body", 11.4)
            self.put(R, self.y, str(p), "SansB", 10.6, TEAL, True)
            self.c.linkRect("", f"p{p}", (L, self.y-4, R, self.y+11), thickness=0)
            self.y -= 17
