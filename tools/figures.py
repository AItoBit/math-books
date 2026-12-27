"""Small vector diagrams, shared by the reader and the print edition."""

import math
from html import escape
from pathlib import Path
from reportlab.lib.colors import HexColor

INK = "#162F43"
TEAL = "#006D68"
RUST = "#B6432C"
LIGHT = "#C4D7DC"
PAPER = "#F3F7F6"

CAPTIONS = {
    "TopologySeminar": "Let e be the common unit. Combine rows with H and stack them with V. Reading each square in both orders first identifies the products and then proves commutativity.",
    "ComplexAnalysis": "Squaring doubles the angle and squares the radius. The two opposite inputs shown here have the same image, even though each has its own local inverse branch.",
    "MeasureIntegration": "Eight left rectangles for the increasing function x squared on the unit interval. The uncovered strips measure the difference between the lower sum and the integral.",
    "SmoothManifolds": "The curve t ↦ (t, t²) and its tangent at t = 1. Its velocity at that point is (1, 2). The vertical gap from the tangent is the square of the horizontal displacement.",
    "StochasticProcesses": "Count arrivals in (2, 6]. A filled point gives the value at a jump. Can this single record tell us the waiting time until the next arrival?",
    "TailArea": "A payment of zero or two yields a tail rectangle of height one half and width two. The filled points locate the jumps.",
    "RenewalEpochs": "The first and second completions occur together. There is no time at which exactly one cycle has finished.",
    "MarkovRoutes": "Reach state one by staying first or moving first. Multiply along each route and add the two results.",
    "TossForecast": "Each branch has conditional probability one half. Average the two children of any node to recover its value.",
    "OrderedTails": "The higher success probability gives the higher strict tail. At threshold one neither variable clears the threshold.",
    "ParityTrials": "Each pair of columns contains 00, 01, 10 and 11. The row with three failures occurs once among four equally likely rows.",
    "QueuePath": "The walk falls to −3 while the workload resets to zero. At step 3 the vertical gap above the running minimum is four units.",
    "BridgeProfile": "Free motion has variance t. The bridge has variance t(1 − t), with its maximum at the midpoint and zero spread at either end.",
}


class Plate:
    """Draw in PDF coordinates and record the same primitives in a portable SVG."""

    def __init__(self, pdf, module):
        self.c = pdf
        self.module = module
        self.svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 472 210" role="img">',
                    f"<title>{escape(CAPTIONS[module])}</title>"]
        self.rect(0, 0, 472, 210, PAPER)

    def rect(self, x, y, w, h, color):
        self.c.setFillColor(HexColor(color))
        self.c.rect(x, y, w, h, fill=1, stroke=0)
        self.svg.append(f'<rect x="{x}" y="{210-y-h}" width="{w}" height="{h}" fill="{color}"/>')

    def line(self, a, b, color=INK, width=1.2):
        x, y = a
        u, v = b
        self.c.setStrokeColor(HexColor(color))
        self.c.setLineWidth(width)
        self.c.line(x, y, u, v)
        self.svg.append(f'<path d="M{x:.2f} {210-y:.2f}L{u:.2f} {210-v:.2f}" stroke="{color}" stroke-width="{width}"/>')

    def dot(self, pt, color=RUST, radius=3.5, fill=True):
        x, y = pt
        face = color if fill else PAPER
        self.c.setStrokeColor(HexColor(color))
        self.c.setLineWidth(1.2)
        self.c.setFillColor(HexColor(face))
        self.c.circle(x, y, radius, stroke=1, fill=1)
        self.svg.append(f'<circle cx="{x}" cy="{210-y}" r="{radius}" stroke="{color}" stroke-width="1.2" fill="{face}"/>')

    def label(self, pt, s, color=INK, size=12):
        x, y = pt
        self.c.setFillColor(HexColor(color))
        self.c.setFont("SansB", size)
        self.c.drawCentredString(x, y, s)
        self.svg.append(f'<text x="{x}" y="{210-y}" font-family="sans-serif" font-size="{size}" fill="{color}" font-weight="600" text-anchor="middle">{escape(s)}</text>')

    def draw(self, output: Path):
        getattr(self, self.module)()
        output.write_text("\n".join(self.svg + ["</svg>"]) + "\n", encoding="utf-8")

    def TopologySeminar(self):
        for x, letters, caption in [(47, "aeeb", "Same product"), (281, "eabe", "Reverse order")]:
            for i, t in enumerate(letters):
                u, v = x + 72 * (i % 2), 43 + 72 * (1 - i // 2)
                self.rect(u, v, 69, 69, {"a": TEAL, "b": RUST, "e": "#DDE9E9"}[t])
                self.label((u + 34, v + 27), t, INK if t == "e" else "#FFFFFF", 22)
            self.label((x + 71, 18), caption)
        self.line((212, 115), (255, 115))
        for d in (-6, 6):
            self.line((246, 115 + d), (255, 115))

    def ComplexAnalysis(self):
        for cx, angle, r in [(110, math.pi / 6, 66), (360, math.pi / 3, 54)]:
            self.dot((cx, 108), LIGHT, 80, False)
            self.line((cx - 91, 108), (cx + 91, 108), LIGHT)
            self.line((cx, 20), (cx, 196), LIGHT)
            for sign in ([1, -1] if cx == 110 else [1]):
                pt = (cx + sign * r * math.cos(angle), 108 + sign * r * math.sin(angle))
                col = RUST if cx == 360 or sign == -1 else TEAL
                self.line((cx, 108), pt, col, 2.4)
                self.dot(pt, col)
                self.label((pt[0], pt[1] + 11), "z²" if cx == 360 else "z" if sign == 1 else "−z", col, 14)
        self.label((235, 119), "square")
        self.line((207, 105), (263, 105))
        for d in (-6, 6):
            self.line((254, 105 + d), (263, 105))

    def MeasureIntegration(self):
        f = lambda i: (48 + 376 * i, 29 + 151 * i * i)
        for k in range(8):
            x, y = f(k / 8)
            self.rect(x, 29, 47, y - 29, "#A7DCD1")
            self.line((x, 29), (x, y), TEAL, .7)
            self.line((x, y), (x + 47, y), TEAL, 1.6)
            self.dot((x, y), TEAL, 2)
        self.line((48, 29), (445, 29))
        self.line((48, 29), (48, 188))
        for k in range(80):
            self.line(f(k / 80), f((k + 1) / 80), RUST, 2)
        self.label((38, 14), "0")
        self.label((424, 14), "1")
        self.label((360, 165), "y = x²", RUST, 15)
        self.label((139, 128), "Lower sum", TEAL, 13)

    def SmoothManifolds(self):
        f = lambda t: (191 + 122 * t, 45 + 40 * t * t)
        self.line((23, 45), (451, 45), LIGHT)
        self.line((191, 23), (191, 187), LIGHT)
        for k in range(-27, 37):
            self.line(f(k / 20), f((k + 1) / 20), TEAL, 2.1)
        self.line((215.4, 21), (447.2, 173), RUST, 1.8)
        self.dot(f(1))
        self.label((309, 104), "(1, 1)", INK)
        self.label((113, 115), "y = x²", TEAL, 15)
        self.label((400, 91), "y = 2x − 1", RUST, 14)

    def StochasticProcesses(self):
        self.rect(138, 30, 184, 159, "#DDEDEB")
        self.line((46, 30), (46, 190))
        self.line((46, 30), (450, 30))
        for k in range(9):
            self.label((46 + 46 * k, 13), str(k))
        self.line((138, 30), (138, 86), RUST, 1)
        self.line((322, 30), (322, 170), RUST, 1)
        times = [0, 1, 2, 4, 5, 6, 8.6]
        for i, (t, u) in enumerate(zip(times, times[1:])):
            x, y, end = 46 + 46 * t, 30 + 28 * i, 46 + 46 * u
            self.label((31, y - 4), str(i))
            self.line((x, y), (end, y), TEAL, 2.4)
            self.dot((x, y), TEAL)
            if i < 5:
                self.dot((end, y), TEAL, 3.5, False)
        self.label((93, 92), "N(2) = 2", RUST, 12)
        self.label((376, 179), "N(6) = 5", RUST, 12)
        self.label((219, 170), "5 − 2 = 3", RUST, 15)

    def TailArea(self):
        self.rect(84, 36, 280, 70, "#A7DCD1")
        self.line((84, 28), (84, 192))
        self.line((57, 36), (446, 36))
        self.line((84, 106), (364, 106), TEAL, 2.4)
        self.line((364, 36), (442, 36), TEAL, 2.4)
        self.dot((84, 106), TEAL)
        self.dot((364, 106), TEAL, 4, False)
        self.dot((364, 36), TEAL)
        self.label((56, 102), "1/2")
        self.label((56, 172), "1")
        self.label((84, 12), "0")
        self.label((364, 12), "2")
        self.label((438, 12), "t")
        self.label((218, 66), "Area = 2 × 1/2 = 1", INK, 16)
        self.label((221, 130), "P(X > t)", TEAL, 15)

    def RenewalEpochs(self):
        self.line((41, 88), (440, 88))
        for t in range(6):
            x = 56 + 71 * t
            self.line((x, 84), (x, 92))
            self.label((x, 61), str(t), INK, 13)
        for t, name in [(0, "Start"), (2, "Two completions"), (5, "Third")]:
            x = 56 + 71 * t
            self.line((x, 93), (x, 137), LIGHT)
            self.dot((x, 88), RUST if t == 2 else TEAL, 5)
            self.label((x, 150), name, RUST if t == 2 else TEAL, 15)
        self.label((127, 105), "2 units")
        self.label((304, 105), "3 units")
        self.label((237, 18), "Time since the start", INK, 13)

    def MarkovRoutes(self):
        for y, v, p, q, total, color in [(153, "0", "3/4", "1/4", "3/16", TEAL),
                                         (57, "1", "1/4", "1/2", "1/8", RUST)]:
            for x1, x2, prob in [(62, 194, p), (194, 326, q)]:
                self.line((x1, y), (x2-19, y), color, 2)
                for dy in (-4, 4):
                    self.line((x2-28, y+dy), (x2-19, y), color, 2)
                self.label(((x1+x2)/2, y+11), prob, color, 14)
            for x, val in [(62, "0"), (194, v), (326, "1")]:
                self.dot((x, y), color, 18, False)
                self.label((x, y-5), val, INK, 16)
            self.label((408, y-5), total, color, 17)
        self.line((24, 105), (448, 105), LIGHT)
        self.label((194, 13), "Intermediate state")
        self.label((407, 13), "Route mass")

    def TossForecast(self):
        levels = [[(58, 105, "0")], [(219, 149, "1"), (219, 61, "−1")],
                  [(388, 177, "2"), (388, 126, "0"), (388, 84, "0"), (388, 33, "−2")]]
        for k in (0, 1):
            for i, (x, y, _) in enumerate(levels[k]):
                for j, (u, v, _) in enumerate(levels[k+1][2*i:2*i+2]):
                    color = RUST if j else TEAL
                    self.line((x, y), (u, v), color, 2)
                    self.label(((x+u)/2, (y+v)/2 + (-15 if j else 5)), "T" if j else "H", color)
        for level in levels:
            for x, y, label in level:
                self.dot((x, y), INK, 16, False)
                self.label((x, y-5), label, INK, 15)

    def OrderedTails(self):
        self.line((120, 25), (120, 189), LIGHT)
        self.line((335, 25), (335, 189), LIGHT)
        for y, label, color in [(36, "0", INK), (71, "1/4", RUST),
                                (141, "3/4", TEAL), (176, "1", INK)]:
            self.label((27, y-4), label, color)
            lo, hi = (47, 120) if y == 176 else (335, 444) if y == 36 else (120, 335)
            self.line((lo, y), (hi, y), color, 2.4)
            if lo != 47:
                self.dot((lo, y), color, 4)
            if hi != 444:
                self.dot((hi, y), color, 4, False)
        for x, label in [(120, "0"), (335, "1"), (441, "t")]:
            self.label((x, 10), label)
        self.label((227, 151), "P(Y > t)", TEAL, 14)
        self.label((227, 81), "P(X > t)", RUST, 14)

    def ParityTrials(self):
        xs = (80, 175, 284, 393)
        for x, label in zip(xs, ("First bit", "Second bit", "Parity", "Mass")):
            self.label((x, 178), label, INK, 14)
        self.rect(28, 133, 416, 30, "#CFE8E2")
        for i, triple in enumerate(("000", "011", "101", "110")):
            y = 143 - i*35
            for x, label in zip(xs, [*triple, "1/4"]):
                self.label((x, y), label, TEAL if i == 0 else INK, 15)
            self.line((28, y-10), (444, y-10), LIGHT, .8)

    def QueuePath(self):
        def point(i, y):
            return 50 + 103 * i, 99 + 20 * y

        self.line(point(0, 0), point(3.9, 0), LIGHT)
        self.line(point(0, -3.4), point(0, 4.5), INK)
        for y in (-3, 0, 1, 2, 4):
            self.label((31, point(0, y)[1] - 4), str(y), INK, 11)
        for i in range(4):
            self.label((point(i, 0)[0], 11), str(i), INK, 11)
        self.label((417, 11), "Step", INK, 11)
        self.line(point(2, -3), point(3.1, -3), INK, 1)
        self.line(point(3, -3), point(3, 1), INK, 1)
        for ys, label, colour in [([0, 2, -3, 1], "Walk", TEAL),
                                  ([0, 2, 0, 4], "Workload", RUST)]:
            for i, y in enumerate(ys):
                if i:
                    self.line(point(i - 1, ys[i-1]), point(i, y), colour, 2)
                self.dot(point(i, y), colour)
            self.label((409, point(3, ys[-1])[1] - 4), label, colour, 12)
        self.label((410, 35), "Minimum", INK, 12)
        self.label((125, 172), "Shared start", INK, 11)

    def BridgeProfile(self):
        def pt(t, v):
            return 47 + 378 * t, 30 + 156 * v

        self.line(pt(0, 0), pt(1.05, 0))
        self.line(pt(0, 0), pt(0, 1.07))
        self.line(pt(0, .25), pt(.5, .25), LIGHT)
        self.line(pt(.5, 0), pt(.5, .25), LIGHT)
        self.line(pt(0, 0), pt(1, 1), TEAL, 2)
        for i in range(80):
            x, y = i / 80, (i + 1) / 80
            self.line(pt(x, x*(1-x)), pt(y, y*(1-y)), RUST, 2)
        for t, label in [(0, "0"), (.5, "1/2"), (1, "1")]:
            self.label((pt(t, 0)[0], 12), label)
            self.dot(pt(t, t*(1-t)), RUST)
        self.label((25, 65), "1/4")
        self.label((25, 182), "1")
        self.label((262, 155), "Free motion", TEAL, 13)
        self.label((238, 81), "Bridge", RUST, 13)
        self.label((93, 182), "Variance", INK, 12)
        self.label((451, 12), "Time", INK, 11)
