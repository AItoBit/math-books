"""Five small vector diagrams for chapter-opening plates, S3, Part II."""
from math import atan2, cos, sin, tau
from pathlib import Path

import pymupdf
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

HERE = Path(__file__).resolve().parent
INK = "#12334B"
CORAL = "#D74A42"
AQUA = "#168476"
YELLOW = "#FFBF45"
BLUE = "#2177AF"
PAPER = "#FFFFFF"
ICE = "#F4F9FB"
WATER = "#D7F2ED"
SKY = "#DCEEF9"
ROSE = "#FCE6DF"
SUN = "#FFF3D1"
MUTED = "#C8DCE6"


class Plate:
    def __init__(self, path, title):
        self.pdf = Canvas(str(path), pagesize=(300, 158), invariant=True)
        self.pdf.setLineCap(1)
        self.pdf.setLineJoin(1)
        self.pdf.setTitle(title)
        self.pdf.setAuthor("S3 Multiplying and Dividing")
        self.box(0, 0, 300, 158, PAPER)

    def box(self, x, y, w, h, color, radius=0):
        self.pdf.setFillColor(HexColor(color))
        self.pdf.roundRect(x, y, w, h, radius, fill=1, stroke=0)

    def dot(self, x, y, r, color):
        self.pdf.setFillColor(HexColor(color))
        self.pdf.circle(x, y, r, fill=1, stroke=0)

    def line(self, x, y, a, b, color=INK, width=1.3):
        self.pdf.setStrokeColor(HexColor(color))
        self.pdf.setLineWidth(width)
        self.pdf.line(x, y, a, b)

    def poly(self, points, color=INK):
        self.pdf.setFillColor(HexColor(color))
        path = self.pdf.beginPath()
        path.moveTo(*points[0])
        for point in points[1:]:
            path.lineTo(*point)
        path.close()
        self.pdf.drawPath(path, fill=1, stroke=0)

    def label(self, x, y, txt, size=11, color=INK):
        self.pdf.setFont("Helvetica-Bold", size)
        self.pdf.setFillColor(HexColor(color))
        self.pdf.drawCentredString(x, y - size * 0.34, str(txt))

    def arrow(self, x, y, a, b, color=AQUA, width=2):
        self.line(x, y, a, b, color, width)
        angle = atan2(y - b, x - a)
        for d in (-0.7, 0.7):
            self.line(a, b, a + cos(angle + d) * 5,
                      b + sin(angle + d) * 5, color, width)


def stamps(p):
    for y0, color, pale in [(88, AQUA, WATER), (20, CORAL, ROSE)]:
        for r in range(3):
            y = y0 + 20 * r
            for i in range(7):
                x = 12 + 23 * i
                p.box(x, y, 21, 18, color, 1.9)
                for j in range(3):
                    for k in (0, 21):
                        p.dot(x + k, y + 4 + j * 5, 0.95, PAPER)
                for j in range(4):
                    for k in (0, 18):
                        p.dot(x + 3 + j * 5, y + k, 0.95, PAPER)
                p.box(x + 3, y + 2.7, 15, 12.6, pale, 0.6)
                p.dot(x + 13.8, y + 11.6, 2.35, YELLOW)
                p.poly([(x + 4, y + 4), (x + 8.5, y + 11),
                        (x + 12, y + 6.5), (x + 14.3, y + 9),
                        (x + 17, y + 4)], color)
        p.line(180, y0 + 3, 180, y0 + 55, color, 1.7)
        for dy in (3, 55):
            p.line(176, y0 + dy, 180, y0 + dy, color, 1.7)
        p.box(189, y0 + 13, 101, 32, pale, 9)
        p.label(239.5, y0 + 29, "3 × 7 = 21", 15)
    p.pdf.setDash(1.8, 3.5)
    p.line(9, 83, 182, 83, INK, 1.35)
    p.pdf.setDash()
    p.dot(239.5, 83, 10, SUN)
    p.label(239.5, 83, "+", 17)
    p.label(91, 9, "21 + 21 = 42", 13)


def fish(p):
    for i, n in enumerate((1, 2, 4, 8)):
        x = 34.5 + 77 * i
        p.label(x, 147, f"{n} strip" + ("s" if i else ""))
        p.box(x - 29, 21, 58, 116, ICE, 7)
        for j in range(n):
            y = 79 + (n - 1 - j * 2) * 7
            new = 2 * j >= n
            p.box(x - 26, y - 6, 52, 12, ROSE if new else WATER, 3.2)
            for cx in (x - 15, x, x + 15):
                color = CORAL if new else AQUA
                p.poly([(cx - 6, y - 3), (cx - 1, y),
                        (cx - 6, y + 3)], color)
                p.pdf.setFillColor(HexColor(color))
                p.pdf.ellipse(cx - 3.4, y - 3.25, cx + 6, y + 3.25,
                              fill=1, stroke=0)
                p.dot(cx + 3.2, y + 0.65, 1.12, PAPER)
                p.dot(cx + 3.5, y + 0.65, 0.62, INK)
        p.label(x, 10.5, f"{3*n} fish", 12)
        if i < 3:
            p.arrow(x + 32, 79, x + 45, 79, BLUE)


def plums(p):
    p.box(9, 4, 140, 150, "#C9A36A", 9)
    p.box(12, 7, 134, 144, SUN, 7)
    for row in range(9):
        for column in range(7):
            x, y = 25 + column * 18, 141 - row * 13.7
            p.dot(x + 0.65, y - 0.7, 5.4, "#E5C989")
            p.dot(x, y, 5.3, "#6B427F")
            p.dot(x - 1.95, y + 1.5, 1.2, "#CBA9DB")
            p.line(x + 0.7, y + 4.4, x + 1.6, y + 6.45, INK, 0.7)
            p.poly([(x + 0.9, y + 5), (x + 3.3, y + 6.4),
                    (x + 6, y + 6.3), (x + 4.6, y + 4.2),
                    (x + 2.8, y + 3.8)], AQUA)
    p.box(4, 7, 150, 17, BLUE, 3)
    p.label(79, 15.5, "7 hidden", 11, PAPER)
    p.box(167, 103, 124, 44, ICE, 8)
    p.label(229, 136, "Full tray")
    p.label(229, 116, "10 × 7 = 70", 15)
    p.arrow(229, 98, 229, 84, CORAL)
    p.box(167, 36, 124, 43, WATER, 8)
    p.label(229, 68, "In sight")
    p.label(229, 48.5, "9 × 7 = 63", 15)
    p.arrow(203, 15.5, 160, 15.5, BLUE)
    p.label(250, 15.5, "Cover 7", 12)


def table(p):
    p.box(10, 7, 188, 144, MUTED, 7)
    for i in range(4):
        for j in range(4):
            x, y = 34 + 46.5 * j, 132.5 - 35.6 * i
            if min(i, j) == 0:
                color, txt = INK, PAPER
                if i == j:
                    value = "×"
                elif i == 0:
                    value = j + 5
                else:
                    value = i + 3
            else:
                txt = INK
                color = {(2, 2): WATER, (3, 1): SKY,
                         (3, 2): SUN}.get((i, j), PAPER)
                value = (i + 3) * (j + 5)
            p.box(x - 22.5, y - 17, 45, 34, color, 5)
            if (i, j) == (3, 2):
                shape = []
                for k in range(96):
                    t = k * tau / 96
                    r = 1 + 0.13 * cos(7*t) + 0.08 * sin(4*t)
                    shape.append((x + 15 * r * cos(t), y + 12.4 * r * sin(t)))
                p.poly(shape, CORAL)
                p.dot(x + 16.5, y + 10, 1.8, CORAL)
                p.dot(x - 19, y - 10, 1.2, CORAL)
                p.label(x, y, "?", 16, PAPER)
            else:
                p.label(x, y, value, 15, txt)
    p.arrow(127, 50.7, 127, 42, AQUA, 2.2)
    p.arrow(93, 25.7, 106, 25.7, BLUE, 2.2)
    p.box(207, 89, 85, 50, WATER, 9)
    p.label(249.5, 126, "From 35")
    p.arrow(231, 113, 231, 99, AQUA, 2.3)
    p.label(261, 106, "+ 7", 15)
    p.box(207, 20, 85, 50, SKY, 9)
    p.label(249.5, 57, "From 36")
    p.arrow(224, 38, 238, 38, BLUE, 2.3)
    p.label(261, 38, "+ 6", 15)


def trains(p):
    def cube(x, y, color):
        p.box(x - 4.35, y - 4.35, 8.7, 8.7, color, 1.25)
        p.line(x - 2.45, y + 2.45, x + 1.9, y + 2.45,
               WATER if color == AQUA else SKY, 0.8)

    p.box(7, 48, 41, 104, SKY, 5)
    p.box(7, 5, 41, 42, WATER, 5)
    for i in range(14):
        y = 144 - i * 9.8 - (5 if i >= 10 else 0)
        for j in range(3):
            cube(18 + 9.5 * j, y, BLUE if i < 10 else AQUA)
    p.label(89, 115, "10 trains")
    p.label(89, 96, "30 cubes", 13)
    p.label(89, 34, "4 trains")
    p.label(89, 17, "12 cubes", 13)
    p.dot(89, 62, 11, SUN)
    p.label(89, 62, "+", 16)
    p.arrow(128, 76, 151, 76, CORAL, 2.6)
    p.label(222, 146, "4 tens and 2 ones", 12)
    for i in range(4):
        x = 171 + 19 * i
        color, pale = (BLUE, SKY) if i < 3 else (AQUA, WATER)
        p.box(x - 7, 32, 14, 101, pale, 5)
        for j in range(10):
            cube(x, 39.75 + 9.5 * j, color)
    p.line(243, 36, 243, 129, MUTED, 1.2)
    for x in (258, 273):
        cube(x, 39.75, AQUA)
    p.box(153, 4, 138, 22, SUN, 7)
    p.label(222, 15, "14 × 3 = 42", 14)


def artB():
    titles = ["A cut between rows", "The fish copy machine",
              "One row under cover", "A splash in the times table",
              "Short trains and long sticks"]
    for n, draw in enumerate((stamps, fish, plums, table, trains), 6):
        path = HERE / f"fig{n}.pdf"
        plate = Plate(path, titles[n - 6])
        draw(plate)
        plate.pdf.showPage()
        plate.pdf.save()
        with pymupdf.open(path) as doc:
            page = doc[0]
            assert len(doc) == 1 and tuple(page.rect) == (0, 0, 300, 158)
            page.get_pixmap(matrix=pymupdf.Matrix(3, 3)).save(
                str(path.with_suffix(".png")))


if __name__ == "__main__":
    artB()
