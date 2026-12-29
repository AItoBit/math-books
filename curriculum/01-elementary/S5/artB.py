"""Original small diagrams for S5 Fractions, Part II."""
from pathlib import Path

import pymupdf
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
INK = "#19324C"
TEAL = "#087F79"
BLUE = "#296AA6"
GOLD = "#FFC852"
ORANGE = "#DF6248"
WHITE = "#FFFFFF"
CREAM = "#FFF0CD"
ICE = "#E8F1F9"
MINT = "#DBF1E8"
PAPER = "#FFF9ED"
SKY = "#F3F7FA"
PALE = "#A9C1D5"


class Plate:
    def __init__(self, path, title):
        self.pdf = Canvas(str(path), pagesize=(300, 158), invariant=True)
        self.pdf.setTitle(title)
        self.pdf.setAuthor("S5 Fractions")
        self.pdf.setLineJoin(1)
        self.pdf.setLineCap(1)
        self.rect(0, 0, 300, 158, WHITE)

    def rect(self, x, y, w, h, color, r=0):
        self.pdf.setFillColor(HexColor(color))
        self.pdf.roundRect(x, y, w, h, r, stroke=0, fill=1)

    def line(self, x, y, X, Y, color=INK, width=1):
        self.pdf.setStrokeColor(HexColor(color))
        self.pdf.setLineWidth(width)
        self.pdf.line(x, y, X, Y)

    def poly(self, pts, color):
        self.pdf.setFillColor(HexColor(color))
        path = self.pdf.beginPath()
        path.moveTo(*pts[0])
        for xy in pts[1:]:
            path.lineTo(*xy)
        path.close()
        self.pdf.drawPath(path, stroke=0, fill=1)

    def label(self, x, y, value, size=11, color=INK):
        self.pdf.setFillColor(HexColor(color))
        self.pdf.setFont("Helvetica-Bold", size)
        self.pdf.drawCentredString(x, y - 0.34*size, str(value))

    def frac(self, x, y, a, b, size=11, color=INK):
        half = max(len(str(a)), len(str(b))) * size * .24 + .36 * size
        self.label(x, y+size*.6, a, size, color)
        self.line(x-half, y, x+half, y, color, 1.25)
        self.label(x, y-size*.6, b, size, color)

    def strip(self, x, cy, w, h, n, colored, fill=BLUE, bg=WHITE):
        y = cy - h/2
        self.rect(x-1, y-1, w+2, h+2, INK, 2.4)
        self.rect(x, y, w, h, bg, 1.3)
        self.rect(x, y, w*colored/n, h, fill, 1.3)
        for i in range(1, n):
            u = x + i*w/n
            self.line(u, y+.25, u, y+h-.25, WHITE if i < colored else INK, 1.2)

    def diamond(self, x, y, h, w, left, right):
        self.poly([(x-w,y),(x,y+h),(x,y-h)], left)
        self.poly([(x+w,y),(x,y+h),(x,y-h)], right)


def paint(p):
    x, w = 57, 225
    edge = x + w*2/3
    p.label(124, 146, "End of the paint", 11)
    p.line(174, 146, edge-12, 146, INK, 1.15)
    p.diamond(edge, 146, 10, 9, GOLD, ORANGE)
    p.pdf.setDash(1.4, 3.1)
    p.line(edge, 135, edge, 3, ORANGE, 2)
    p.pdf.setDash()
    for a, b, y in [(2,3,116), (4,6,70), (6,9,24)]:
        p.frac(30, y, a, b, 15)
        p.strip(x, y, w, 26, b, a, BLUE, ICE)
        p.line(edge, y-14, edge, y+14, ORANGE, 2.2)


def borders(p):
    x0, dx = 48, 20
    for row, group in enumerate([1,2,4]):
        y = 131 - row*52
        p.frac(22, y, 8//group, 12//group, 13.5)
        for i in range(0, 12, group):
            x = x0+i*dx
            w = group * dx
            p.rect(x+0.7, y-16, w-1.4, 32, INK, 3.1)
            p.rect(x+2.2, y-14.5, w-4.4, 29, WHITE, 2)
            for j in range(group):
                u = x+(j+.5)*dx
                p.rect(u-6.5, y-13.3, 13, 26.6, ORANGE if i<8 else CREAM, 1.5)
                p.diamond(u, y, 7.5, 4.5,
                          WHITE if i < 8 else GOLD,
                          GOLD if i < 8 else "#BE762D")
    for y in (105, 53):
        p.pdf.setDash(1.5,3.5)
        p.line(11, y, 288, y, PALE, 1)
        p.pdf.setDash()


def ribbons(p):
    for row, title, bottom, top in [
            (0, "Same size of piece", (5,8), (3,8)),
            (1, "Same number of pieces", (3,4), (3,8))]:
        y = 153 - 77*row
        p.rect(5, y-70, 290, 70, SKY if row==0 else PAPER, 7)
        p.label(150, y-9, title, 11)
        for j, (colored, n) in enumerate([top, bottom]):
            y0 = y-28-27*j
            p.frac(28, y0, colored, n, 10.75)
            p.strip(50, y0, 232, 15, n, colored, BLUE if j==0 else TEAL)
        p.pdf.setDash(1.2,2.8)
        edge = 50+3*29
        p.line(edge, y-37, edge, y-46, ORANGE, 1.6)
        p.pdf.setDash()


def flags(p):
    x, unit = 14, 34
    half, end = x + 3.5*unit, x + 7*unit
    p.strip(x, 111, unit*7, 21, 7, 3, BLUE, ICE)
    p.rect(x+3*unit+.6, 101, unit-1.2, 20, GOLD)
    for u, color, label in [(half, ORANGE, "Half"), (end, TEAL, "One")]:
        p.line(u, 100, u, 151, INK, 1.4)
        p.poly([(u+.8,151), (u+21,145), (u+.8,139)], color)
        p.label(u - 19, 145, label, 11)
    for u, a in [(x+3*unit,3), (x+4*unit,4)]:
        p.line(u, 99, u, 94, INK, 1)
        p.frac(u, 81, a, 7, 11)
    p.pdf.setDash(1.5,2.5)
    p.line(end, 98, end, 5, TEAL, 1.8)
    p.pdf.setDash()
    for y, n in [(51,3), (17,4)]:
        for i in range(2):
            a = x + n*unit*i
            p.strip(a, y, n*unit, 21, n, n, BLUE if i==0 else TEAL)
            for j in range(n):
                p.diamond(a + (j+.5)*unit, y, 5, 4,
                          WHITE if i==0 else CREAM, GOLD)
        if n == 3:
            p.pdf.setDash(2,2.5)
            for v in (y-11, y+11):
                p.line(x+6*unit+2,v,end-2,v, INK, 1.1)
            p.pdf.setDash()
        p.line(end, y-13, end, y+13, ORANGE, 2.5)


def grid(p):
    size = 24
    for index, (cx, m, n, count, color, title) in enumerate([
            (79, 2, 3, 8, BLUE, "2 columns"),
            (221, 3, 4, 9, TEAL, "3 rows")]):
        x, y = cx - 1.5*size, 41
        p.label(cx, 148, title, 11)
        p.rect(x-1,y-1,3*size+2,4*size+2, INK, 3)
        for r in range(4):
            for j in range(3):
                col = color if (j<m if index==0 else r<m) else WHITE
                a, b = x+j*size, y+(3-r)*size
                p.rect(a+.65, b+.65, size-1.3, size-1.3, col, 1.5)
                if col != WHITE:
                    p.diamond(a+12, b+12, 6, 5, WHITE, GOLD)
        p.frac(cx-22, 20, m,n,13)
        p.label(cx, 20, "=", 14)
        p.frac(cx+22, 20, count, 12, 13)
    p.label(150, 89, "<", 27, INK)
    p.label(150, 20, "<", 18, INK)


def artB():
    figures = [("The paint stops here", paint),
               ("Larger frames around the same tiles", borders),
               ("Counts and sizes", ribbons),
               ("The flag inside a piece", flags),
               ("Two ways to shade the grid", grid)]
    for number, (title, draw) in enumerate(figures, 6):
        path = HERE / f"fig{number}.pdf"
        page = Plate(path, title)
        draw(page)
        page.pdf.showPage()
        page.pdf.save()
        with pymupdf.open(path) as doc:
            assert len(doc)==1 and tuple(doc[0].rect)==(0,0,300,158)
            pix = doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3))
            pix.save(str(path.with_suffix(".png")))


if __name__ == "__main__":
    artB()
