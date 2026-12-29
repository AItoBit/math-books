"""Five original S5 illustrations about naming equal pieces."""
from pathlib import Path

import pymupdf
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

BASE = Path(__file__).resolve().parent
INK = "#19324C"
TEAL = "#087F79"
BLUE = "#296AA6"
GOLD = "#FFC852"
ORANGE = "#DF6248"
WHITE = "#FFFFFF"
ICE = "#E2F0FA"
MINT = "#C9EEE4"
GRAY = "#8DAEBE"
PAPER = "#F7FBFC"


def fill(col):
    c.setFillColor(HexColor(col))


def pen(col, width=1):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(width)


def box(x, y, w, h, col, edge=None, radius=0, width=1):
    fill(col)
    if edge:
        pen(edge, width)
    c.roundRect(x, y, w, h, radius,
                fill=1, stroke=int(edge is not None))


def line(x, y, u, v, col=INK, width=1):
    pen(col, width)
    c.line(x, y, u, v)


def dot(x, y, r, col):
    fill(col)
    c.circle(x, y, r, stroke=0, fill=1)


def label(x, y, text, size=13, col=INK):
    fill(col)
    c.setFont("Helvetica-Bold", size)
    c.drawCentredString(x, y, str(text))


def frac(x, y, n, d, size=15, col=INK):
    label(x, y+size*.25, n, size, col)
    line(x-size*.48, y, x+size*.48, y, col, 1.45)
    label(x, y-size*.95, d, size, col)


def triangle(points, col):
    s = c.beginPath()
    s.moveTo(*points[0])
    for pt in points[1:]:
        s.lineTo(*pt)
    s.close()
    fill(col)
    c.drawPath(s, fill=1, stroke=0)


def brace(a, b, y, h, col=INK):
    line(a, y, a, y+h, col, 1.25)
    line(a, y+h, b, y+h, col, 1.25)
    line(b, y, b, y+h, col, 1.25)


def folds():
    for y, n in [(100, 6), (31, 5)]:
        x = 18 + n*22
        for i in range(12):
            box(18+i*22, y, 22, 22,
                MINT if i < n else ICE, INK, width=.7)
        brace(18, x-3, y+27, 4, TEAL)
        brace(x+3, 282, y+27, 4, BLUE)
        label((18+x)/2, y+36, n, 15, TEAL)
        label((x+282)/2, y+36, 12-n, 15, BLUE)
        c.setDash(2, 2.5)
        line(x, y-5, x, y+29, INK, 1.6)
        c.setDash()
        triangle([(x-4, y-12), (x+4, y-12), (x, y-6)], ORANGE)
        label(x, y-23, "fold", 11)


def gold_panel():
    brace(22.5, 277.5, 123, 5)
    label(150, 135, "1 whole strip", 13)
    for i in range(15):
        box(22.5+17*i, 100, 17, 17,
            GOLD if i < 3 else ICE, GRAY, width=.55)
    for i in range(5):
        x = 22.5 + 51*i
        pen(INK, 1.35)
        c.rect(x, 100, 51, 17, stroke=1, fill=0)
        label(x+25.5, 82, i+1, 12)
    line(48, 74, 48, 59, TEAL, 1.5)
    triangle([(44, 62), (52, 62), (48, 55)], TEAL)
    for i in range(3):
        box(22.5+17*i, 35, 17, 17, GOLD, INK, width=.8)
    line(22.5, 14, 22.5, 55, INK, 1.8)
    dot(22.5, 55, 2.5, INK)
    label(123, 38, "1 panel", 14)
    label(159, 38, "=", 16)
    frac(180, 43, 1, 5, 17)
    label(234, 38, "of the strip", 13)


def blue_tiles():
    for y, seq in [(91,[1,0,1,0,1]), (18,[1,1,1,0,0])]:
        for i, blue in enumerate(seq):
            x = 18 + 43*i
            box(x, y, 34, 34, GRAY, radius=3)
            box(x, y+3, 34, 34, BLUE if blue else WHITE,
                INK, radius=3)
        frac(264, y+20, 3, 5, 21)
    label(121, 137, "First row", 12)
    label(121, 64, "Same tiles, new places", 12)


def ant():
    x = 210
    for i in range(8):
        box(30+30*i, 43, 30, 30, ICE if i%4 < 2 else MINT,
            GRAY, width=.65)
    line(15, 74, 285, 74, INK, 1.55)
    triangle([(284,70),(292,74),(284,78)],INK)
    for i in range(5):
        p = 30+60*i
        line(p, 68, p, 81, INK, 1.6)
        if i in (0,4):
            label(p, 18, int(i == 4), 15)
        else:
            frac(p, 23, i, 4, 14)
    for i in range(3):
        a = 30+60*i
        pen(TEAL, 1.65)
        c.bezier(a, 83, a+8, 126, a+48, 126, a+58, 87)
        triangle([(a+52, 90), (a+61, 92), (a+59, 82)], TEAL)
    dot(x,74,5,ORANGE)
    # Little ant above the third landing.
    x += 9
    for i in (-9,0,9):
        line(x+i/2, 119, x+i*1.55, 110, INK, 1.4)
        line(x+i*1.55, 110, x+i*1.85, 110, INK, 1.4)
    dot(x-10, 123, 8, INK)
    dot(x, 122, 5, INK)
    dot(x+10, 126, 8, INK)
    for k in (-1,1):
        line(x+10,130,x+10+k*6,140,INK,1.4)
        dot(x+10+k*6,140,1.7,INK)
    dot(x+13, 128, 2.2, WHITE)
    dot(x+13.5, 128, 1, INK)
    label(62, 134, "3 hops", 14, TEAL)


def ribbon():
    for x, title in ((26, "1 tail"), (134, "1 tail"), (242, "1 third")):
        count = 1 if x == 242 else 3
        edge = x + 32*count
        label((x+edge)/2, 130, title, 12)
        brace(x, edge, 116, 5)
        for i in range(count):
            a = x+i*32
            col = GOLD if count == 1 else MINT
            box(a, 83, 32, 28, col, INK, width=.95)
            c.setDash(2,2)
            line(a+3,88,a+29,88,TEAL if count>1 else INK,.75)
            line(a+3,106,a+29,106,TEAL if count>1 else INK,.75)
            c.setDash()
    frac(104, 40, 7, 3, 20)
    label(135, 32, "=", 23)
    label(167, 30, 2, 29)
    frac(188, 40, 1, 3, 20)


def artA():
    global c
    for i, paint in enumerate([folds, gold_panel, blue_tiles, ant, ribbon], 1):
        name = BASE / f"fig{i}.pdf"
        c = Canvas(str(name), pagesize=(300,158), invariant=True)
        c.setTitle(f"S5 Equal pieces {i}")
        c.setLineJoin(1)
        c.setLineCap(1)
        box(0, 0, 300, 158, PAPER)
        paint()
        c.showPage()
        c.save()
        with pymupdf.open(name) as f:
            pic = f[0].get_pixmap(matrix=pymupdf.Matrix(3,3))
            pic.save(str(name.with_suffix(".png")))


if __name__ == "__main__":
    artA()
