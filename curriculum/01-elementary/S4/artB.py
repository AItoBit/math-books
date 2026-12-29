"""S4 Part II. Generate five original print and screen diagrams."""
import math
from pathlib import Path

import pymupdf
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent
INK = "#19324C"
TEAL = "#087F79"
ORANGE = "#DF6248"
GOLD = "#FFC852"
BLUE = "#296AA6"
WHITE = "#FFFFFF"
PALE = "#F2F7FA"
MINT = "#D8F3EB"
PEACH = "#FFE7DF"
YOLK = "#FFF1CC"
SKY = "#DFEEFD"
GRAY = "#A7BBCB"


class Drawing:
    def __init__(self, output, name):
        c = self.c = Canvas(str(output), pagesize=(300, 158), invariant=True)
        c.setTitle(name)
        c.setAuthor("S4 Big Numbers")
        c.setLineCap(1)
        c.setLineJoin(1)
        self.rect(0, 0, 300, 158, WHITE)

    def ink(self, color):
        self.c.setFillColor(HexColor(color))

    def rect(self, x, y, w, h, color, r=0):
        self.ink(color)
        self.c.roundRect(x, y, w, h, r, stroke=0, fill=1)

    def point(self, x, y, radius, color):
        self.ink(color)
        self.c.circle(x, y, radius, stroke=0, fill=1)

    def path(self, pts, color):
        self.ink(color)
        p = self.c.beginPath()
        p.moveTo(*pts[0])
        for point in pts[1:]:
            p.lineTo(*point)
        p.close()
        self.c.drawPath(p, stroke=0, fill=1)

    def label(self, x, y, text, size=11, color=INK):
        self.ink(color)
        self.c.setFont("Helvetica-Bold", size)
        self.c.drawCentredString(x, y - 0.345 * size, str(text))

    def pen(self, color, width):
        self.c.setStrokeColor(HexColor(color))
        self.c.setLineWidth(width)

    def line(self, x1, y1, x2, y2, color=INK, width=1.5):
        self.pen(color, width)
        self.c.line(x1, y1, x2, y2)

    def tip(self, x, y, angle, color, scale=5):
        def side(d):
            a = math.radians(angle + d)
            return x - scale * math.cos(a), y - scale * math.sin(a)
        self.path([(x, y), side(32), side(-32)], color)

    def arrow(self, x1, y1, x2, y2, color=TEAL, width=2.2):
        a = math.degrees(math.atan2(y2-y1, x2-x1))
        self.line(x1, y1, x2 - 3*math.cos(math.radians(a)),
                  y2 - 3*math.sin(math.radians(a)), color, width)
        self.tip(x2, y2, a, color, 7)


def scoreboard(d):
    d.rect(4, 7, 292, 118, INK, 13)
    d.rect(5, 124, 290, 1, WHITE)
    d.rect(90, 26, 40, 108, GOLD, 8)
    for row, digits in enumerate(["64892", "65013"]):
        y = 99 - row * 48
        name, color = (("Foxes", PEACH), ("Owls", MINT))[row]
        d.rect(8, y-19, 42, 38, color, 7)
        d.label(29, y-12.2, name, 9)
        x = 29
        if row == 0:
            d.path([(x-11,y+15), (x-4,y+10), (x+4,y+10),
                    (x+11,y+15), (x+10,y+1), (x,y-5),
                    (x-10,y+1)], ORANGE)
            for s in [-1, 1]:
                d.path([(x+s*10,y+2),(x+s*7,y+4),
                        (x,y-3),(x,y-5)], WHITE)
                d.point(x+s*4.2, y+5.2, 1.35, INK)
            d.point(x, y-3.5, 1.65, INK)
        else:
            d.point(x, y+4.5, 10, TEAL)
            for s in [-1, 1]:
                d.path([(x+s*10,y+15), (x+s*3,y+11),
                        (x+s*9,y+6)], TEAL)
                d.point(x+s*4.4, y+5.6, 4.5, WHITE)
                d.point(x+s*4.4, y+5.6, 2.3, INK)
            d.path([(x-2.5,y+2), (x+2.5,y+2), (x,y-2)], GOLD)
        for i, digit in enumerate(digits):
            x = (70, 110, 167, 214, 261)[i]
            d.rect(x-16, y-19, 32, 38, GOLD if i == 1 else WHITE, 5)
            d.label(x, y, digit, 29)
        d.label(141, y-5, ",", 31, WHITE)

    d.label(110, 149, "Thousands", 12)
    d.arrow(110, 140, 110, 123, ORANGE, 2.6)
    for x,y in ((13,17), (287,17)):
        d.point(x, y, 2, GRAY)
    d.label(165, 17, "64,892 < 65,013", 11, WHITE)


def trail(d):
    def tree(x, y, s):
        d.rect(x-1.5*s, y, 3*s, 12*s, "#925A32")
        for h, w in [(5, 10), (12, 8)]:
            d.path([(x-w*s, y+h*s), (x+w*s, y+h*s),
                    (x, y+(h+13)*s)], TEAL)
    d.rect(5, 92, 290, 62, PALE, 10)
    d.point(267, 134, 10, GOLD)
    d.path([(6,95), (39,140), (66,116), (105,148), (161,105),
            (192,137), (234,103), (292,116), (292,92), (6,92)], SKY)
    d.path([(6,92), (6,106), (54,119), (127,102), (197,124),
            (245,108), (294,112), (294,92)], MINT)
    d.line(7, 94, 293, 94, INK, 1.6)
    for i in range(5):
        x = 26 + i*62
        d.rect(x-2, 95, 4, 34, INK)
        if 0 < i < 4:
            tree(x+5, 95, 1.55)
            tree(x-8, 95, 1.08)
        else:
            d.rect(x-19, 113, 38, 18, BLUE, 3.5)
            d.label(x, 122.4, "1,200" if i == 0 else "1,800", 11, WHITE)
        d.line(x, 47, x, 58, INK)
        if i < 4:
            d.pen(TEAL, 2.2)
            d.c.bezier(x+1, 58, x+12, 89, x+48, 89, x+59, 62)
            d.tip(x+61, 57, -70, TEAL, 7.5)
            d.label(x+31, 68, "+150", 10.5)
    d.line(14, 52.5, 286, 52.5, INK, 1.8)
    for i in range(5):
        x = 26 + 62*i
        d.point(x, 52.5, 3.5, ORANGE)
        d.label(x, 35, f"{1200 + 150*i:,}", 12)
    d.label(115, 12, "5 marks", 11, BLUE)
    d.point(150, 12, 2, GOLD)
    d.label(184, 12, "4 gaps", 11, TEAL)


def train_stops(d):
    for y, left, gap, rider, title in [
        (109, 320, 10, 325, "Tens"),
        (31, 300, 100, 325, "Hundreds")
    ]:
        d.rect(4, y-27, 292, 72, PALE, 8)
        a, b, x0 = 34, 266, 150
        d.line(a, y, b, y, INK, 1.7)
        for j in range(11):
            x = a + j * (b-a) / 10
            d.line(x, y-3, x, y+3, INK, 1.35)
        d.line(x0, y, x0, y+19, INK, 1.3)
        d.path([(x0, y+19), (x0+17, y+14), (x0, y+9)], GOLD)
        d.label(150, y-16, f"{left + gap//2}", 12)
        for edge, value in [(a, left), (b, left + gap)]:
            d.rect(edge-6.5, y-6.5, 13, 13, BLUE, 2)
            d.rect(edge-3, y-3, 6, 6, WHITE, 1)
            d.label(edge, y-16, value, 12)
        start = a + (rider-left) * (b-a) / gap
        d.point(start, y, 5.4, ORANGE)
        end = b if start >= x0 else a
        direction = 1 if end == b else -1
        d.arrow(start+direction*20, y+10, end, y+10, TEAL)
        d.label(start, y+32, "Start at " + str(rider), 12.5)
        d.label(247, y+32, title, 11, BLUE)


def counter(d):
    d.rect(88, 108, 124, 46, INK, 8)
    d.rect(100, 119, 100, 22, MINT, 3)
    d.label(150, 130.5, "24,000", 19)
    for x in [95, 205]:
        d.point(x, 130, 1.8, GRAY)
    d.line(150, 108, 150, 98, TEAL, 2.5)
    d.rect(73, 23, 154, 76, MINT, 10)
    d.label(150, 84, "Counts at the desk", 11, TEAL)
    d.label(111, 60, "23,500", 14)
    d.label(189, 60, "24,499", 14)
    for x in (144, 150, 156):
        d.point(x, 60, 1.5, INK)
    d.label(111, 39, "First", 10, TEAL)
    d.label(189, 39, "Last", 10, TEAL)
    for x, name, origin, result in [(36, "Before", "23,499", "23,000"),
                                     (264, "After", "24,500", "25,000")]:
        d.rect(x-30.5, 23, 61, 76, PEACH, 10)
        d.label(x, 84, name, 11)
        d.label(x, 60, origin, 14)
        d.arrow(x, 100, x, 115, ORANGE)
        d.rect(x-31, 119, 62, 22, INK, 4)
        d.label(x, 130, result, 13, WHITE)
    d.label(150, 10.5, "Round to the nearest thousand", 11)


def tickets(d):
    for cx, pair, base in ((86, "32", MINT), (214, "26", SKY)):
        d.rect(cx-44, 107, 88, 45, base, 7)
        for x in [cx-44, cx+44]:
            d.point(x, 129.5, 5, WHITE)
        d.c.setDash(2.0, 2.5)
        for x in [cx-33, cx+33]:
            d.line(x, 111, x, 148, GRAY, 1)
        d.c.setDash()
        d.label(cx-8.5, 129.5, pair, 24)
        d.rect(cx+8, 115, 19, 29, GOLD, 4)
        d.label(cx+17.5, 129.5, "?", 20)
    d.label(150, 129.5, "+", 21)
    d.rect(21, 61, 258, 34, PALE, 7)
    d.rect(21, 20, 258, 34, YOLK, 7)
    for y, caption, n1, n2, total in [(78, "Least", 320, 260, 580),
                                      (37, "Most", 329, 269, 598)]:
        d.label(49, y, caption, 12)
        d.label(100, y, n1, 15)
        d.label(130, y, "+", 14)
        d.label(161, y, n2, 15)
        d.label(194, y, "=", 14)
        d.rect(211, y-12, 58, 24, INK, 5)
        d.label(240, y, total, 15, WHITE)


def artB():
    for number, (name, draw) in enumerate([
        ("The first different window", scoreboard),
        ("Four gaps on the trail", trail),
        ("Two walks from 325", train_stops),
        ("One screen with many possible counts", counter),
        ("Tickets with a digit hidden", tickets),
    ], 6):
        path = ROOT / f"fig{number}.pdf"
        d = Drawing(path, name)
        draw(d)
        d.c.showPage()
        d.c.save()
        with pymupdf.open(path) as doc:
            assert len(doc) == 1 and tuple(doc[0].rect) == (0, 0, 300, 158)
            pic = doc[0].get_pixmap(matrix=pymupdf.Matrix(3, 3))
            pic.save(str(path.with_suffix(".png")))


if __name__ == "__main__":
    artB()
