"""Five original S6 illustrations about decimal places."""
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
GREEN = "#347947"
LIGHT = "#78B85C"
CLAY = "#B34C32"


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



def leaf(x, y, dx, dy, col):
    p = c.beginPath()
    p.moveTo(x, y)
    p.curveTo(x+dx*.1, y+dy*.95, x+dx*.65,
              y+dy*1.2, x+dx, y+dy)
    p.curveTo(x+dx*.9, y+dy*.1, x+dx*.55,
              y-dy*.12, x, y)
    p.close()
    fill(col)
    c.drawPath(p, fill=1, stroke=0)


def sprout(x,y,sz=1):
    line(x,y,x,y+16*sz,GREEN,1.65*sz)
    leaf(x,y+11*sz,-10*sz,7*sz,GREEN)
    leaf(x,y+14*sz,9.5*sz,8*sz,LIGHT)


def tray():
    box(11,75,278,47,TEAL,radius=5)
    box(11,82,278,43,MINT,TEAL,4,1.4)
    for i in range(10):
        x = 28.5+27*i
        box(x-10.8,87,21.6,33,WHITE,INK,2,.8)
        if i<3:
            box(x-10,88,20,13,"#97613F",radius=1)
            sprout(x,98,.93)
            for dx,dy in ((-6,94),(5,91),(4,98)):
                dot(x+dx,dy,1.1,GOLD)
    brace(15,95,69,-5,GREEN)
    label(55,46,"3 planted",13,GREEN)
    label(155,37,"0.3",28)
    label(155,20,"tray",13)
    label(194,38,"=",16)
    frac(238,43,3,10,16)
    label(150,136,"10 equal pockets",12)


def beds():
    for x, n, col, txt, name in [(22,6,GOLD,"0.06","6 squares"),
                                  (173,60,BLUE,"0.60","6 rows")]:
        label(x+52.5,137,name,13)
        for j in range(100):
            a = x + (j%10)*10.5
            b = 25 + (9-j//10)*10.5
            active = j < n
            box(a,b,10.5,10.5,col if active else WHITE,
                WHITE if active else GRAY,width=.5)
            if active:
                dot(a+5.25,b+5.25,1.5,WHITE if n==60 else INK)
        pen(INK,1.1)
        c.rect(x,25,105,105,stroke=1,fill=0)
        label(x+52.5,6,txt,16)


def ruler():
    # The zero mark is under the tip where the root leaves the seed.
    x = 45
    box(20,42,262,49,"#FFF1CF","#B47E2E",3,1.05)
    for i in range(21):
        a = x+11*i
        length = 22 if i%5 == 0 else 10
        line(a,91,a,91-length,INK,1.15 if i%5==0 else .85)
        if i%5 == 0 or i == 14:
            label(a,52 if i!=14 else 67,i,
                  11.5 if i!=14 else 10.7,INK if i!=14 else CLAY)
    c.saveState()
    c.translate(35,102)
    c.rotate(-18)
    fill("#BD8750")
    pen("#70441F",1.15)
    c.ellipse(-13,-8,11,8,stroke=1,fill=1)
    line(-8,0,8,0,"#70441F",1.3)
    c.restoreState()
    line(x,102,x+150,102,GREEN,5.5)
    line(x,102,x+150,102,WHITE,3.8)
    triangle([(x+145,105),(x+154,102),(x+145,99)],GREEN)
    for i in (9,33,61,88,105,124):
        line(x+i,103,x+i+5,107,GREEN,1)
    for i in (0,14):
        a = x+11*i
        line(a,98,a,90,CLAY,1.3)
    brace(x,x+154,112,5,TEAL)
    label(x+77,126,"14 millimeters",14,TEAL)
    label(150,15,"14 mm = 0.014 meter",15)


def flowerpot(x,y):
    sprout(x,y+11,1.25)
    p = c.beginPath()
    p.moveTo(x-11,y+16)
    p.lineTo(x-8,y)
    p.lineTo(x+8,y)
    p.lineTo(x+11,y+16)
    p.close()
    fill(ORANGE)
    pen(CLAY,.95)
    c.drawPath(p,fill=1,stroke=1)
    box(x-13,y+12,26,5,"#EE8669",CLAY,1,.9)


def axis(y):
    line(13,y,284,y,INK,1.5)
    triangle([(283,y+4),(292,y),(283,y-4)],INK)
    for i in range(11):
        x = 30+24*i
        line(x,y-5,x,y+5,INK,1.1)


def pots():
    axis(56)
    label(30,34,"0.50",13)
    label(150,9,"meters from the gate",12,TEAL)
    for i in (3,8,10):
        x = 30+24*i
        flowerpot(x,82)
        line(x,81,x,60,TEAL,1.6)
        dot(x,56,4.2,TEAL)
        label(x,34,f"0.{50+i}",13)


def tie():
    axis(65)
    for x,txt in [(30,"0.9"),(150,"0.95"),(270,"1.0")]:
        if x == 270:
            box(247,28,46,26,MINT,GREEN,5,1.25)
        label(x,36,txt,16,GREEN if x==270 else INK)
        dot(x,65,4.5,ORANGE if x==150 else TEAL)
    for x in (30,150):
        brace(x+2,x+118,82,6,TEAL)
        label(x+60,98,"5 steps",13,TEAL)
    line(150,71,150,88,ORANGE,1.5)
    label(150,129,"Nearest tenth",14)
    label(150,9,"meters",11)


def artA():
    global c
    for i, paint in enumerate([tray, beds, ruler, pots, tie], 1):
        name = BASE / f"fig{i}.pdf"
        c = Canvas(str(name), pagesize=(300,158), invariant=True)
        c.setTitle(f"S6 Decimal places {i}")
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
