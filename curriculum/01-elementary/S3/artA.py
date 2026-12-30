"""Illustrations for S3 Groups. Draw in points, then rasterize for EPUB."""
from pathlib import Path

import pymupdf
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
INK = "#12334B"
CORAL = "#D74A42"
AQUA = "#168476"
YELLOW = "#FFBF45"
BLUE = "#2177AF"
PAPER = "#F7FBFC"
WHITE = "#FFFFFF"
DOUGH = "#F1B766"

def fill(s):
    p.setFillColor(HexColor(s))

def stroke(s, w=1):
    p.setStrokeColor(HexColor(s))
    p.setLineWidth(w)

def line(x, y, a, b, color=INK, w=1.5):
    stroke(color, w)
    p.line(x, y, a, b)

def label(x, y, value, size=13, color=INK):
    p.setFont("Helvetica-Bold", size)
    fill(color)
    p.drawCentredString(x, y, str(value))

def disc(x, y, r, color, edge=None, w=1):
    fill(color)
    if edge:
        stroke(edge, w)
    p.circle(x, y, r, fill=1, stroke=int(edge is not None))

def rect(x, y, w, h, radius, color, edge=None, thick=1):
    fill(color)
    if edge:
        stroke(edge, thick)
    p.roundRect(x, y, w, h, radius, fill=1, stroke=int(edge is not None))

def shape(points, color, edge=None, w=1):
    a=p.beginPath()
    a.moveTo(*points[0])
    for q in points[1:]:
        if len(q)==2:
            a.lineTo(*q)
        else:
            a.curveTo(*q)
    a.close()
    fill(color)
    if edge:
        stroke(edge,w)
    p.drawPath(a, fill=1, stroke=int(edge is not None))

def strawberry(x, y):
    p.saveState()
    p.translate(x, y)
    shape([(-10,4), (-9,10,-4,10,0,9),
           (7,11,12,7,10,1), (9,-4,3,-11,0,-11),
           (-3,-11,-11,-1,-10,4)], CORAL, "#B23131", .7)
    shape([(0,8),(-7,12),(-5,8),(-10,6),(-3,6),
           (0,3),(3,6),(9,6),(5,8),(6,12)], AQUA)
    for a,b in ((-5,1),(0,0),(5,1),(-2,-5),(2,-5)):
        disc(a,b,.94,"#FFE698")
    p.restoreState()

def fruit():
    for x in (54,150,246):
        disc(x,91,43,"#DDE9EA")
        disc(x,94,42,WHITE,BLUE,1.9)
        disc(x,94,35,"#EBF7FC","#ACD6EB",1)
        for a in (-13,13):
            for b in (-14,14):
                strawberry(x+a,94+b)
    for x,t in [(54,4),(102,"+"),(150,4),(198,"+"),(246,4)]:
        label(x,21,t,18,BLUE if isinstance(t,int) else INK)

def bunny(x,y):
    p.saveState()
    p.translate(x,y)
    for a,b,r in [(-4,8,27),(3,8,-4)]:
        p.saveState()
        p.translate(a,b)
        p.rotate(r)
        rect(-4,0,8,24,4,WHITE,INK,1.2)
        rect(-1.6,3,3.2,17,1.6,"#F38A8C")
        p.restoreState()
    disc(0,0,14,WHITE,INK,1.3)
    disc(-6,2,1.55,INK)
    disc(6,2,1.55,INK)
    disc(-10,-3,2,"#F9AA97")
    disc(10,-3,2,"#F9AA97")
    shape([(-2.4,-1),(2.4,-1),(0,-4)],CORAL)
    stroke(INK,1)
    p.bezier(-4,-5,-2,-7,-1,-6,0,-4)
    p.bezier(4,-5,2,-7,1,-6,0,-4)
    p.restoreState()

def jumps():
    x=lambda k: 24 + 21*k
    line(11,43,287,43,INK,2)
    shape([(294,43),(286,47),(286,39)],INK)
    for k in range(13):
        line(x(k),39,x(k),47)
        if k%3==0:
            color=BLUE if k else AQUA
            disc(x(k),43,4.3,color,WHITE,.7)
            disc(x(k),21,10.6,color)
            label(x(k),17,k,12,WHITE)
        else:
            label(x(k),17,k,11)
    for k in (0,3,6,9):
        a=x(k)
        b=x(k+3)
        stroke(BLUE,2.3)
        p.bezier(a,51,a+6,99,b-7,99,b-1,56)
        shape([(b,49),(b-7,60),(b+3,59)],BLUE)
        label((a+b)/2,94,"+3",13,BLUE)
    bunny(26,110)
    label(166,121,"4 × 3 = 12",18)

def window(x,y,turned):
    w,h=(3,5) if turned else (5,3)
    rect(x-4,y-5,w*22+8,h*22+8,3,"#D0E2E9")
    rect(x-4,y-4,w*22+8,h*22+8,3,INK)
    for i in range(w):
        for j in range(h):
            lit=(j==h-1 if turned else i==0)
            a=x+22*i
            b=y+22*j
            rect(a+.8,b+.8,20.4,20.4,1.6,
                 YELLOW if lit else "#B9E3F7")
            line(a+4,b+12,a+10,b+18,WHITE,1.5)
            line(a+5,b+7,a+8,b+10,WHITE,1.1)

def panes():
    window(15,53,False)
    window(209,31,True)
    stroke(AQUA,3)
    p.bezier(141,77,146,116,183,116,188,82)
    shape([(189,74),(180,86),(195,85)],AQUA)
    label(70,8,"3 × 5",15)
    label(242,8,"5 × 3",15)

def lemon(x,y,r):
    p.saveState()
    p.translate(x,y)
    p.scale(r,r)
    shape([(-1,0),(-.5,1,.5,1,1,0),
           (.6,-1,-.6,-1,-1,0)],"#FFD344","#AC780F",.1)
    shape([(.4,.5),(.45,1.1,.9,1,1,1),
           (.92,.66,.75,.45,.4,.5)],AQUA)
    line(-.31,.36,-.53,.16,WHITE,.15)
    p.restoreState()

def basket(x,y,n):
    p.saveState()
    p.translate(x,y)
    stroke("#AD6826",2.4)
    p.bezier(-14,0,-13,28,13,28,14,0)
    rect(-17,-6,34,10,5,"#FFECC9","#A9682A",1)
    if n==1:
        lemon(0,8,7.6)
    if n==4:
        for dx,dy in [(-6,5),(6,5),(-6,13),(6,13)]:
            lemon(dx,dy,5.0)
    shape([(-16,1),(16,1),(12,-13),(-12,-13)],
          DOUGH,"#A9682A",1.1)
    for a in (-9,-3,3,9):
        line(a,-3,.8*a,-11,"#C48A44",1.1)
    line(-13,-7,13,-7,"#C48A44",1.2)
    rect(-18,-2,36,4,1.9,"#DA9047","#A9682A",.8)
    p.restoreState()

def baskets():
    for y in (104,54):
        line(13,y,287,y,"#C3D9E0",1)
    for row,(a,b) in enumerate(((4,0),(1,4),(4,1))):
        y=126-50*row
        for col in range(a):
            basket(30+46*col,y,b)
        label(241,y-3,f"{a} × {b} = {a*b}",15,INK)

def hand(x,y,mirror,color):
    p.saveState()
    p.translate(x,y)
    p.scale(-.91 if mirror else .91,1)
    # One open hand. Four rounded upright fingers and a separate thumb.
    shape([(-10,-24),(-10,-18),(-20,-6),(-22,1),
           (-24,7,-20,9,-17,5),(-12,0),
           (-13,20),(-13,26,-8,26,-8,20),
           (-7,8),(-6,28),(-6,34,-1,34,-1,28),
           (-.3,9),(1,31),(1,37,6,37,6,31),
           (6.6,8),(8.5,24),(9,30,14,29,14,24),
           (13,3),(13,-10,9,-13,9,-19),(9,-24)],color)
    p.restoreState()

def poster():
    for i,(x,col) in enumerate(((52,AQUA),(150,BLUE),(248,CORAL))):
        rect(x-46,44,92,91,21,WHITE,col,1.7)
        hand(x-20.5,87,False,col)
        hand(x+20.5,87,True,col)
        label(x,18,(i+1)*10,17,INK)

def artA():
    global p
    for i,fn in enumerate([fruit,jumps,panes,baskets,poster],1):
        name=HERE/f"fig{i}.pdf"
        p=Canvas(str(name),pagesize=(300,158),invariant=True)
        p.setTitle(f"S3 Groups {i}")
        p.setLineJoin(1)
        p.setLineCap(1)
        rect(0,0,300,158,0,PAPER)
        fn()
        p.showPage()
        p.save()
        with pymupdf.open(name) as doc:
            pixels=doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3))
            pixels.save(str(name.with_suffix(".png")))

if __name__=="__main__":
    artA()
