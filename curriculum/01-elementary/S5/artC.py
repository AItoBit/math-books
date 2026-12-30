"""Original paper, ribbon and tile models for S5."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

BASE = Path(__file__).resolve().parent
INK, TEAL, BLUE = '#19324C', '#087F79', '#296AA6'
GOLD, RED = '#FFC852', '#DF6248'
MINT, ICE, CREAM = '#D3F0E8', '#EEF5F9', '#FFF1D2'
WHITE, GREY, RUST = '#FFFFFF', '#7794A9', '#A43726'


def pen(color, w=1):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(w)


def box(x, y, w, h, color, radius=0, edge=None, weight=1):
    c.setFillColor(HexColor(color))
    pen(edge or color, weight)
    c.roundRect(x, y, w, h, radius, fill=1, stroke=int(bool(edge)))


def label(x, y, txt, size=12, color=INK):
    c.setFont('Helvetica-Bold', size)
    c.setFillColor(HexColor(color))
    c.drawCentredString(x, y, str(txt))


def line(x1, y1, x2, y2, color=INK, w=1):
    pen(color, w)
    c.line(x1, y1, x2, y2)


def disc(x, y, r, color, border=None, w=1):
    pen(border or color,w)
    c.setFillColor(HexColor(color))
    c.circle(x, y, r, fill=1, stroke=int(bool(border)))


def poly(points, color, border=None, w=1):
    c.setFillColor(HexColor(color))
    pen(border or color, w)
    p = c.beginPath()
    p.moveTo(*points[0])
    for point in points[1:]:
        p.lineTo(*point)
    p.close()
    c.drawPath(p, fill=1, stroke=int(bool(border)))


def frac(x, y, a, b, size=12, color=INK):
    radius=size*(.52 if max(a,b)<10 else .72)
    label(x,y+2.5,a,size,color)
    line(x-radius,y,x+radius,y,color,1)
    label(x,y-size*.9,b,size,color)


def crossed(x, y, a, b):
    line(x,y,a,b,WHITE,4)
    line(x,y,a,b,RUST,2.4)


def ribbons():
    for level, (y,n) in enumerate([(131,3),(87,2),(29,5)]):
        frac(37,y,n,8,14)
        if level:
            label(14,y-5,'+' if level==1 else '=',17)
        for k in range(8):
            col = WHITE
            if k<n:
                col = RED if level==0 or (level==2 and k<3) else BLUE
            x=58+28*k
            box(x,y-13,28,26,col,0,INK,.95)
            if k<n:
                for edge in [-9,9]:
                    for j in [4,12,20]:
                        line(x+j,y+edge,x+j+3,y+edge,WHITE,.85)
        if level==2:
            line(142,y-14,142,y+14,INK,1.5)
            disc(142,y,3.5,GOLD,INK,.85)
    line(9,58,289,58,INK,1.8)


def panel():
    box(11,10,178,138,WHITE,7,INK,1.25)
    for j in range(3):
        for i in range(4):
            x=20+40*i
            y=99-40*j
            covered=j*4+i<7
            box(x,y,40,40,TEAL if covered else WHITE,0,INK,1)
            if covered:
                poly([(x+20,y+31),(x+29,y+20),(x+20,y+9),(x+11,y+20)],MINT)
                poly([(x+20,y+31),(x+20,y+9),(x+11,y+20)],GOLD)
            else:
                c.setDash(2,2)
                box(x+5,y+5,30,30,WHITE,1,GREY,.85)
                c.setDash()
    for y,n,t,col in [(119,7,'Covered',TEAL),(39,5,'Bare',INK)]:
        line(180,y,211,y,col,1.5)
        disc(180,y,2.6,col)
        box(211,y-31,78,62,MINT if n==7 else WHITE,7,col,1)
        label(250,y+11,t,11,col)
        frac(250,y-9,n,12,13,col)


def grid(x, kind):
    for j in range(2):
        for i in range(3):
            col = WHITE
            if kind in [0,2] and j==0:
                col=GOLD
            if (kind==1 and i==0) or (kind==2 and j==1 and i<2):
                col=BLUE
            box(x+i*24,96-j*24,24,24,col)
    for j in range(3):
        w=2 if j==1 and kind==0 else 1
        line(x,72+24*j,x+72,72+24*j,INK,w)
    for i in range(4):
        w=2 if i==1 and kind==1 else 1
        line(x+24*i,72,x+24*i,120,INK,w)
    for i in range(3):
        if kind in [0,2]:
            disc(x+12+24*i,108,3,INK)
    if kind==1:
        for j in range(2):
            disc(x+12,108-24*j,3,WHITE)
    if kind==2:
        for i in range(2):
            disc(x+12+24*i,84,3,WHITE)


def folded():
    for x,k,top,bottom in [(13,0,1,2),(114,1,1,3),(215,2,5,6)]:
        grid(x,k)
        if k==0:
            label(x+36,132,'One row',11)
        elif k==1:
            label(x+36,132,'One column',11)
        else:
            label(x+36,132,'Together',11)
        if k!=2:
            frac(x+16,37,top,bottom,13)
            label(x+36,33,'=',12)
            frac(x+56,37,3-k,6,13)
        else:
            frac(x+36,37,5,6,14)
    label(99.5,90,'+',18,TEAL)
    label(200.5,90,'=',18,TEAL)


def scissors(x,y):
    for angle in (-17,17):
        c.saveState()
        c.translate(x,y)
        c.rotate(angle)
        line(0,-9,0,14,INK,2.5)
        disc(0,18,4.6,GOLD,INK,1)
        disc(0,18,2,WHITE)
        c.restoreState()
    disc(x,y,2.5,RED,INK,.7)


def cutRibbon():
    x0=18
    dx=22
    for i in range(12):
        col=RED if i<3 else TEAL if i<10 else WHITE
        box(x0+i*dx,75,dx,23,col,0,INK,.8)
    c.setDash(2,2)
    line(x0+3*dx,70,x0+3*dx,117,INK,1.15)
    c.setDash()
    scissors(x0+3*dx,117)
    for i in range(13):
        x=x0+i*dx
        line(x,65,x,53 if i%2==0 else 57,INK,1.05)
        label(x,38,i,10)
    line(x0,65,x0+12*dx,65,INK,1.5)
    label(150,14,'Twelfths of a yard',11,INK)
    label(42,126,'Cut off',10,RUST)
    frac(42,112,1,4,9.5,RUST)
    label(154,127,'Left',10,TEAL)
    frac(154,112,7,12,10,TEAL)
    line(238,101,238,130,BLUE,1)
    disc(238,101,2,BLUE)
    frac(238,141,5,6,10.5,BLUE)
    label(277,113,'1 yd',9)
    line(282,101,282,110,INK,.8)


def bar(x,y,w,col):
    box(x,y,w,21,col,2,INK,.8)


def cutFifths():
    for y,n,d in [(131,3,1),(79,2,6),(27,1,2)]:
        label(20,y-6,n,16)
        frac(38,y,d,5,12)
        for k in range(n):
            x=58+68*k
            bar(x,y-10,60,GOLD if k==2 else BLUE)
            if y==79 and k==1:
                crossed(x+3,y-7,x+57,y+7)
        for j in range(d):
            x=58+68*n+12*j
            if y==79 and j==5:
                x+=8
            col=TEAL if j==d-1 else GOLD
            bar(x,y-10,12,col)
            if y==79 and j<4:
                crossed(x+1.5,y-7,x+10.5,y+7)
    line(194,117,194,95,INK,.8)
    line(254,117,254,95,INK,.8)
    label(224,102,'5 fifths',9.5,INK)
    label(217,23,'Keep these',11,TEAL)
    line(179,27,163,27,TEAL,1.5)
    poly([(159,27),(165,30),(165,24)],TEAL)


def artC():
    global c
    for n, fn in enumerate([ribbons,panel,folded,cutRibbon,cutFifths],11):
        path=BASE/f'fig{n}.pdf'
        c=Canvas(str(path),pagesize=(300,158),invariant=True)
        c.setLineCap(1)
        c.setLineJoin(1)
        box(0,0,300,158,ICE,8)
        fn()
        c.showPage()
        c.save()
        with pymupdf.open(path) as doc:
            doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3),alpha=False).save(path.with_suffix('.png'))


if __name__=='__main__':
    artC()
