"""Five place-value demonstrations for the calculation chapters."""
from pathlib import Path
from math import atan2, cos, sin, pi

from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

HERE = Path(__file__).resolve().parent
INK = '#19324C'
TEAL = '#087F79'
RUST = '#A03420'
ORANGE = '#DF6248'
GOLD = '#FFC852'
BLUE = '#296AA6'
WHITE = '#FFFFFF'
FAINT = '#EFF5F8'
SKY = '#DEEBF7'
MINT = '#E1F6ED'
SUN = '#FFF4DA'
EDGE = '#A8C0D1'


def style(fill, border=None, weight=1):
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(border or fill))
    c.setLineWidth(weight)


def box(x,y,w,h,col,r=4,edge=None,weight=1):
    style(col,edge,weight)
    c.roundRect(x,y,w,h,r,fill=1,stroke=int(bool(edge)))


def line(x,y,a,b,col=INK,w=1):
    style(col,None,w)
    c.line(x,y,a,b)


def word(x,y,s,size=12,col=INK):
    style(col)
    c.setFont('Helvetica-Bold',size)
    c.drawCentredString(x,y,str(s))


def circle(x,y,r,col,edge=None,width=1):
    style(col,edge,width)
    c.circle(x,y,r,fill=1,stroke=int(bool(edge)))


def arrow(x,y,a,b,col=TEAL,w=1.5,size=5):
    angle=atan2(b-y,a-x)
    dx,dy=cos(angle),sin(angle)
    line(x,y,a-size*.7*dx,b-size*.7*dy,col,w)
    p=c.beginPath()
    p.moveTo(a,b)
    for t in [-.65,.65]:
        p.lineTo(a-size*dx+size*t*dy,b-size*dy-size*t*dx)
    p.close()
    style(col)
    c.drawPath(p,stroke=0,fill=1)


def digits(xs,y,s,size=18,col=INK):
    for x,n in zip(xs,s):
        if n!=' ':
            word(x,y,n,size,col)


def places(xs):
    for i,(x,s) in enumerate(zip(xs,['Thousands','Hundreds','Tens','Ones'])):
        box(x-31,132,62,20,TEAL if i%2==0 else BLUE,4)
        word(x,138,s,9.5,WHITE)


def carry():
    xs=[62,127,192,257]
    places(xs)
    for x in xs:
        box(x-30,9,60,120,WHITE)
        box(x-30,9,60,29,MINT)
    for x in xs[:-1]:
        circle(x,114,10,GOLD,INK,.65)
        word(x,109,'1',14)
        arrow(x+52,105,x+14,114,RUST,1.5)
    digits(xs,77,'3786',21)
    digits(xs,49,' 647',21)
    word(18,50,'+',21)
    line(12,42,289,42,INK,1.8)
    digits(xs,15,'4433',21,TEAL)


def tradeZeros():
    xs=[49,116,183,250]
    places(xs)
    ys=[105,75,45,15]
    rows=[[5,0,0,2],[4,10,0,2],[4,9,10,2],[4,9,9,12]]
    for i,row in enumerate(rows):
        y=ys[i]
        for j,n in enumerate(row):
            col=WHITE
            if i>0 and j==i-1:
                col=SKY
            if i>0 and j==i:
                col=GOLD
            box(xs[j]-29,y-5,58,25,col)
            word(xs[j],y,n,16,BLUE if col==SKY else INK)
    for i in range(3):
        x=xs[i]
        y=ys[i]+4
        arrow(x+13,y-4,x+50,y-24,RUST,1.7,5.3)
    for y in [94,64,34]:
        arrow(9,y+5,9,y-4,TEAL,1.15,3.8)


def moves():
    xs=[73+40*i for i in range(6)]
    for x,n in zip(xs,['100,000','10,000','1,000','100','10','1']):
        box(x-19,134,38,20,INK,3)
        word(x,140,n,8.7,WHITE)
    for x in xs:
        box(x-18,5,36,125,WHITE)
    for row,factor in enumerate(['1 roll','10 rolls','100 rolls','1,000 rolls']):
        y=111-32*row
        word(26,y,factor,9,TEAL if row else INK)
        for k in range(3):
            x=xs[3-row+k]
            col=[BLUE,TEAL,GOLD][k]
            box(x-10,y-4,20,21,col,4)
            word(x,y,'407'[k],15,INK if k==2 else WHITE)
            if row and k==2:
                arrow(x+29,y+29,x+11,y+14,RUST,1.6,5)
        for k in range(row):
            word(xs[5-k],y,'0',15,INK)


def multiply():
    xs=[24+31*i for i in range(5)]
    for x in xs:
        box(x-14,14,28,125,SUN if x==117 else WHITE)
        box(x-14,14,28,27,MINT)
    for x,n in zip(xs[1:4],[2,4,4]):
        circle(x,122,10,GOLD,INK,.6)
        word(x,117,n,14)
    digits(xs,83,' 2478',20)
    digits(xs,55,'    6',20)
    word(xs[0],55,'×',20)
    line(10,46,162,46,INK,1.6)
    digits(xs,19,'14868',19,TEAL)
    box(174,13,119,128,WHITE,7,EDGE,.8)
    box(180,114,107,21,INK)
    word(233.5,120,'Tens column',11,WHITE)
    word(233.5,92,'6 × 7 = 42',15)
    word(233.5,71,'42 + 4 = 46',14,RUST)
    line(185,63,282,63,EDGE,.8)
    word(233.5,45,'Write 6 tens',11,TEAL)
    word(233.5,26,'Carry 4 hundreds',11,BLUE)
    arrow(130,118,167,108,RUST,1.6,5)


def divide():
    xs=[70,132,194,256]
    for i,x in enumerate(xs):
        box(x-28,17,56,118,WHITE)
        box(x-27,101,54,32,SUN if i==2 else MINT)
    digits(xs,108,'1608',23,TEAL)
    line(39,96,287,96,INK,1.8)
    line(39,96,39,57,INK,1.8)
    word(20,66,'4',22)
    for x,n in zip(xs,'6432'):
        word(x,65,n,23)
    for x,n in [(132,2),(256,3)]:
        circle(x-16,85,7.4,GOLD)
        word(x-16,81,n,11)
    for x in [70,194]:
        arrow(x+11,77,x+37,84,RUST,1.7,5.2)
    for x,n in zip(xs,['6 ÷ 4','24 ÷ 4','3 ÷ 4','32 ÷ 4']):
        box(x-26,22,52,23,SKY)
        word(x,29,n,11.5,BLUE)
    word(150,143,'One share',11,INK)


def artC():
    global c
    for n,draw in enumerate([carry,tradeZeros,moves,multiply,divide],11):
        path=HERE/f'fig{n}.pdf'
        c=Canvas(str(path),pagesize=(300,158),invariant=True)
        c.setLineCap(1)
        c.setLineJoin(1)
        box(0,0,300,158,FAINT,8)
        draw()
        c.showPage()
        c.save()
        with pymupdf.open(path) as pdf:
            pix=pdf[0].get_pixmap(matrix=pymupdf.Matrix(3,3),alpha=False)
            pix.save(path.with_suffix('.png'))


if __name__=='__main__':
    artC()
