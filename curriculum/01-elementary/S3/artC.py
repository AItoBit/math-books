"""Five original, countable arrangements for S3, Chapters 11 to 15."""
from pathlib import Path
from math import cos, sin, pi
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

HERE = Path(__file__).resolve().parent
INK, CORAL, AQUA = '#12334B', '#D74A42', '#168476'
GOLD, BLUE, WHITE = '#FFBF45', '#2177AF', '#FFFFFF'
SKY, FOAM, SAND, ROSE = '#EAF6FD', '#ECF9F3', '#FFF4DA', '#FFEEE8'
TIMBER, COCOA = '#C68D55', '#76482D'


def style(fill, border=None, width=1):
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(border or fill))
    c.setLineWidth(width)


def label(x, y, value, size=11, color=INK):
    style(color)
    c.setFont('Helvetica-Bold', size)
    c.drawCentredString(x, y, str(value))


def line(x,y,a,b,color=INK,width=1):
    style(color, None, width)
    c.line(x,y,a,b)


def disc(x,y,r,color=INK,border=None,width=1):
    style(color,border,width)
    c.circle(x,y,r,stroke=int(bool(border)),fill=1)


def box(x,y,w,h,r,fill,border=None,width=1):
    style(fill,border,width)
    c.roundRect(x,y,w,h,r,stroke=int(bool(border)),fill=1)


def polygon(points,fill,border=None,width=1):
    style(fill,border,width)
    path=c.beginPath()
    path.moveTo(*points[0])
    for xy in points[1:]:
        path.lineTo(*xy)
    path.close()
    c.drawPath(path,stroke=int(bool(border)),fill=1)


def muffin(x,y,color):
    c.saveState()
    c.translate(x,y)
    polygon([(-8,1),(8,1),(6,-8),(-6,-8)],color,INK,.8)
    for k in (-4,0,4):
        line(k,-2,k*.8,-6,WHITE,.75)
    path=c.beginPath()
    path.moveTo(-8.5,0)
    path.curveTo(-11,5,-5,9,0,9)
    path.curveTo(6,9,11,4,8.5,0)
    path.curveTo(4,-1,-4,-1,-8.5,0)
    path.close()
    style('#FFCE81',COCOA,.9)
    c.drawPath(path,fill=1,stroke=1)
    for u,v in ((-5,3),(-1,6),(4,3)):
        disc(u,v,1.15,COCOA)
    c.restoreState()


def muffins():
    box(3,12,294,134,12,SKY)
    for x in range(14,290,15):
        for y in [21,137]:
            line(x,y,x+5,y,BLUE,1)
    for x in [54,150,246]:
        disc(x,76,45,'#B6D8E1')
        disc(x,80,45,WHITE,AQUA,1.5)
        disc(x,80,40,FOAM,'#ABDCD0',.85)
        positions=[(-12,14),(12,14),(-23,-8),(0,-13),(23,-8)]
        for (a,b),col in zip(positions,[CORAL,BLUE,GOLD,AQUA,'#9556AC']):
            muffin(x+a,80+b,col)


def flags():
    for k,col in enumerate([BLUE,CORAL,AQUA,BLUE,CORAL]):
        x=38+56*k
        c.saveState()
        c.translate(x,92)
        for j in range(4):
            c.saveState()
            c.rotate(30-20*j)
            line(0,-10,0,46,INK,1.45)
            polygon([(0,45),(11,39),(0,33)],col,INK,.7)
            disc(0,46,1.5,GOLD,INK,.6)
            c.restoreState()
        polygon([(0,0),(-9,5),(-9,-5)],GOLD,INK,.75)
        polygon([(0,0),(9,5),(9,-5)],GOLD,INK,.75)
        disc(0,0,2.4,CORAL,INK,.75)
        c.restoreState()
    line(10,30,290,30,INK,1.4)
    for k in range(6):
        x=10+56*k
        disc(x,30,3,INK)
        label(x,10,k*4,12)
        if k==5:
            continue
        style(AQUA,None,2)
        c.bezier(x+54,35,x+44,64,x+12,64,x+3,35)
        polygon([(x+2,33),(x+2,43),(x+9,40)],AQUA)
        label(x+28,64,'-4',10,AQUA)


def apple(x,y):
    c.saveState()
    c.translate(x,y)
    p=c.beginPath()
    p.moveTo(0,3.8)
    p.curveTo(-7.7,7,-7.3,-3.8,-3,-5)
    p.curveTo(-1,-5.6,-.4,-4.4,0,-5)
    p.curveTo(5.9,-7.4,8.8,7.6,0,3.8)
    p.close()
    style(CORAL,'#932D29',.7)
    c.drawPath(p,fill=1,stroke=1)
    line(0,3.5,-1,6,COCOA,.95)
    polygon([(0,4),(1.5,7),(4,7.2),(3.4,5)],AQUA)
    disc(-3,1.8,.92,WHITE)
    c.restoreState()


def tray(x,y,rows,cols):
    w,h=17*cols+14,17*rows+14
    box(x-w/2,y-h/2-2,w,h,6,TIMBER,COCOA,.8)
    box(x-w/2,y-h/2,w,h,6,'#FBD78A',COCOA,1.1)
    box(x-w/2+4,y-h/2+4,w-8,h-8,4,SAND,TIMBER,.6)
    for j in range(rows):
        b=y+(j-(rows-1)/2)*17
        if j:
            line(x-w/2+5,b-8,x+w/2-5,b-8,'#ECC89A',.65)
        for k in range(cols):
            apple(x+(k-(cols-1)/2)*17,b)


def apples():
    tray(68,87,4,6)
    tray(240,87,6,4)
    style(BLUE,None,3)
    c.bezier(138,85,143,115,182,115,186,85)
    polygon([(187,78),(179,89),(191,91)],BLUE)
    label(162,67,'Turn',11,BLUE)
    label(68,9,'4 × 6',15)
    label(240,9,'6 × 4',15)


def shell(x,y,color,r=9):
    c.saveState()
    c.translate(x,y)
    c.scale(r/10,r/10)
    p=c.beginPath()
    p.moveTo(-3,-6)
    p.lineTo(-9,1)
    p.curveTo(-11,4,-9,7,-6,6)
    p.curveTo(-6,9,-3,10,-2,8)
    p.curveTo(-1,11,1,11,2,8)
    p.curveTo(3,10,6,9,6,6)
    p.curveTo(9,7,11,4,9,1)
    p.lineTo(3,-6)
    p.lineTo(4,-8)
    p.lineTo(-4,-8)
    p.close()
    style(color,INK,.95)
    c.drawPath(p,fill=1,stroke=1)
    for k in [-6,-2,2,6]:
        line(k*.24,-4,k,5 if abs(k)>3 else 7,INK,.67)
    line(-2,-5,2,-5,INK,.75)
    c.restoreState()


def shells():
    box(3,14,294,125,12,SAND)
    for i,(x,col) in enumerate([(44,BLUE),(120,AQUA),(196,BLUE)]):
        box(x-30,30,60,80,14,WHITE,col,1.6)
        polygon([(x-25,109),(x-10,118),(x-19,134),
                 (x,130),(x+19,134),(x+10,118),(x+25,109)],WHITE,col,1.3)
        box(x-13,115,26,4,1.5,GOLD,COCOA,.75)
        line(x-7,117,x-18,112,COCOA,1)
        for dx,dy in [(-13,92),(13,92),(0,71),(-13,49),(13,49)]:
            shell(x+dx,dy,'#FF9A84')
    c.setDash([3,3])
    line(234,26,234,127,TIMBER,.9)
    c.setDash()
    shell(255,93,'#FF9A84')
    shell(274,61,'#FF9A84')
    for x,y in [(255,32),(284,83),(246,58),(270,116),(260,80),(278,36)]:
        disc(x,y,.85,TIMBER)


def face(x,y,index):
    c.saveState()
    c.translate(x,y)
    tone=['#F6B889','#D99867','#AD6640','#FFCE97'][index%4]
    shirt=[GOLD,AQUA,BLUE,CORAL][index%4]
    hair=[COCOA,'#382C28','#482E28','#C96D32'][index%4]
    box(-6,-6,12,7,3,shirt,INK,.75)
    disc(0,2.5,5.7,tone,INK,.65)
    p=c.beginPath()
    p.moveTo(-5.4,3)
    p.curveTo(-7,10,5.5,11.4,5.6,3.4)
    p.curveTo(3,4,1.2,4.5,.3,6.3)
    p.curveTo(-.4,4.8,-3.5,4,-5.4,3)
    p.close()
    style(hair)
    c.drawPath(p,fill=1,stroke=0)
    for x0 in (-2,2): disc(x0,2.5,.52,INK)
    style(INK,None,.55)
    c.bezier(-1.6,.7,-1,-.4,1,-.4,1.6,.7)
    c.restoreState()


def train():
    for row in range(5):
        y=139-30*row
        label(27,y-3,'Trip '+str(row+1),10)
        box(55,y-8,224,20,5,SKY,BLUE,1)
        for j in range(5):
            x=79+j*44
            box(x-15,y-5,30,14,3,WHITE,INK,.85)
            k=5*row+j
            if k < 23:
                face(x,y,k)
            else:
                box(x-6,y-2,12,8,2,FOAM,AQUA,.9)
                line(x-7,y-2,x+7,y-2,AQUA,1.4)
        for x in [74,94,241,261]:
            disc(x,y-10,3.5,INK)
            disc(x,y-10,1.3,WHITE)
        box(53,y-9,228,4,1.5,BLUE,INK,.6)
        line(55,y+12,279,y+12,CORAL,2.4)


def artC():
    global c
    for num,draw in enumerate([muffins,flags,apples,shells,train],11):
        stem=HERE/f'fig{num}'
        c=Canvas(str(stem.with_suffix('.pdf')),pagesize=(300,158),invariant=True)
        c.setLineCap(1)
        c.setLineJoin(1)
        box(0,0,300,158,0,WHITE)
        draw()
        c.showPage()
        c.save()
        with pymupdf.open(stem.with_suffix('.pdf')) as doc:
            pix=doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3),alpha=False)
            pix.save(stem.with_suffix('.png'))


if __name__=='__main__':
    artC()
