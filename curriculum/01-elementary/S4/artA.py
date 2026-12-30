"""Five original place-value plates for S4."""
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
import pymupdf

HERE = Path(__file__).resolve().parent
INK = "#19324C"
TEAL = "#087F79"
ORANGE = "#DF6248"
GOLD = "#FFC852"
BLUE = "#296AA6"
PAPER = "#F8FBFC"
WHITE = "#FFFFFF"
GRAY = "#C7D8E0"
RUST = "#AF4836"
OCHRE = "#AF7619"

def fill(s):
    c.setFillColor(HexColor(s))

def pen(s,w=1):
    c.setStrokeColor(HexColor(s))
    c.setLineWidth(w)

def line(x,y,a,b,col=INK,w=1):
    pen(col,w)
    c.line(x,y,a,b)

def label(x,y,t,size=13,col=INK):
    c.setFont("Helvetica-Bold",size)
    fill(col)
    c.drawCentredString(x,y,str(t))

def box(x,y,w,h,color,r=0,edge=None,t=1):
    fill(color)
    if edge: pen(edge,t)
    c.roundRect(x,y,w,h,r,fill=1,stroke=int(edge is not None))

def disc(x,y,r,col):
    fill(col)
    c.circle(x,y,r,fill=1,stroke=0)

def path(vertices,col):
    shape=c.beginPath()
    shape.moveTo(*vertices[0])
    for pt in vertices[1:]:
        shape.lineTo(*pt)
    shape.close()
    fill(col)
    c.drawPath(shape,fill=1,stroke=0)

def strip(x,y,w,col=ORANGE):
    block=w/10
    for i in range(10):
        box(x+block*i,y,block,block,col,0,WHITE,max(.25,block*.065))

def mat(x,y,w,col=TEAL):
    for i in range(10):
        strip(x,y+i*w/10,w,col)

def loose(x,y,size=11):
    box(x,y,size,size,GOLD,1,OCHRE,.8)

def hundred():
    for i in range(10):
        strip(16,36+i*11.5,98)
    mat(176,37,108)
    label(144,82,"=",21,INK)
    label(65,13,"10 strips",14,RUST)
    label(230,13,"1 hundred mat",14,TEAL)

def places():
    for i,(title,col,score) in enumerate((
        ("Hundreds",TEAL,4),("Tens",RUST,0),("Ones",BLUE,6)
    )):
        x=9+i*95
        box(x,7,91,144,WHITE,7,GRAY)
        box(x,125,91,26,col,5)
        label(x+45.5,133,title,12,WHITE)
        label(x+45.5,17,score,23,col)
        line(x+8,47,x+83,47,GRAY)
    for x in (20,56):
        for y in (52,88):
            mat(x,y,32)
    for x in (218,251):
        for y in (56,80,104):
            loose(x,y,14)

def packet(x,y):
    box(x-16,y-10,32,20,"#CDE5F8",2,BLUE,1.2)
    path([(x-15,y+9),(x+15,y+9),(x,y-2)],"#89BCE0")
    line(x-15,y+9,x,y-2,BLUE)
    line(x+15,y+9,x,y-2,BLUE)
    disc(x,y-2,2.2,GOLD)

def next_picture():
    label(149,128,"999  +  1  =  1,000",22)
    for y in (116,79,42):
        line(10,y,290,y,GRAY,.8)
    for y,left,right in ((98,"10 ones","1 ten"),
                         (61,"10 tens","1 hundred"),
                         (24,"10 hundreds","1 thousand")):
        label(91,y-4,left,13)
        label(214,y-4,right,13)
        line(139,y,159,y,TEAL,2.2)
        path([(166,y),(157,y+5),(157,y-5)],TEAL)
    for i in range(10):
        loose(6+8*(i%5),90+9*(i//5),6)
        strip(13,45+i*3.2,26)
        mat(4+9*(i%5),15+10*(i//5),7.8)
    strip(252,96,40)
    mat(258,47,28)
    packet(272,24)

def card(x,y,digit,col,w,h,size):
    box(x-w/2,y-2,w,h,"#CEDFE5",4)
    box(x-w/2,y,w,h,col,4)
    label(x,y+(h-size*.71)/2,digit,size,WHITE)

def scoreboard():
    for x,col,t in ((76,TEAL,"Thousands"),(223,BLUE,"Last group")):
        label(x,129,t,14,col)
        line(x-57,119,x+57,119,col,1.4)
        for i in (-1,1):
            line(x+i*57,119,x+i*57,115,col,1.4)
    for x,d in zip((35,76,117),"302"):
        card(x,63,d,TEAL,36,46,29)
    for x,d in zip((182,223,264),"045"):
        card(x,63,d,BLUE,36,46,29)
    label(149,64,",",32,INK)
    label(99,20,"302,000",21,TEAL)
    label(170,20,"+",21,INK)
    label(212,20,"45",21,BLUE)

def truck(x,y,col):
    box(x,y+4,15,10,col,1.4)
    path([(x+16,y+4),(x+16,y+12),(x+21,y+12),
          (x+24,y+8),(x+24,y+4)],INK)
    path([(x+18,y+8),(x+18,y+11),
          (x+20,y+11),(x+22,y+8)],WHITE)
    box(x,y+2,24,2,INK,.5)
    for k in (5,19):
        disc(x+k,y+2.7,2.7,INK)
        disc(x+k,y+2.7,1.05,WHITE)

def million():
    for x,name,col in ((36,"Millions",RUST),(133,"Thousands",TEAL),(247,"Ones",BLUE)):
        label(x,133,name,12,col)
    card(36,83,1,RUST,28,39,23)
    for x in (100,133,166):
        card(x,83,0,TEAL,28,39,23)
    for x in (214,247,280):
        card(x,83,0,BLUE,28,39,23)
    for x in (68,190):
        label(x,84,",",27)
    for i in range(10):
        truck(9+i*28.7,45,TEAL if i<5 else BLUE)
    label(150,13,"10 × 100,000 = 1,000,000",15)

def artA():
    global c
    for n,paint in enumerate([hundred,places,next_picture,scoreboard,million],1):
        name=HERE/f"fig{n}.pdf"
        c=Canvas(str(name),pagesize=(300,158),invariant=True)
        c.setTitle(f"S4 Place value {n}")
        c.setLineJoin(1)
        c.setLineCap(1)
        box(0,0,300,158,PAPER)
        paint()
        c.showPage()
        c.save()
        with pymupdf.open(name) as pdf:
            page=pdf[0]
            image=page.get_pixmap(matrix=pymupdf.Matrix(3,3))
            image.save(str(name.with_suffix(".png")))

if __name__=="__main__":
    artA()
