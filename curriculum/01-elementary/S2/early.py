"""Original S2 arithmetic figures. All coordinates are in PDF points."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf as fitz

HERE = Path(__file__).resolve().parent
INK = "#12334B"
RED = "#D74A42"
BLUE = "#2177AF"
GREEN = "#168476"
SUN = "#FFBF45"
WHITE = "#FFFFFF"
PAPER = "#F7FBFC"
EDGE = "#91ACBA"
DARK = {RED:"#9E302D",BLUE:"#15537D",GREEN:"#0C625B",SUN:"#C57E1A"}
PALE = {RED:"#F98678",BLUE:"#61B0D9",GREEN:"#52B8AB",SUN:"#FFD77A"}

def fill(col):
    c.setFillColor(HexColor(col))

def pen(col, thick=1):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(thick)

def label(x,y,t,size=13,col=INK):
    fill(col)
    c.setFont("Helvetica-Bold",size)
    c.drawCentredString(x,y,str(t))

def line(x,y,a,b,col=INK,w=1.5):
    pen(col,w)
    c.line(x,y,a,b)

def disc(x,y,r,col,border=None,w=1):
    fill(col)
    if border: pen(border,w)
    c.circle(x,y,r,fill=1,stroke=int(bool(border)))

def box(x,y,w,h,col,r=4,border=None,t=1):
    fill(col)
    if border: pen(border,t)
    c.roundRect(x,y,w,h,r,fill=1,stroke=int(bool(border)))

def poly(pts,col):
    p=c.beginPath()
    p.moveTo(*pts[0])
    for q in pts[1:]:
        p.lineTo(*q)
    p.close()
    fill(col)
    c.drawPath(p,fill=1,stroke=0)

def bracket(a,b,y,col=INK,down=1):
    line(a,y,b,y,col,1.3)
    for x in (a,b):
        line(x,y,x,y-down*5,col,1.3)

def button(x,y,col):
    disc(x,y-2,19,DARK[col])
    disc(x,y,19,col)
    disc(x,y,14,col,PALE[col],1.4)
    for i in (-4,4):
        for j in (-4,4):
            disc(x+i,y+j,2.3,WHITE,DARK[col],.8)

def buttons():
    box(17,52,266,11,"#DBAF77",3)
    box(17,57,266,6,"#F7D5A1",3)
    for i in range(5):
        button(46+52*i,84,RED if i<3 else BLUE)
    bracket(26,170,115,RED)
    bracket(182,274,115,BLUE)
    label(98,124,"3 red",14,DARK[RED])
    label(228,124,"2 blue",14,DARK[BLUE])
    label(150,19,"3 + 2 = 5",19)

def numberline(first,last,start,end):
    step=250/(last-first)
    loc=lambda n:25+step*(n-first)
    line(11,48,289,48,INK,2)
    poly([(294,48),(286,52),(286,44)],INK)
    for i in range(first,last+1):
        x=loc(i)
        line(x,43,x,53)
        col=GREEN if i==start else BLUE if i==end else None
        if col:
            disc(x,48,5,col,WHITE,1)
            disc(x,25,11,col)
        label(x,20,i,13,WHITE if col else INK)
    return loc

def jump(a,b,h,text,col):
    s=1 if b>a else -1
    pen(col,2.5)
    c.bezier(a,57,a+3*s,57+h,b-5*s,57+h,b-1*s,62)
    poly([(b,54),(b-6*s,65),(b+3*s,64)],col)
    label((a+b)/2,66+.75*h,text,13,col)

def frog(x,y):
    for i in (-1,1):
        disc(x+i*11,y-10,6,DARK[GREEN])
    disc(x,y-4,13,GREEN)
    disc(x,y-6,9,"#D4E78F")
    box(x-16,y,32,20,GREEN,10)
    for i in (-1,1):
        disc(x+i*9,y+17,7.3,GREEN)
        disc(x+i*9,y+17,5.4,WHITE)
        disc(x+i*9+1,y+16,2.9,INK)
        disc(x+i*9+2,y+17,1,WHITE)
        disc(x+i*10,y+6,2,"#FDAD91")
    pen(INK,1.4)
    c.bezier(x-5,y+7,x-3,y+3,x+3,y+3,x+5,y+7)

def hops():
    loc=numberline(5,10,6,9)
    for i in range(6,9):
        jump(loc(i),loc(i+1),40,"+1",BLUE)
    frog(71,115)
    label(53,68,"Start",11,GREEN)
    line(65,65,72,55,GREEN,1.6)
    label(168,125,"6 + 3 = 9",18)

def counter(x,y,col):
    disc(x,y-1,13,DARK[col])
    disc(x,y,13,col,DARK[col],.6)
    pen(PALE[col],1.6)
    c.arc(x-10,y-10,x+10,y+10,72,65)

def frame():
    box(14,44,170,68,WHITE,3,INK,1.6)
    for i in range(1,5):line(14+34*i,44,14+34*i,112)
    line(14,78,184,78)
    for i in range(10):
        counter(31+34*(i%5),95-34*(i//5),GREEN if i<8 else SUN)
    for x,y in ((226,95),(264,95),(245,61)):
        counter(x,y,SUN)
    label(99,126,"8 + 2 = 10",15)
    label(245,126,"3 left",14)
    label(150,14,"10 + 3 = 13",17)

def cube(x,y,w,col):
    d=w*.19
    poly([(x,y+w),(x+d,y+w+d),(x+w+d,y+w+d),(x+w,y+w)],PALE[col])
    poly([(x+w,y),(x+w+d,y+d),(x+w+d,y+w+d),(x+w,y+w)],DARK[col])
    box(x,y,w,w,col,1.2)
    line(x+2,y+w-2,x+w-2,y+w-2,PALE[col],.9)

def doubles():
    for i in range(7):
        x=18+38*i
        if i<6:
            cube(x,86,27,RED)
        cube(x,45,27,BLUE)
    bracket(18,240,124)
    label(129,132,"6 pairs",13)
    label(261,103,"1",17,BLUE)
    label(261,88,"extra",12,BLUE)
    label(150,16,"6 + 7 = 13",18)

def duck(x,y,water):
    c.saveState()
    c.translate(x,y)
    if water:
        pen("#65B4D3",1.3)
        c.bezier(-18,-10,-9,-14,9,-14,18,-10)
        c.bezier(-9,-15,-4,-16,4,-16,9,-15)
    else:
        for a in (-6,5):
            box(a-3,-12,10,4,"#DA7724",2)
    p=c.beginPath()
    p.moveTo(-19,5)
    p.curveTo(-10,0,-5,6,8,6)
    p.curveTo(23,7,18,-9,3,-10)
    p.curveTo(-10,-11,-17,-5,-19,5)
    p.close()
    fill("#FFCD45");pen("#B9770A",.9)
    c.drawPath(p,fill=1,stroke=1)
    box(13,5,10,5,"#E37234",2)
    disc(9,9,9,"#FFCD45","#B9770A",.8)
    disc(12,11,1.9,INK)
    disc(12.6,11.7,.6,WHITE)
    box(-11,-5,15,7,"#F4A623",3.5)
    c.restoreState()

def pond():
    box(6,8,288,142,"#DCF0CF",16)
    p=c.beginPath()
    p.moveTo(10,79)
    p.curveTo(10,137,50,150,108,145)
    p.curveTo(183,140,180,103,173,70)
    p.curveTo(164,15,138,10,64,12)
    p.curveTo(18,13,10,35,10,79)
    p.close()
    fill("#C9ECFA");pen("#86C5E1",1.5)
    c.drawPath(p,fill=1,stroke=1)
    for x,y in ((41,97),(90,97),(139,97),(66,52),(116,52)):
        duck(x,y,True)
    for x,y in ((208,94),(257,94),(232,51)):
        duck(x,y,False)
    for x,y in ((193,42),(269,30),(214,19),(265,60),(277,116),(193,116)):
        for i in (-1,0,1):
            poly([(x-1.4,y),(x+1.4,y),(x+5*i,y+9-abs(i)*3)],"#78AC61")
    label(89,125,"5 on the pond",13)
    label(235,125,"3 on grass",13)

def bead(x,y,col):
    disc(x,y-1,13,DARK[col])
    disc(x,y,13,col)
    disc(x-4,y+6,3,PALE[col])
    disc(x,y,4,WHITE,DARK[col],1.2)

def beads():
    box(14,37,107,86,"#FCE9D5",12)
    for x in (48,87):
        for y in (62,98):
            bead(x,y,RED)
    p=c.beginPath()
    p.moveTo(185,122)
    p.lineTo(174,143)
    p.curveTo(188,149,213,144,226,147)
    p.lineTo(248,143)
    p.lineTo(236,122)
    p.curveTo(312,82,286,34,255,30)
    p.curveTo(224,24,171,24,155,37)
    p.curveTo(127,54,142,100,185,122)
    p.close()
    fill("#F7D484");pen("#AF7629",1.4)
    c.drawPath(p,fill=1,stroke=1)
    line(183,122,238,122,"#99602D",4)
    line(207,122,201,112,"#99602D",2)
    line(207,122,218,113,"#99602D",2)
    c.setDash(3,2)
    box(160,38,104,66,WHITE,19,"#AE7332",1.3)
    c.setDash()
    for x,y in ((180,86),(212,86),(244,86),(196,55),(228,55)):
        bead(x,y,BLUE)
    label(67,16,"4 on the table",13)
    label(212,9,"5 in the bag",13)

def roads():
    for i in range(11):
        x=19+24*i
        if i<7:
            cube(x,91,18,SUN)
        cube(x,55,18,GREEN)
    bracket(19,184,120)
    label(101,128,"7 yellow",14)
    bracket(187,281,89,GREEN)
    label(234,97,"4 extra",13,DARK[GREEN])
    bracket(19,281,40,INK,-1)
    label(150,15,"11 green",14)

def backwards():
    loc=numberline(7,15,14,8)
    jump(loc(14),loc(10),76,"Back 4",GREEN)
    jump(loc(10),loc(8),47,"Back 2",BLUE)
    disc(loc(10),48,4,INK)
    label(loc(14)+24,75,"Start",11,GREEN)

def early():
    global c
    for i,draw in enumerate((buttons,hops,frame,doubles,pond,beads,roads,backwards),1):
        path=HERE/f"fig{i}.pdf"
        c=Canvas(str(path),pagesize=(300,158),invariant=True)
        c.setTitle(f"S2 exercise illustration {i}")
        c.setLineCap(1)
        c.setLineJoin(1)
        box(0,0,300,158,PAPER,0)
        draw()
        c.showPage()
        c.save()
        with fitz.open(path) as doc:
            doc[0].get_pixmap(matrix=fitz.Matrix(3,3)).save(str(path.with_suffix(".png")))

if __name__=="__main__":
    early()
