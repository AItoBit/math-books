"""Garden club decimal diagrams. The PDF and PNG share the same drawing."""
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
GREEN = "#3D7C42"
WHITE = "#FFFFFF"
PALE = "#F2F7FA"
MINT = "#D5F2E0"
SKY = "#DCEFFC"
SUN = "#FFF1C6"
SOIL = "#9A5840"
GRAY = "#B4C8D1"


class Plate:
    def __init__(self, path, title):
        self.c = Canvas(str(path), pagesize=(300,158), invariant=True)
        self.c.setTitle(title)
        self.c.setAuthor("S6 Decimals and Percent")
        self.c.setLineCap(1)
        self.c.setLineJoin(1)
        self.box(0,0,300,158,WHITE)

    def box(self,x,y,w,h,color,r=0):
        self.c.setFillColor(HexColor(color))
        self.c.roundRect(x,y,w,h,r,fill=1,stroke=0)

    def dot(self,x,y,r,color):
        self.c.setFillColor(HexColor(color))
        self.c.circle(x,y,r,stroke=0,fill=1)

    def oval(self,x,y,w,h,color):
        self.c.setFillColor(HexColor(color))
        self.c.ellipse(x-w,y-h,x+w,y+h,stroke=0,fill=1)

    def line(self,x,y,X,Y,color=INK,w=1.5):
        self.c.setStrokeColor(HexColor(color))
        self.c.setLineWidth(w)
        self.c.line(x,y,X,Y)

    def poly(self,pts,color):
        self.c.setFillColor(HexColor(color))
        p=self.c.beginPath()
        p.moveTo(*pts[0])
        for pair in pts[1:]:
            p.lineTo(*pair)
        p.close()
        self.c.drawPath(p,stroke=0,fill=1)

    def text(self,x,y,s,size=11,color=INK):
        self.c.setFillColor(HexColor(color))
        self.c.setFont("Helvetica-Bold",size)
        self.c.drawCentredString(x,y-.345*size,str(s))


def jug(p):
    p.box(65,49,61,73,INK,12)
    p.box(67,51,57,69,SKY,10)
    p.box(69,58,47,55,INK,7)
    p.box(70,60,44,51,WHITE,6)
    p.box(16,12,88,132,INK,8)
    p.box(18,14,84,128,WHITE,6)
    p.poly([(6,144),(32,144),(20,123)],INK)
    p.poly([(10,142),(30,142),(21,126)],WHITE)
    p.box(19,15,82,81,BLUE,5)
    p.box(19,87,82,9,BLUE)
    p.box(19,96,82,21.15,TEAL)
    p.line(20,96,100,96,WHITE,1)
    for i in range(1,13):
        y=15+i*9
        p.line(20,y,31 if i%5==0 else 26,y,
               WHITE if y<117 else INK,1.35)
    p.text(62,107,"0.47",14,WHITE)
    p.text(62,56,"1.80",19,WHITE)
    p.text(217,143,"Liters",13)
    for x,c in [(173,PALE),(218,MINT),(263,SKY)]:
        p.box(x-17,14,34,112,c,6)
    for y,digits,color in [(106,"180",BLUE),(72,"047",TEAL),(31,"227",INK)]:
        for x,digit in zip((173,218,263),digits):
            p.text(x,y,digit,24,color)
        p.dot(195,y-6,2.1,INK)
    p.text(139,72,"+",20)
    p.line(136,52,284,52,INK,2)


def jumps(p):
    p.box(4,17,292,130,PALE,10)
    p.line(12,61,288,61,INK,2)
    for i in range(5):
        x=30+i*60
        p.line(x,55,x,67,INK)
        if i%2==0:
            p.text(x,41,("3.98","4.00","4.02")[i//2],14)
            p.dot(x,61,4,ORANGE)
    for x in (30,150):
        p.line(x,68,x,68,TEAL,2.5)
        p.c.bezier(x,69,x+15,145,x+100,147,x+117,76)
        p.poly([(x+111,78),(x+122,81),(x+120,67)],TEAL)
        p.text(x+60,98,"+ 0.02",15)
    p.line(30,26,270,26,BLUE,1.25)
    for x in (30,270):
        p.line(x,22,x,30,BLUE,1.25)
    p.box(116,2,68,24,SUN,7)
    p.text(150,14,"0.04",14)
    x,y=150,128
    p.oval(x-3,y+10,7,10,SKY)
    p.oval(x+6,y+11,6,9,SKY)
    p.oval(x,y,15,9,GOLD)
    for dx in (-6,2):
        p.line(x+dx,y-7,x+dx,y+7,INK,3)
    p.dot(x+12,y+1,7,INK)
    p.dot(x+14,y+3,1.6,WHITE)
    p.line(x+14,y+6,x+18,y+12,INK,1)
    p.dot(x+18,y+12,1.4,INK)


def chart(p):
    p.box(4,5,292,148,PALE,9)
    for x,name in zip((31,80,121,172,221,270),
                      ("Pots","Tens","Ones","Tenths","100ths","1,000ths")):
        p.text(x,141,name,10.5)
    p.line(56,10,56,149,GRAY,1)
    p.line(8,129,292,129,GRAY,1)
    for i, (n, digits) in enumerate([
            ("1"," 0036"),("10"," 036 "),("100"," 36  "),("1,000","36   ")]):
        y=112-30*i
        p.text(31,y,n,12)
        for x,digit in zip((80,121,172,221,270),digits):
            c={"3":MINT,"6":SUN}.get(digit,WHITE)
            p.box(x-17,y-13,34,26,c,4)
            p.text(x,y,digit,18,GREEN if digit=="3" else INK)
        if i<3:
            p.dot(146,y-6,2.1,INK)


def mat(p):
    x,y,step=34,10,13
    p.box(x-1,y-1,132,132,INK)
    for r in range(10):
        for j in range(10):
            a,b=x+step*j,y+step*(9-r)
            filled = r<3 and j<4
            p.box(a+.45,b+.45,12.1,12.1,MINT if filled else WHITE)
            if filled:
                p.dot(a+6.5,b+6.5,4.7,GREEN)
                p.oval(a+5.25,b+5.25,1.6,2.1,MINT)
                p.oval(a+8,b+7.5,1.8,1.3,WHITE)
    p.text(60,150,"0.4 m",11)
    p.text(16,120.5,"0.3 m",10)
    p.line(x,142,x+4*step,142,ORANGE,2)
    p.line(32,140,32,101,ORANGE,2)
    p.box(172,90,121,45,MINT,8)
    p.text(232.5,123,"Tray",11,GREEN)
    p.text(232.5,104,"3 × 4 = 12",15)
    p.box(172,39,121,45,PALE,8)
    p.text(232.5,72,"Whole mat",11)
    p.text(232.5,53,"10 × 10 = 100",14)
    p.text(232.5,21,"0.12 square meter",11)


def scoops(p):
    p.text(150,144,"1.8 liters",14)
    p.line(12,129,288,129,INK,1.3)
    for x in [12,288]:
        p.line(x,125,x,133,INK,1.3)
    for i in range(6):
        x=13+46*i
        p.box(x,82,43,33,INK,5)
        p.box(x+1.5,83.5,40,30,SUN,4)
        for j in range(3):
            a=x+3+12.6*j
            p.box(a,86,11.6,25,SOIL,1.7)
            p.dot(a+4,104,1,WHITE)
            p.dot(a+7,96,1,GOLD)
            p.dot(a+3,90,.9,WHITE)
        p.text(x+21.5,70,"0.3",12)
        p.line(x+21.5,49,x+35,59,GREEN,4.6)
        p.poly([(x+7,54),(x+29,54),(x+25,43),(x+11,43)],TEAL)
        p.oval(x+18,54,10.9,3.8,SOIL)
        p.line(x+7,52,x+29,52,INK,.8)
    p.box(53,5,194,27,MINT,8)
    p.text(150,19,"6 × 0.3 = 1.8",15)


def artB():
    items = [("Two pours in one jug",jug),
             ("Two tiny jumps",jumps),
             ("A place chart for watering day",chart),
             ("A tray on the square mat",mat),
             ("One scoop covers three boxes",scoops)]
    for i,(title,draw) in enumerate(items,6):
        path = HERE / f"fig{i}.pdf"
        p=Plate(path,title)
        draw(p)
        p.c.showPage()
        p.c.save()
        with pymupdf.open(path) as doc:
            assert len(doc)==1 and tuple(doc[0].rect)==(0,0,300,158)
            pix=doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3))
            pix.save(str(path.with_suffix(".png")))


if __name__ == "__main__":
    artB()
