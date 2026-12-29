"""Garden club illustrations for S6, chapters 11 through 15."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

HOME = Path(__file__).resolve().parent
INK, TEAL, BLUE = '#19324C', '#087F79', '#296AA6'
GOLD, CORAL, GREEN = '#FFC852', '#DF6248', '#277344'
MINT, ICE, CREAM = '#DCF3DE', '#F3F8F1', '#FFF1D2'
WHITE, GREY = '#FFFFFF', '#A4B5AF'


class Plate:
    def __init__(self, path):
        self.c = Canvas(str(path), pagesize=(300,158), invariant=True)
        self.c.setLineCap(1)
        self.c.setLineJoin(1)
        self.path = path
        self.box(0,0,300,158,ICE,9)

    def save(self):
        self.c.showPage()
        self.c.save()
        with pymupdf.open(self.path) as doc:
            pix = doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3),alpha=False)
            pix.save(self.path.with_suffix('.png'))

    def pen(self, color, w):
        self.c.setStrokeColor(HexColor(color))
        self.c.setLineWidth(w)

    def style(self, fill, edge, w):
        self.pen(edge or fill,w)
        self.c.setFillColor(HexColor(fill))

    def box(self,x,y,w,h,fill,r=0,edge=None,lw=1):
        self.style(fill,edge,lw)
        self.c.roundRect(x,y,w,h,r,fill=1,stroke=int(bool(edge)))

    def disc(self,x,y,r,fill,edge=None,w=1):
        self.style(fill,edge,w)
        self.c.circle(x,y,r,fill=1,stroke=int(bool(edge)))

    def text(self,x,y,txt,size=12,color=INK):
        self.c.setFont('Helvetica-Bold',size)
        self.c.setFillColor(HexColor(color))
        self.c.drawCentredString(x,y,str(txt))

    def line(self,x,y,a,b,color=INK,w=1):
        self.pen(color,w)
        self.c.line(x,y,a,b)

    def brace(self,l,r,y,depth,color=INK):
        self.line(l,y,l,y+depth,color,1.3)
        self.line(r,y,r,y+depth,color,1.3)
        self.line(l,y+depth,r,y+depth,color,1.3)
        m=(l+r)/2
        self.line(m,y+depth,m,y+1.6*depth,color,1.3)

    def seedling(self,x,y):
        self.line(x,y-2.8,x,y+1.2,GREEN,1.1)
        self.line(x,y,x-2.2,y+2,GREEN,2.4)
        self.line(x,y+.3,x+2.1,y+2.4,GREEN,2.5)

    def tray(self):
        self.box(10,9,140,140,WHITE,6,INK,1.4)
        for k in range(100):
            x=21.5+13*(k%10)
            y=137.5-13*(k//10)
            if k<37:
                self.disc(x,y,5.5,MINT,GREEN,.65)
                self.seedling(x,y)
            else:
                self.disc(x,y,5.5,WHITE,GREY,.65)
                self.disc(x,y,1.45,GREY)
        for j in range(3):
            y=137.5-13*j
            self.line(145,y,161,y,GREEN,1)
        self.line(161,111.5,161,137.5,GREEN,1)
        self.line(161,124.5,174,124.5,GREEN,1)
        self.text(227,131,'3 full rows',12,GREEN)
        self.text(227,114,'30 sprouts',12,GREEN)
        self.line(104.5,98.5,174,98.5,BLUE,1.1)
        self.disc(104.5,98.5,2,GOLD,BLUE,.8)
        self.text(227,95,'7 more',12,BLUE)
        self.box(167,12,120,67,WHITE,7,GREEN,1)
        self.text(227,57,'30 + 7 = 37',13)
        self.text(227,35,'37%',19,GREEN)
        self.text(227,20,'of 100 seeds',10.8)

    def string(self):
        # Four sections, each with twenty-five equal intervals.
        for j in range(4):
            x=22+64*j
            self.box(x,50,64,15,GREEN if j<3 else WHITE,0,INK,.9)
            if j<3:
                self.text(x+32,53.8,'25',10,WHITE)
        self.line(22,72,278,72,INK,1.5)
        for j in range(101):
            x=22+j*2.56
            h=10 if j%25==0 else 6 if j%5==0 else 3
            self.line(x,74,x,74+h,INK,1 if h>3 else .5)
            if j%25==0:
                self.line(x,49,x,44,INK,1)
                self.text(x,30,j,11.5,BLUE if j==75 else INK)
        self.text(150,11,'Hundredths of the bed',10.5)
        for x,col,label in [(55,TEAL,'3/4'),(150,BLUE,'0.75'),(245,GREEN,'75%')]:
            self.line(x,115,214,89,col,1)
            self.box(x-33,114,66,33,WHITE,6,col,1.25)
            self.text(x,125,label,15,col)
            self.disc(x,114,2.5,col)
        self.box(210,69,8,22,GOLD,2,INK,1)
        self.disc(214,90,6,CORAL,INK,1)
        self.disc(214,90,2,WHITE)

    def bulb(self,x,y,fill,edge):
        p=self.c.beginPath()
        p.moveTo(x,y+6.7)
        p.curveTo(x+2,y+3,x+5,y+2,x+5,y-1.6)
        p.curveTo(x+5,y-7,x-5,y-7,x-5,y-1.6)
        p.curveTo(x-5,y+2,x-2,y+3,x,y+6.7)
        p.close()
        self.style(fill,edge,.75)
        self.c.drawPath(p,fill=1,stroke=1)
        self.line(x-2.6,y-2,x-2.3,y+.1,
                  WHITE if fill==GREEN else edge,.72)

    def bulbs(self):
        for i in range(10):
            x=10+28*i
            self.box(x,66,27,54,WHITE,3,INK,.9)
            for col in range(2):
                k=2*i+col
                face,rim=(GREEN,GREEN) if k<6 else (GOLD,INK) if k==6 else (WHITE,GREY)
                for j in range(3):
                    self.bulb(x+7.25+12.5*col,76+16.5*j,face,rim)
        self.text(150,135,'10 piles of 6 bulbs',13)
        self.brace(10,92,62,-4.5,GREEN)
        self.text(51,39,'18 bulbs',11,GREEN)
        self.line(101.25,62,101.25,52,INK,1)
        self.line(101.25,52,124,52,INK,1)
        self.disc(101.25,62,2,GOLD,INK,.7)
        self.box(124,42,67,20,CREAM,6,INK,.7)
        self.text(157.5,48,'3 bulbs',11)
        self.text(240,48,'21 in all',11,GREEN)
        self.box(37,8,226,23,MINT,6)
        self.text(150,14,'30%   +   5%   =   35%',13,GREEN)

    def pot(self,x,y,color):
        p=self.c.beginPath()
        p.moveTo(x-7,y+3)
        p.lineTo(x-5,y-7)
        p.lineTo(x+5,y-7)
        p.lineTo(x+7,y+3)
        p.close()
        self.style(color,INK,.8)
        self.c.drawPath(p,fill=1,stroke=1)
        self.box(x-8,y+3,16,4,color,1,INK,.8)
        self.line(x-3.5,y,x-2.7,y-4,WHITE,1.2)

    def shelves(self):
        for j in range(3):
            y=131-35*j
            self.box(11,y-11,175,3.8,INK,1.5)
            for i in range(8):
                self.pot(25+21*i,y,GREEN if j<2 else GOLD)
        self.line(190,137,196,137,INK,1.1)
        self.line(196,91,196,137,INK,1.1)
        self.line(190,91,196,91,INK,1.1)
        self.line(196,114,201,114,INK,1.1)
        self.line(190,60,201,60,INK,1.1)
        self.box(201,90,89,48,MINT,5,GREEN,.9)
        self.text(245.5,119,'16 pots',12,GREEN)
        self.text(245.5,100,'100%',15,GREEN)
        self.box(201,40,89,41,CREAM,5,INK,.9)
        self.text(245.5,65,'8 more',11.5)
        self.text(245.5,49,'50%',13)
        self.text(150,14,'24 pots = 150% of the goal',14)

    def sunny(self):
        self.brace(15,177,106,5,GREEN)
        self.text(96,133,'Sunny shelf',11,GREEN)
        self.text(96,119,'18 pots = 60%',12,GREEN)
        for k in range(5):
            x=15+54*k
            self.box(x,50,54,51,MINT if k<3 else WHITE,0,INK,1)
            self.text(x+27,76,6,18,GREEN if k<3 else INK)
            self.text(x+27,58,'20%',11)
        self.brace(15,285,45,-5,BLUE)
        self.text(150,20,'30 pots = 100%',14,BLUE)


def artC():
    for k,fn in enumerate([Plate.tray,Plate.string,Plate.bulbs,
                           Plate.shelves,Plate.sunny],11):
        drawing=Plate(HOME/f'fig{k}.pdf')
        fn(drawing)
        drawing.save()


if __name__ == '__main__':
    artC()
