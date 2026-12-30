"""From cupfuls of bows to cutting the tails."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

def artD():
    navy='#19324C'
    teal='#087F79'
    blue='#296AA6'
    orange='#DF6248'
    rust='#A03420'
    gold='#FFC852'
    cream='#FFF5DE'
    white='#FFFFFF'
    def fill(col):
        cv.setFillColor(HexColor(col))
    def box(x,y,w,h,col,r=3):
        fill(col)
        cv.roundRect(x,y,w,h,r,stroke=0,fill=1)
    def dot(x,y,r,col):
        fill(col)
        cv.circle(x,y,r,stroke=0,fill=1)
    def line(x,y,a,b,col=navy,w=1):
        cv.setStrokeColor(HexColor(col))
        cv.setLineWidth(w)
        cv.line(x,y,a,b)
    def word(x,y,s,sz=10,col=navy,font='Helvetica-Bold'):
        cv.setFont(font,sz)
        fill(col)
        cv.drawCentredString(x,y,str(s))
    def poly(ps,col):
        p=cv.beginPath()
        p.moveTo(*ps[0])
        for pt in ps[1:]:
            p.lineTo(*pt)
        p.close()
        fill(col)
        cv.drawPath(p,stroke=0,fill=1)
    for k in range(16,21):
        name='fig'+str(k)
        cv=Canvas(name+'.pdf',pagesize=(300,158),invariant=True)
        box(0,0,300,158,'#EFF5F8',7)
        if k==16:
            word(150,139,'Five equal cupfuls',12)
            for i in range(5):
                x=38+56*i
                tint=teal if i<3 else blue
                poly([(x-24,75),(x+24,75),(x+17,44),(x-17,44)],tint)
                box(x-25,73,50,5,navy,2)
                word(x,55,'4',13,white)
                for dx in [-11,11]:
                    for dy in [92,114]:
                        a=x+dx
                        poly([(a-9,dy-7),(a,dy),(a-9,dy+7)],tint)
                        poly([(a+9,dy-7),(a,dy),(a+9,dy+7)],tint)
                        dot(a,dy,3,gold)
            for x,a,t,col in [(15,173,'3 cups for Asha',teal),(183,285,'2 left',blue)]:
                line(x,35,a,35,col,1.5)
                line(x,35,x,39,col,1.5)
                line(a,35,a,39,col,1.5)
                word((a+x)/2,15,t,11,col)
        if k==17:
            for i in range(5):
                for j in range(4):
                    x,y=14+33*i,107-27*j
                    box(x,y,30,25,blue if i<3 else white,1.5)
                    if j<2:
                        for off in [-18,-8,2,12,22]:
                            line(x+max(0,off),y+max(0,-off),x+min(30,off+25),y+min(25,30-off),gold if i<3 else orange,2.2)
            word(94,141,'5 columns',10)
            line(186,26,186,132,navy,1)
            for y in [26,52,79,106,132]:dot(186,y,2,navy)
            word(241,113,'4 rows',11)
            word(241,87,'12 blue',11,blue)
            word(241,64,'10 striped',11,rust)
            box(200,14,82,33,navy,5)
            word(241,27,'6 with both',11,gold)
            word(94,9,'One whole sheet',10)
        if k==18:
            word(150,137,'One yard in eighths',12)
            for i in range(8):
                x=15+34*i
                box(x,87,31,33,teal if i<3 else (gold if i<5 else white),2)
                word(x+15.5,99,str(i+1),11,white if i<3 else navy)
            for i in range(2):
                x=15+102*i
                line(x,77,x+99,77,navy,1.3)
                line(x,77,x,82,navy,1.3)
                line(x+99,77,x+99,82,navy,1.3)
                word(x+49.5,60,['One full loop','Next loop'][i],10)
            box(15,14,269,32,cream,4)
            word(149,27,'2 eighths of a yard = 2 thirds of a loop',11,navy)
        if k==19:
            word(150,138,'Three fifths shared by four tables',12)
            for i in range(5):
                for j in range(4):
                    x=15+i*35
                    y=102-j*26
                    box(x,y,32,23,([teal,blue,rust,navy][j] if i<3 else white),2)
                    if i<3:word(x+16,y+8,'ABCD'[j],10,white)
            for j in range(4):
                y=113-j*26
                line(194,y,211,y,navy,1)
                poly([(211,y-3),(211,y+3),(218,y)],navy)
                word(253,y-4,'Table '+'ABCD'[j],10,[teal,blue,rust,navy][j])
            word(102,10,'5 columns of 4 pieces',10)
        if k==20:
            word(150,138,'A quarter yard in every box',12)
            for i in range(24):
                x,y=15+(i%8)*34,98-(i//8)*29
                for j in range(3):
                    box(x+j*10,y,9,21,teal if j<2 else (gold if i<8 else '#D9E3EA'),1)
                    if j==2 and i<8:word(x+24.5,y+7,'+',8,navy)
            box(16,15,11,11,teal,1)
            word(66,16,'48 to start',10)
            box(117,15,11,11,gold,1)
            word(158,16,'8 extra',10)
            box(199,15,11,11,'#D9E3EA',1)
            word(243,16,'unused slot',10)
        cv.showPage()
        cv.save()
        with pymupdf.open(name+'.pdf') as doc:
            doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3)).save(name+'.png')

if __name__=='__main__':
    artD()
