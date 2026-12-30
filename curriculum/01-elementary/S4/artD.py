"""Five exhibits for the number museum."""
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
            word(150,139,'Seconds on the clock',12)
            box(63,85,174,45,navy,6)
            for i,n in enumerate('007325'):
                x=69+27.2*i
                box(x,91,25,33,'#2B4A65',3)
                word(x+12.5,101,n,23,white,'Courier-Bold')
            for i,(num,unit,col) in enumerate([('7,200','2 hours',blue),('120','2 minutes',teal),('5','5 seconds',rust)]):
                x=54+96*i
                box(x-38,12,76,55,white,6)
                word(x,43,num,16,col)
                word(x,23,unit,10)
            for x in [102,198]:
                word(x,36,'+',16)
        if k==17:
            word(150,134,'5 labels',14)
            for i in range(5):
                x=12+56*i
                box(x,65,51,54,navy,5)
                box(x,68,51,52,white,5)
                dot(x+25.5,113,2.4,navy)
                word(x+25.5,81,98+i,22,teal if i<2 else blue,'Courier-Bold')
                for j in range(2+(i>=2)):
                    a=x+25.5+(j-(.5 if i<2 else 1))*13
                    box(a-5,72,10,3,orange,1)
                word(x+25.5,47,2+(i>=2),11)
            for i in range(4):
                word(65.5+56*i,47,'+',11)
            word(150,18,'13 printed digits',13,teal)
        if k==18:
            u=4.5
            def cell(j,i):
                col='#DEEDF5' if i<10 else '#6BCABA'
                if i==9 and j%7 in [1,2,3]:col='#6BCABA'
                if i==4 and 14<=j<=19:col=orange
                if i==5 and 15<=j<=18:col=rust
                if j==17 and i<=3:col=navy
                if i<=3 and 18<=j<=18+i:col=gold
                if ((j-14)/9.3)**2+((i-15)/4.4)**2<=1:col=navy
                if 19<=j<=26 and abs(i-(16-(j-19)*.62))<2:col=navy
                if (i==10 and j in [23,24,27,28]) or (i==11 and 24<=j<=27):col=navy
                if i==14 and j==9:col=white
                if 17<=i<=18 and 8<=j<=15:col='#B6E8E1'
                if (i,j) in [(22,10),(23,11),(21,12),(21,24),(16,31),(14,30)]:col=white
                return col
            for i in range(26):
                for j in range(34):
                    box(44+j*u,133-(i+1)*u,u-.16,u-.16,cell(j,i),0)
            for x in [43,179,197]:
                line(x,15,x,134,rust,1.25)
            for y in [15,43,134]:
                line(43,y,197,y,rust,1.25)
            word(111,140,'30',10)
            word(188,140,'4',10)
            word(27,86,'20')
            word(27,25,'6')
            word(248,131,'Tile counts',10)
            for i,vals in enumerate([['600','80'],['180','24']]):
                for j,v in enumerate(vals):
                    x,y=230+36*j,94-34*i
                    box(x-16,y-15,32,30,teal if j==0 else navy)
                    word(x,y-4,v,11,white)
            word(247,22,'884 in all',11)
        if k==19:
            origin=(84,5)
            def xy(x,y,z):
                return origin[0]+(x-y)*6.8,origin[1]+(x+y)*3.1+z*8
            for i in range(10):
                for j in range(10):
                    poly([xy(i,j,10),xy(i+1,j,10),xy(i+1,j+1,10),xy(i,j+1,10)],'#FDD784')
                    poly([xy(i,0,j),xy(i+1,0,j),xy(i+1,0,j+1),xy(i,0,j+1)],orange if j==9 else teal)
                    poly([xy(0,i,j),xy(0,i+1,j),xy(0,i+1,j+1),xy(0,i,j+1)],rust if j==9 else blue)
            for i in range(11):
                for a,b in [((i,0,10),(i,10,10)),((0,i,10),(10,i,10)),
                            ((0,i,0),(0,i,10)),((i,0,0),(i,0,10)),
                            ((0,0,i),(10,0,i)),((0,0,i),(0,10,i))]:
                    line(*xy(*a),*xy(*b),navy if a[2]==b[2]==10 else white,.37)
            for i,(unit,n,col) in enumerate([('One edge','10',blue),('One layer','100',teal),('Whole box','1,000',rust)]):
                y=113-47*i
                word(224,y+12,unit,10)
                word(224,y-6,n+' cubes',14,col)
        if k==20:
            word(150,139,'After 11 buses     999,982 visitors',11)
            for i in range(32):
                x=38+i%8*32
                y=119-i//8*26
                if i==17:
                    poly([(x-6,y-4),(x-8,y-16),(x,y-12),(x+8,y-16),(x+6,y-4)],rust)
                    dot(x,y,12,gold)
                    word(x,y-3.5,18,11,navy)
                else:
                    dot(x,y,10.5,teal if i<17 else white)
                    word(x,y-3.4,i+1,10,white if i<17 else navy)
            word(74,12,'17 before',10,teal)
            word(150,12,'1 winner',10,rust)
            word(227,12,'14 after',10,navy)
        cv.showPage()
        cv.save()
        with pymupdf.open(name+'.pdf') as doc:
            doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3)).save(name+'.png')

if __name__=='__main__':
    artD()
