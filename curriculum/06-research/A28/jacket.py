"""Three families of fibers through a highlighted array entry."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

def jacket():
    w,h=126*72/25.4,190*72/25.4
    c=Canvas('jacket.pdf',pagesize=(w,h),invariant=True)
    ink='#082942'
    mint='#81DADC'
    white='#FFF6E6'
    gold='#FFAF6B'
    iris='#BCD3FD'
    def label(x,y,s,font,size,color,track=0):
        t=c.beginText(x,y)
        t.setFont(font,size);t.setCharSpace(track)
        c.setFillColor(HexColor(color));t.textOut(s);c.drawText(t)
    def line(x,y,x2,y2,col,lw=.45):
        c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
        c.line(x,y,x2,y2)
    c.setFillColor(HexColor(ink));c.rect(0,0,w,h,fill=1,stroke=0)
    label(25,h-34,'AItoBit    /    MATHEMATICS SERIES','Helvetica-Bold',8.35,mint,.8)
    label(w-54,h-36,'A28','Helvetica-Bold',13,gold)
    line(25,h-50,w-25,h-50,mint)
    label(22,h-126,'Tensor Rank','Times-Roman',58,white,-1.35)
    label(25,h-158,'Decompositions, obstructions and degenerations','Helvetica',12.4,mint)
    c.setLineCap(1)
    def pos(i,j,k):
        return w/2+33*(i-j),201-11*i-9*j+32*k
    for d in range(5):
        for x in range(5):
            for i in range(4):
                for a,b in [((i,d,x),(i+1,d,x)),((d,i,x),(d,i+1,x)),((d,x,i),(d,x,i+1))]:
                    line(*pos(*a),*pos(*b),'#426781' if d in (0,4) or x in (0,4) else '#2E4A62',.59)
    for i in range(5):
        for j in range(5):
            for k in range(5):
                x,y=pos(i,j,k)
                c.setFillColor(HexColor('#ABBFDD' if i==4 or j==4 or k==4 else '#698CA8'))
                c.circle(x,y,1.6,fill=1,stroke=0)
    for color,fn in [(gold,lambda t:(t,2,2)),(mint,lambda t:(2,t,2)),(iris,lambda t:(2,2,t))]:
        line(*pos(*fn(-.55)),*pos(*fn(4.55)),color,1.8)
        for i in range(5):
            c.setFillColor(HexColor(color));c.setStrokeColor(HexColor(ink));c.setLineWidth(.84)
            c.circle(*pos(*fn(i)),4.3,fill=1,stroke=1)
    c.setFillColor(HexColor(white));c.circle(*pos(2,2,2),6.7,fill=1,stroke=1)
    line(25,57,w-25,57,mint)
    label(25,30,'ALGEBRA   /   RESEARCH','Helvetica-Bold',8.4,white,.85)
    label(w-121,30,'WORKING EDITION','Helvetica',8.05,mint,.8)
    c.showPage();c.save()
    with pymupdf.open('jacket.pdf') as d:
        d[0].get_pixmap(matrix=pymupdf.Matrix(4,4)).save('jacket.png')
        d[0].get_pixmap(matrix=pymupdf.Matrix(1.5,1.5)).save('small.png')
if __name__=='__main__':jacket()
