"""Decision paths through a binary tree, with a highlighted prefix."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

def jacket():
    w,h=126*72/25.4,190*72/25.4
    c=Canvas('jacket.pdf',pagesize=(w,h),invariant=True)
    ink='#251940'
    mint='#9AEED0'
    white='#FFFAEB'
    gold='#FFD36A'
    iris='#BDABFF'
    def label(x,y,s,font,size,color,track=0):
        t=c.beginText(x,y)
        t.setFont(font,size);t.setCharSpace(track)
        c.setFillColor(HexColor(color));t.textOut(s);c.drawText(t)
    def line(x,y,x2,y2,col,lw=.45):
        c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
        c.line(x,y,x2,y2)
    c.setFillColor(HexColor(ink));c.rect(0,0,w,h,fill=1,stroke=0)
    label(25,h-34,'AItoBit    /    MATHEMATICS SERIES','Helvetica-Bold',8.35,mint,.8)
    label(w-54,h-36,'X13','Helvetica-Bold',13,gold)
    line(25,h-50,w-25,h-50,mint)
    label(22,h-107,'Mathematics','Times-Roman',50,white,-1.14)
    label(22,h-153,'and Machine','Times-Roman',50,white,-1.14)
    label(22,h-199,'Learning','Times-Roman',50,white,-1.14)
    label(25,h-232,'What can a learning rule guarantee?','Helvetica',12.8,mint)
    c.setLineCap(1)
    def pos(n,i):
        x=w/2+(w-40)*((i+.5)/2**n-.5)
        return x,266-n*37
    for n in range(5):
        for j in range(2**(n+1)):
            x,y=pos(n,j//2);u,v=pos(n+1,j)
            hot=j==21//2**(4-n)
            c.setLineWidth(2.25 if hot else .98)
            c.setStrokeColor(HexColor(gold if hot else '#7F69B0' if j%2 else '#54AFAC'))
            c.bezier(x,y,x,y-17,u,v+19,u,v)
    for n in range(6):
        for i in range(2**n):
            x,y=pos(n,i)
            hot=i==21//2**(5-n)
            c.setFillColor(HexColor(gold if hot else iris if i%2 else mint))
            c.setStrokeColor(HexColor(ink));c.setLineWidth(1)
            c.circle(x,y,(6 if hot else 5)-.4*n,fill=1,stroke=1)
    line(25,57,w-25,57,mint)
    label(25,30,'RESEARCH   /   LEAN 4','Helvetica-Bold',8.4,white,.85)
    label(w-121,30,'WORKING EDITION','Helvetica',8.05,mint,.8)
    c.showPage();c.save()
    with pymupdf.open('jacket.pdf') as d:
        d[0].get_pixmap(matrix=pymupdf.Matrix(4,4)).save('jacket.png')
        d[0].get_pixmap(matrix=pymupdf.Matrix(1.5,1.5)).save('small.png')
if __name__=='__main__':jacket()
