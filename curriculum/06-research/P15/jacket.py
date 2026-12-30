"""An ordered field of Gaussian scores and a fixed family threshold."""
from random import Random
from math import sqrt,log
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

def jacket():
    w,h=126*72/25.4,190*72/25.4
    c=Canvas('jacket.pdf',pagesize=(w,h),invariant=True)
    ink='#053537'
    mint='#92E3CB'
    white='#FFF9E8'
    gold='#F7CA6A'
    rose='#F78585'
    def label(x,y,s,font,size,color,track=0):
        t=c.beginText(x,y)
        t.setFont(font,size);t.setCharSpace(track)
        c.setFillColor(HexColor(color));t.textOut(s);c.drawText(t)
    def line(x,y,x2,y2,col,lw=.45):
        c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
        c.line(x,y,x2,y2)
    c.setFillColor(HexColor(ink));c.rect(0,0,w,h,fill=1,stroke=0)
    label(25,h-34,'AItoBit    /    MATHEMATICS SERIES','Helvetica-Bold',8.5,mint,.93)
    label(w-57,h-35,'P15','Helvetica-Bold',13,gold)
    line(25,h-50,w-25,h-50,mint)
    label(22,h-109,'High-Dimensional','Times-Roman',40.9,white,-.98)
    label(22,h-160,'Statistics','Times-Roman',53,white,-1.1)
    label(26,h-191,'Estimation, selection and uncertainty','Helvetica',12.3,mint)
    rng=Random(15)
    n=256
    z=[rng.gauss(0,1)+(4.6 if i in (21,35,59,97,130,162,163,199,221) else 0.) for i in range(n)]
    cut=sqrt(2*log(n))
    base=140
    dy=24.5
    c.setLineCap(1)
    for level in (-2,-1,0,1,2):
        y=base+level*dy
        line(25,y,w-25,y,'#75B7A7' if not level else '#275252',.48)
    for i,t in enumerate(z):
        x=26+i*(w-52)/(n-1)
        y=base+t*dy
        col=gold if t>cut else mint if t>=0 else rose
        line(x,base,x,y,col,.53)
        c.setFillColor(HexColor(col));c.circle(x,y,2.45 if t>cut else 1.14,stroke=0,fill=1)
    c.setDash(2,3)
    line(25,base+cut*dy,w-25,base+cut*dy,gold,.78)
    c.setDash()
    line(25,57,w-25,57,mint)
    label(26,31,'RESEARCH   /   STATISTICS','Helvetica-Bold',8.1,white,.86)
    label(w-124,31,'WORKING EDITION','Helvetica',8.2,mint,.8)
    c.showPage();c.save()
    with pymupdf.open('jacket.pdf') as d:
        d[0].get_pixmap(matrix=pymupdf.Matrix(4,4)).save('jacket.png')
        d[0].get_pixmap(matrix=pymupdf.Matrix(1.5,1.5)).save('small.png')
if __name__=='__main__':jacket()
