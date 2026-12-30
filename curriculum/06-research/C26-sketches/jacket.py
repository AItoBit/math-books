"""A signed sketch of the columns of a Sylvester matrix."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf
from random import Random

def jacket():
    w,h=126*72/25.4,190*72/25.4
    c=Canvas('jacket.pdf',pagesize=(w,h),invariant=True)
    ink='#111532'
    mist='#EFEFF9'
    sun='#FFBB53'
    blue='#889AFF'
    pale='#CCDAFF'
    def label(x,y,s,font,size,color,track=0):
        t=c.beginText(x,y)
        t.setFont(font,size)
        t.setCharSpace(track)
        c.setFillColor(HexColor(color))
        t.textOut(s)
        c.drawText(t)
    def line(x,y,x2,y2,col,lw=.45):
        c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
        c.line(x,y,x2,y2)
    c.setFillColor(HexColor(ink)); c.rect(0,0,w,h,fill=1,stroke=0)
    label(26,h-34,'AItoBit    /    MATHEMATICS SERIES','Helvetica-Bold',8.5,pale,.92)
    label(w-53,h-35,'C26','Helvetica-Bold',13,sun)
    line(26,h-50,w-26,h-50,blue)
    for i,s in enumerate(('Randomized','Numerical','Linear Algebra')):
        label(24,h-98-i*45,s,'Times-Roman',47,mist,-1.15)
    label(27,h-217,'Sketches, solvers and spectral estimates','Helvetica',12.8,sun)
    g=Random(26)
    rows=[g.randrange(6) for i in range(16)]
    signs=[g.choice([-1,1]) for _ in range(16)]
    mat=[[(-1)**((i&j).bit_count()) for j in range(16)] for i in range(16)]
    # One nonzero per column in the sketch. Radius encodes magnitude.
    reduced=[[sum(signs[i]*mat[i][j] for i in range(16) if rows[i]==k)
              for j in range(16)] for k in range(6)]
    def draw(x,y,dx,dy,M,rad):
        for i,r in enumerate(M):
            for j,v in enumerate(r):
                c.setFillColor(HexColor(blue if v>0 else sun if v<0 else '#3F4779'))
                c.circle(x+j*dx,y-i*dy,rad*(abs(v)**.5 if v else .3),fill=1,stroke=0)
    for i,k in enumerate(rows):
        path=c.beginPath();x=164;y=268-9*i;z=241-16*k
        path.moveTo(x,y);path.curveTo(188,y,192,z,220,z)
        c.setStrokeColor(HexColor('#8797EF' if signs[i]>0 else '#F6B661'))
        c.setLineWidth(.72);c.drawPath(path)
    draw(29,268,8.6,9,mat,2.72)
    draw(225,241,6.9,16,reduced,1.64)
    label(27,98,'16  ROWS','Helvetica-Bold',7.9,pale,.85)
    label(225,98,'6  BUCKETS','Helvetica-Bold',7.9,pale,.85)
    line(26,62,w-26,62,blue)
    label(26,34,'RESEARCH   /   COMPUTATION','Helvetica-Bold',8.1,mist,.9)
    label(w-124,34,'WORKING EDITION','Helvetica',8.2,pale,.8)
    c.showPage();c.save()
    with pymupdf.open('jacket.pdf') as d:
        d[0].get_pixmap(matrix=pymupdf.Matrix(4,4)).save('jacket.png')
        d[0].get_pixmap(matrix=pymupdf.Matrix(1.5,1.5)).save('small.png')
if __name__=='__main__':jacket()
