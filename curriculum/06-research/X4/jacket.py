"""The curves on the jacket are the three roots of w^3-3w=z, transported around the two branch values."""
from math import sin,cos,pi
from itertools import permutations
import cmath
import pymupdf
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path

def jacket():
    w,h=126*72/25.4,190*72/25.4
    c=Canvas('jacket.pdf',pagesize=(w,h),invariant=True)
    col=['#57D9CB','#F9DCA9','#FB7754']
    def fill(a):c.setFillColor(HexColor(a))
    def stroke(a,x):c.setStrokeColor(HexColor(a));c.setLineWidth(x)
    def label(x,y,s,font,z,a,track=0):
        t=c.beginText(x,y)
        t.setFont(font,z)
        t.setCharSpace(track)
        fill(a)
        t.textOut(s);c.drawText(t)
    bg='#0B2434'
    paper='#FFF5E0'
    fill(bg);c.rect(0,0,w,h,stroke=0,fill=1)
    label(27,h-37,'AItoBit    /    MATHEMATICS SERIES','Helvetica-Bold',8.4,col[0],1)
    label(w-48,h-38,'X4','Helvetica-Bold',13,paper,.4)
    stroke('#48949A',.45);c.line(27,h-53,w-27,h-53)
    label(24,h-113,'Geometric','Times-Roman',54,paper,-1.15)
    label(24,h-164,'Langlands','Times-Roman',54,paper,-1.15)
    label(27,h-191,'From Hecke modifications to multiplicity one','Helvetica',12.3,col[0])
    def paths(rad):
        prev=None
        for j in range(501):
            t=2*pi*j/500
            z=rad*cmath.exp(1j*t)
            u=((z+cmath.sqrt(z*z-4))/2)**(1/3)
            r=[u*cmath.exp(2j*pi*k/3)+1/(u*cmath.exp(2j*pi*k/3)) for k in range(3)]
            if prev is None: prev=sorted(r,key=lambda a:(round(a.real,4),a.imag))
            else:prev=min(permutations(r),key=lambda p:sum(abs(a-b) for a,b in zip(prev,p)))
            yield [(w/2+66*a.real+12*a.imag,205+65*a.imag-13*a.real) for a in prev]
    c.saveState()
    cut=c.beginPath();cut.rect(0,66,w,258);c.clipPath(cut,stroke=0)
    for i in range(25):
        pts=list(paths(2.006+.022*i+.003*i*i))
        for k in range(3):
            q=c.beginPath();q.moveTo(*pts[0][k])
            for pt in pts[1:]:q.lineTo(*pt[k])
            stroke(col[k],.45 if i%6 else 1.1);c.drawPath(q)
    for v in [-1,1]:
        x,y=w/2+66*v,205-13*v
        fill(paper);c.circle(x,y,2.35,stroke=0,fill=1)
    c.restoreState()
    stroke('#48949A',.5);c.line(27,56,w-27,56)
    label(27,31,'RESEARCH   /   FRONTIERS','Helvetica-Bold',8.2,paper,1.1)
    label(w-123,31,'WORKING EDITION','Helvetica',8.1,col[0],.85)
    c.showPage();c.save()
    d=pymupdf.open('jacket.pdf')
    d[0].get_pixmap(matrix=pymupdf.Matrix(4,4)).save('jacket.png')
    d[0].get_pixmap(matrix=pymupdf.Matrix(1.4,1.4)).save('small.png')

if __name__=='__main__':jacket()
