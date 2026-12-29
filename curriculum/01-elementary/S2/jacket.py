"""A tree frog follows an arc over a counting path."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf
from math import sin,cos,pi
def jacket():
    w,h=126*72/25.4,190*72/25.4
    c=Canvas('jacket.pdf',pagesize=(w,h),invariant=True)
    ink='#12334B'
    paper='#FFF5DF'
    sun='#FFBF45'
    coral='#D74A42'
    green='#168476'
    mint='#74D2AC'
    def fill(col):c.setFillColor(HexColor(col))
    def label(x,y,s,size,col=ink,b=True):
        fill(col);c.setFont('Helvetica-Bold' if b else 'Helvetica',size);c.drawString(x,y,s)
    def dot(x,y,r,col=ink):
        fill(col);c.circle(x,y,r,fill=1,stroke=0)
    def oval(x,y,a,b,col):
        fill(col);c.ellipse(x-a,y-b,x+a,y+b,fill=1,stroke=0)
    def path(p,col,sw):
        c.setLineCap(1);c.setStrokeColor(HexColor(col));c.setLineWidth(sw);c.drawPath(p)
    fill(paper);c.rect(0,0,w,h,fill=1,stroke=0)
    label(23,h-34,'AItoBit   /   MATHEMATICS',10.5)
    fill(ink);c.roundRect(w-68,h-46,44,30,15,fill=1,stroke=0);label(w-54,h-36,'S2',14,paper)
    label(21,h-103,'Adding',56)
    label(221,h-101,'and',30,green)
    label(20,h-157,'Subtracting',53)
    label(24,h-185,'Number stories to 100',20,green,False)
    fill(ink); c.rect(0,0,w,63,fill=1,stroke=0)
    label(23,25,'ELEMENTARY',10.5,sun)
    label(w-161,25,'Includes a Lean 4 notebook',10.4,paper,False)
    c.setDash([1.8,6.5])
    p=c.beginPath();p.moveTo(45,120);p.curveTo(90,288,217,320,307,121);path(p,green,2.3)
    c.setDash()
    for x,y,r in [(49,246,5),(85,293,7),(269,310,6),(314,224,4),(230,167,5),(143,151,3)]:
        dot(x,y,r,coral if y>240 else sun)
    c.saveState();c.translate(180,245); c.rotate(-12)
    for s in [-1,1]:
        p=c.beginPath();p.moveTo(28*s,-16);p.lineTo(61*s,0);p.lineTo(67*s,-32);p.lineTo(85*s,-34);path(p,green,11)
        for t in [-1,0,1]:
            p=c.beginPath();p.moveTo(84*s,-34);p.lineTo((95-abs(t)*4)*s,-34+t*8);path(p,green,3.2)
            dot((95-abs(t)*4)*s,-34+t*8,3,green)
    oval(0,-5,47,44,green);oval(0,-18,34,29,mint)
    oval(0,20,64,36,mint)
    for s in [-1,1]:
        dot(35*s,43,23,mint);dot(35*s,43,16,paper);dot(35*s+4,43,10,ink);dot(35*s+7,47,3,paper)
        oval(45*s,15,7.5,4.5,coral)
        p=c.beginPath();p.moveTo(27*s,-10);p.lineTo(22*s,-41);p.lineTo(32*s,-47);path(p,mint,8)
        for t in [0,1,2]:dot((27+6*t)*s,-48+t,3.4,mint)
    p=c.beginPath();p.moveTo(-24,16);p.curveTo(-16,1,16,1,24,16);path(p,ink,2.6)
    c.restoreState()
    for i,x in enumerate([45,134,223,312]):
        oval(x,105,33,14,green if i in [0,3] else mint)
        label(x-6,99,str(6+i),19,paper if i in [0,3] else ink)
    c.showPage();c.save()
    with pymupdf.open('jacket.pdf') as d:
        d[0].get_pixmap(matrix=pymupdf.Matrix(4,4)).save('jacket.png')
        d[0].get_pixmap(matrix=pymupdf.Matrix(1.5,1.5)).save('small.png')
if __name__=='__main__':jacket()
