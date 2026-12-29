"""Museum façade with seven number columns and a gold prize ribbon."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sin,cos,pi
import pymupdf

def jacket():
    w,h=126*72/25.4,190*72/25.4
    ink='#152F4C'
    teal='#0A7979'
    mint='#6DD6C0'
    cream='#FFF2D7'
    blue='#285B86'
    coral='#EE715B'
    gold='#FFC653'
    c=Canvas('jacket.pdf',pagesize=(w,h),invariant=True)
    def rect(x,y,width,height,col,r=0):
        c.setFillColor(HexColor(col))
        c.roundRect(x,y,width,height,r,stroke=0,fill=1)
    def dot(x,y,r,col):
        c.setFillColor(HexColor(col))
        c.circle(x,y,r,stroke=0,fill=1)
    def poly(pts,col):
        path=c.beginPath()
        path.moveTo(*pts[0])
        for p in pts[1:]:
            path.lineTo(*p)
        path.close()
        c.setFillColor(HexColor(col))
        c.drawPath(path,stroke=0,fill=1)
    def line(x,y,x1,y1,col,r):
        c.setStrokeColor(HexColor(col))
        c.setLineCap(1)
        c.setLineWidth(r)
        c.line(x,y,x1,y1)
    def text(x,y,s,size,col=ink,font='Helvetica-Bold'):
        c.setFont(font,size)
        c.setFillColor(HexColor(col))
        c.drawString(x,y,s)
    def star(x,y,r):
        poly([(x+cos(i*pi/4)*r*(1 if i%2==0 else .27),
               y+sin(i*pi/4)*r*(1 if i%2==0 else .27)) for i in range(8)],gold)
    rect(0,0,w,h,ink)
    rect(0,0,w,78,cream)
    text(24,h-34,'AItoBit   /   MATHEMATICS',10.7,cream)
    rect(w-69,h-45,45,28,mint,14)
    text(w-55,h-36,'S4',14)
    text(20,h-110,'Big',76,gold)
    text(19,h-178,'Numbers',70,cream)
    text(24,h-210,'A visit to the number museum',20,mint,'Helvetica')
    # A small gold rosette
    x,y=278,h-90
    for a in [-1,1]:
        poly([(x+2*a,y),(x+17*a,y-5),(x+26*a,y-39),(x+15*a,y-35),(x+8*a,y-43)],coral)
    for i in range(16):
        t=i*pi/8
        dot(x+21*cos(t),y+21*sin(t),5.5,gold)
    dot(x,y,22,gold)
    dot(x,y,18,ink)
    text(x-6,y-7,'1',20,gold)
    for a,b,z in [(54,267,5),(307,290,4),(322,260,8),(206,443,6),(225,466,3),(79,289,4),(23,227,4)]:
        star(a,b,z)
    center=w/2
    # Stone and terracotta layers
    rect(43,83,w-86,127,teal)
    poly([(27,213),(center,297),(w-27,213)],coral)
    poly([(44,216),(center,286),(w-44,216)],cream)
    poly([(69,221),(center,277),(w-69,221)],blue)
    dot(center,247,21,gold)
    dot(center,247,16,cream)
    for i in range(12):
        t=i*pi/6
        dot(center+13*cos(t),247+13*sin(t),.88,ink)
    line(center,247,center+8,252,ink,2)
    line(center,247,center,258,ink,2)
    dot(center,247,2.4,coral)
    rect(22,206,w-44,10,cream)
    rect(29,201,w-58,5,coral)
    for i in range(7):
        x=center+(i-3)*39
        rect(x-13,98,26,98,cream)
        rect(x+6,98,7,98,'#F5DDAE')
        for off in [-7,0,7]:
            rect(x+off-1,105,2,38,'#D4B680',.9)
        rect(x-16,190,32,9,gold,2)
        rect(x-19,195,38,6,cream)
        rect(x-16,92,32,9,gold,2)
        rect(x-18,89,36,6,cream)
        rect(x-16,149,32,33,ink,5)
        c.setFont('Helvetica-Bold',25)
        c.setFillColor(HexColor(gold if i==0 else cream))
        c.drawCentredString(x,157,'1' if i==0 else '0')
        if i in (0,3):
            dot(x+19.5,149,2.6,cream)
            line(x+20,149,x+18,144,cream,1.6)
    rect(28,84,w-56,6,coral)
    rect(19,78,w-38,6,cream)
    rect(12,73,w-24,6,'#E0C398')
    rect(5,67,w-10,6,cream)
    rect(0,62,w,5,'#E0C398')
    text(24,26,'ELEMENTARY',10,teal)
    text(w-160,26,'Includes a Lean 4 notebook',10.4,ink,'Helvetica')
    c.showPage()
    c.save()
    with pymupdf.open('jacket.pdf') as d:
        d[0].get_pixmap(matrix=pymupdf.Matrix(4,4)).save('jacket.png')
        d[0].get_pixmap(matrix=pymupdf.Matrix(1.5,1.5)).save('small.png')

if __name__=='__main__':
    jacket()
