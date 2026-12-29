"""A diamond kite built from four paper panels, with two smaller companions."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sin,cos,pi,atan2,degrees
import pymupdf

def jacket():
    w,h=126*72/25.4,190*72/25.4
    ink='#142B44'
    sky='#143958'
    teal='#087B7E'
    mint='#79E5D1'
    cream='#FFF3DC'
    blue='#2E758F'
    coral='#F26040'
    gold='#FFCE64'
    c=Canvas('jacket.pdf',pagesize=(w,h),invariant=True)
    def fill(col):
        c.setFillColor(HexColor(col))
    def box(x,y,a,b,col,r=0):
        fill(col)
        c.roundRect(x,y,a,b,r,stroke=0,fill=1)
    def poly(pts,col):
        path=c.beginPath()
        path.moveTo(*pts[0])
        for p in pts[1:]:path.lineTo(*p)
        path.close()
        fill(col)
        c.drawPath(path,stroke=0,fill=1)
    def pen(col,sz):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(sz)
        c.setLineCap(1)
    def text(x,y,s,sz,col=ink,font='Helvetica-Bold'):
        c.setFont(font,sz)
        fill(col)
        c.drawString(x,y,s)
    def star(x,y,r):
        poly([(x+cos(i*pi/4)*r*(1 if i%2==0 else .25),
               y+sin(i*pi/4)*r*(1 if i%2==0 else .25)) for i in range(8)],gold)
    def kite(x,y,size,angle,palette):
        c.saveState()
        c.translate(x,y)
        c.rotate(angle)
        c.scale(size,size)
        pts=[(0,76),(73,0),(0,-112),(-73,0)]
        for i,col in enumerate(palette):
            poly([(0,0),pts[i],pts[(i+1)%4]],col)
        pen(ink,1.35)
        for i in [0,1]:c.line(*pts[i],*pts[i+2])
        for i in range(4):c.line(*pts[i],*pts[(i+1)%4])
        fill(ink)
        c.circle(0,0,5,stroke=0,fill=1)
        c.restoreState()
    def bow(x,y,angle,col,r=1):
        c.saveState()
        c.translate(x,y)
        c.rotate(angle)
        c.scale(r,r)
        for dx in [-12,12]:
            poly([(dx,-8),(0,0),(dx,8)],col)
        fill(gold)
        c.circle(0,0,3,stroke=0,fill=1)
        c.restoreState()
    box(0,0,w,h,ink)
    box(0,0,w,383,sky)
    text(23,h-33,'AItoBit   /   MATHEMATICS',10.5,cream)
    box(w-65,h-44,43,28,gold,14)
    text(w-52,h-35,'S5',14,ink)
    text(19,h-103,'Fractions',66,cream)
    text(24,h-134,'A workshop for the kite festival',19,mint,'Helvetica')
    for x,y,r in [(37,300,5),(97,352,4),(168,358,7),(322,355,4),
                  (295,208,8),(216,154,4),(45,161,4),(63,250,6)]:
        star(x,y,r)
    def tail(points,marks,sz):
        pen(cream,1.4)
        c.bezier(*(n for p in points for n in p))
        for u,col in marks:
            v=1-u
            def at(p,q,r,s):
                a=p*v+q*u
                b=q*v+r*u
                d=r*v+s*u
                left=a*v+b*u
                right=b*v+d*u
                return left*v+right*u,right-left
            (x,dx),(y,dy)=[at(*values) for values in zip(*points)]
            bow(x,y,degrees(atan2(dy,dx))+90,col,sz)
    tail([(272,162),(302,75),(71,198),(111,75)],
        [(.13,gold),(.32,mint),(.54,coral),(.75,gold),(.91,mint)],.91)
    tail([(79.5,247),(40,201),(197,204),(159,79)],
        [(.14,coral),(.36,mint),(.59,cream)],.57)
    tail([(327,111),(301,71),(349,50),(330,1)],[],.5)
    kite(228,284,1.16,20,[gold,coral,cream,mint])
    kite(92,297,.46,-14,[mint,teal,coral,gold])
    kite(315,152,.38,16,[cream,blue,gold,coral])
    for x,y,r in [(11,41,69),(84,33,52),(158,27,46),(234,51,57),(324,30,76)]:
        fill(blue)
        c.circle(x,y,r,stroke=0,fill=1)
    for x,y,r in [(4,36,66),(76,36,42),(140,33,40),(208,28,57),(290,25,53),(354,46,50)]:
        fill(mint)
        c.circle(x,y,r,stroke=0,fill=1)
    box(0,0,w,55,cream)
    text(23,23,'ELEMENTARY',10,teal)
    text(w-159,23,'Includes a Lean 4 notebook',10.4,ink,'Helvetica')
    c.showPage()
    c.save()
    with pymupdf.open('jacket.pdf') as d:
        d[0].get_pixmap(matrix=pymupdf.Matrix(4,4)).save('jacket.png')
        d[0].get_pixmap(matrix=pymupdf.Matrix(1.5,1.5)).save('small.png')

if __name__=='__main__':
    jacket()
