"""Twelve paper lanterns in three rows of four."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sin, cos, pi
import pymupdf

def jacket():
    w,h=126*72/25.4,190*72/25.4
    ink='#112F48'
    cream='#FFF2D7'
    gold='#FFBE43'
    red='#F65D49'
    mint='#6FD7BC'
    c=Canvas('jacket.pdf',pagesize=(w,h),invariant=True)
    def fill(color):
        c.setFillColor(HexColor(color))
    def rect(x,y,a,b,col,r=0):
        fill(col)
        c.roundRect(x,y,a,b,r,stroke=0,fill=1)
    def ellipse(x,y,a,b,col):
        fill(col)
        c.ellipse(x-a,y-b,x+a,y+b,stroke=0,fill=1)
    def label(x,y,txt,size,col=ink,bold=True):
        c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
        fill(col)
        c.drawString(x,y,txt)
    def stroke(path,col,size):
        c.setLineWidth(size)
        c.setStrokeColor(HexColor(col))
        c.drawPath(path)
    rect(0,0,w,h,ink)
    rect(0,328,w,h-328,cream)
    label(24,h-32,'AItoBit   /   MATHEMATICS',10.6)
    rect(w-69,h-44,45,28,ink,14)
    label(w-55,h-35,'S3',14,cream)
    label(19,h-97,'Multiplying',53)
    label(22,h-150,'and',29,'#167666')
    label(91,h-151,'Dividing',53)
    label(25,h-185,'From equal groups to the lantern show',17.1,ink,False)
    for x0,y0 in [(12,263),(101,295),(255,138),(91,118),(341,216),(10,126),(190,224),(270,262),(173,84),(341,75)]:
        for x,y in [(x0,y0),(x0+5,y0-9)]:
            p=c.beginPath()
            for i in range(8):
                r=(3.6 if i%2==0 else 1.1)*(1 if x==x0 else .59)
                (p.moveTo if i==0 else p.lineTo)(x+r*cos(i*pi/4),y+r*sin(i*pi/4))
            p.close()
            fill(gold)
            c.drawPath(p,stroke=0,fill=1)
    for row in range(3):
        y=318-84*row
        path=c.beginPath()
        path.moveTo(-2,y)
        path.curveTo(w/3,y-21,2*w/3,y-21,w+2,y)
        stroke(path,cream,1.2)
        for col in range(4):
            x=w/2+(col-1.5)*81
            yy=y-63*(x/w)*(1-x/w)-29
            body,light,shade=[(red,'#FF9D73','#C7423B'),(gold,'#FFE19B','#EB8824'),(mint,'#BAF6D8','#169787')][(row+col)%3]
            rect(x-1.1,yy+16,2.2,14,cream)
            rect(x-1,yy-33,2,14,gold)
            ellipse(x,yy-32,2.6,2.8,body)
            for t in [-1,0,1]:
                rect(x-1+t*2.8,yy-42,1.8,7,body,0.7)
            ellipse(x,yy,26,22,shade)
            ellipse(x,yy,22,22,body)
            ellipse(x,yy,12,22,light)
            for a in [-.51,.51]:
                q=c.beginPath()
                q.moveTo(x+a*14,yy-20)
                q.curveTo(x+a*33,yy-10,x+a*33,yy+10,x+a*14,yy+20)
                stroke(q,shade,1.25)
            for z in [-22,18]:
                rect(x-12,yy+z,24,4,cream,1)
    rect(23,47,w-46,.7,'#74A5BB')
    label(23,23,'ELEMENTARY',10.5,gold)
    label(w-161,23,'Includes a Lean 4 notebook',10.4,cream,False)
    c.showPage()
    c.save()
    with pymupdf.open('jacket.pdf') as d:
        d[0].get_pixmap(matrix=pymupdf.Matrix(4,4)).save('jacket.png')
        d[0].get_pixmap(matrix=pymupdf.Matrix(1.5,1.5)).save('small.png')

if __name__=='__main__':
    jacket()
