"""Vector cover for the garden club volume."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import cos,sin,pi
import pymupdf

def jacket():
    w,h=126*72/25.4,190*72/25.4
    ink='#103B38'
    green='#128468'
    dark='#115A46'
    sky='#B1E3D0'
    lime='#B9DD73'
    gold='#FFCB53'
    clay='#E76944'
    rust='#A33F2E'
    paper='#FFF4D9'
    c=Canvas('jacket.pdf',pagesize=(w,h),invariant=True)
    def fill(a):c.setFillColor(HexColor(a))
    def box(x,y,a,b,col,r=0):
        fill(col)
        c.roundRect(x,y,a,b,r,stroke=0,fill=1)
    def dot(x,y,r,col):
        fill(col)
        c.circle(x,y,r,stroke=0,fill=1)
    def text(x,y,s,sz,col,font='Helvetica-Bold'):
        fill(col)
        c.setFont(font,sz)
        c.drawString(x,y,s)
    def pen(col,width):
        c.setLineCap(1)
        c.setLineWidth(width)
        c.setStrokeColor(HexColor(col))
    def poly(pts,col):
        p=c.beginPath()
        p.moveTo(*pts[0])
        for z in pts[1:]:p.lineTo(*z)
        p.close()
        fill(col)
        c.drawPath(p,stroke=0,fill=1)
    def leaf(x,y,angle,n,col):
        c.saveState()
        c.translate(x,y)
        c.rotate(angle)
        p=c.beginPath()
        p.moveTo(0,0)
        p.curveTo(n*.34,n*.45,n*.82,n*.24,n,0)
        p.curveTo(.8*n,-.23*n,.3*n,-.45*n,0,0)
        fill(col)
        c.drawPath(p,stroke=0,fill=1)
        pen(ink,1)
        c.line(0,0,n*.68,0)
        c.restoreState()
    def bloom(x,y,r,col,heart,n):
        c.saveState()
        c.translate(x,y)
        for k in range(n):
            fill(col)
            c.ellipse(-r*.21,r*.17,r*.21,r,stroke=0,fill=1)
            c.rotate(360/n)
        dot(0,0,r*.44,heart)
        for k in range(8):
            dot(r*.29*cos(k*pi/4),r*.29*sin(k*pi/4),r*.055,paper)
        dot(0,0,r*.07,paper)
        c.restoreState()
    def sprig(x,y,u,r,col,heart):
        pen(dark,4.1)
        c.line(x,y,x,u)
        leaf(x,y+6,150,44,dark)
        leaf(x,y+18,33,40,green)
        leaf(x,y+36,135,32,green)
        bloom(x,u,r,col,heart,13)
    def pot(x,y,sz,label):
        c.saveState()
        c.translate(x,y)
        c.scale(sz,sz)
        poly([(-41,64),(41,64),(32,0),(-32,0)],clay)
        poly([(-41,64),(41,64),(40,53),(-40,53)],rust)
        box(-46,59,92,12,rust,2)
        box(-46,63,92,10,clay,2)
        box(-27,16,54,26,paper,4)
        c.setFont('Helvetica-Bold',17)
        fill(ink)
        c.drawCentredString(0,23,label)
        c.restoreState()
    box(0,0,w,h,ink)
    text(22,h-35,'AItoBit   /   MATHEMATICS',10.7,paper)
    box(w-66,h-45,44,28,lime,14)
    text(w-53,h-36,'S6',14,ink)
    text(19,h-103,'Decimals',60,paper)
    text(21,h-157,'and Percent',49.2,gold)
    text(24,h-190,'A season at the garden club',19,sky,'Helvetica')
    box(0,0,w,325,sky)
    dot(279,266,37,gold)
    for x,y,r in [(8,220,74),(319,158,104),(125,148,72)]:
        dot(x,y,r,'#86CAAA')
    pen(paper,3)
    for x in [32,172,314]:
        c.line(x,108,x,255)
        c.line(x,255,x+101,325)
    c.line(0,255,w,255)
    c.line(0,208,w,208)
    c.line(243,208,243,302)
    for x,y in [(31,306),(45,312),(304,224),(133,282)]:
        dot(x,y,2.4,paper)
    box(0,53,w,35,dark)
    box(0,79,w,12,ink)
    box(0,84,w,10,paper)
    sprig(66,153,227,35,paper,rust)
    sprig(178,165,271,48,gold,rust)
    sprig(289,154,215,34,clay,ink)
    pot(66,94,1,'0.25')
    pot(178,94,1.15,'1/4')
    pot(289,94,1,'25%')
    box(0,0,w,54,paper)
    text(23,23,'ELEMENTARY',10,dark)
    text(w-159,23,'Includes a Lean 4 notebook',10.4,ink,'Helvetica')
    c.showPage()
    c.save()
    with pymupdf.open('jacket.pdf') as doc:
        doc[0].get_pixmap(matrix=pymupdf.Matrix(4,4)).save('jacket.png')
        doc[0].get_pixmap(matrix=pymupdf.Matrix(1.5,1.5)).save('small.png')

if __name__=='__main__':jacket()
