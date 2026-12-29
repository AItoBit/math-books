"""Shared gifts, scales, badges, stages and seating diagrams."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

def artD():
    ink='#12334B'
    red='#D74A42'
    green='#168476'
    blue='#2177AF'
    sun='#FFBF45'
    white='#FFFFFF'
    def fill(col):
        c.setFillColor(HexColor(col))
    def box(x,y,w,h,col,r=2):
        fill(col)
        c.roundRect(x,y,w,h,r,stroke=0,fill=1)
    def oval(x,y,a,b,col):
        fill(col)
        c.ellipse(x-a,y-b,x+a,y+b,stroke=0,fill=1)
    def label(x,y,strg,col=ink,size=11):
        fill(col)
        c.setFont('Helvetica-Bold',size)
        c.drawCentredString(x,y,str(strg))
    def stroke(x,y,u,v,col=ink,w=1):
        c.setLineWidth(w)
        c.setStrokeColor(HexColor(col))
        c.line(x,y,u,v)
    for k in range(16,21):
        n='fig'+str(k)
        c=Canvas(n+'.pdf',pagesize=(300,158),invariant=True)
        box(0,0,300,158,'#F2F6F8',8)
        if k==16:
            label(150,136,'72 strips on four mats',size=13)
            for j in range(4):
                x=9+71*j
                box(x,18,67,106,white,5)
                for i in range(10):
                    box(x+7+i*5.5,72,3.75,40,green)
                box(x+5,84,57,15,ink,3)
                label(x+33,88,'10',white,10)
                for i in range(8):
                    box(x+8+i*6.4,41,4,23,red)
                label(x+33,26,'8 loose',ink,10)
        elif k==17:
            for j,(desc,start,count,col) in enumerate([
                    ('Starting strip',121,6,red),
                    ('Three squares longer',75,9,green),
                    ('Three times as long',29,18,blue)]):
                label(150,start+19,desc)
                for i in range(count):
                    color=ink if i<6 else col
                    if j==2 and i>=12:color=green
                    box(15+i*15,start,14,14,color,1)
                label(15+count*15-6,start-10,str(count),ink,9)
        elif k==18:
            label(145,138,'Round')
            label(230,138,'Square')
            for row,word in enumerate(['Moon','Fish','Leaf']):
                y=111-43*row
                label(53,y-4,word)
                for x in [145,230]:
                    if x==145:oval(x,y,19,19,white)
                    else:box(x-19,y-19,38,38,white,2)
                    if row==0:
                        oval(x,y,13,13,sun)
                        oval(x+5,y+4,10,10,white)
                    if row==1:
                        oval(x+3,y,10,7,blue)
                        p=c.beginPath()
                        p.moveTo(x-4,y)
                        p.lineTo(x-13,y-7)
                        p.lineTo(x-13,y+7)
                        p.close()
                        fill(blue)
                        c.drawPath(p,stroke=0,fill=1)
                        oval(x+8,y+1,1.5,1.5,white)
                    if row==2:
                        c.saveState()
                        c.translate(x,y)
                        c.rotate(-40)
                        oval(0,2,8,13,green)
                        stroke(0,-14,0,7,ink)
                        c.restoreState()
        elif k==19:
            for center,nr,nc,col in [(72,4,6,blue),(225,3,8,green)]:
                x0=center-8*nc
                y0=82-8*nr
                for i in range(nc):
                    for j in range(nr):
                        box(x0+16*i+.6,y0+16*j+.6,14.8,14.8,col,1.4)
                for i in range(nc):
                    for y in [y0-3,y0+nr*16+1]:
                        box(x0+16*i+1,y,14,2.5,red,1)
                for j in range(nr):
                    for x in [x0-3,x0+nc*16+1]:
                        box(x,y0+16*j+1,2.5,14,red,1)
                label(center,133,f'{nr} rows of {nc}')
                label(center,26,'24 tiles',col)
                label(center,11,f'{2*(nr+nc)} edge lights',ink)
        else:
            for r in range(7):
                for i in range(8):
                    x=14+i*20
                    y=130-20*r
                    crew=r==6 and i<4
                    free=r==6 and i==7
                    box(x,y,16,16,red if crew else ink if free else blue,4)
                    if free:
                        box(x+2,y+2,12,12,white,3)
                        label(x+8,y+4,'?',ink,11)
                    elif crew:
                        label(x+8,y+4,'L',white,10)
                    else:
                        oval(x+8,y+10,3,3,white)
                        box(x+4,y+3,8,3,white,1)
            for y,t,col in [(120,'51 visitors',blue),(89,'4 crew',red),(58,'1 free seat',ink)]:
                box(186,y-1,9,9,col)
                label(242,y,t,col)
            label(234,20,'7 rows of 8',ink,12)
        c.showPage()
        c.save()
        with pymupdf.open(n+'.pdf') as doc:
            doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3)).save(n+'.png')

if __name__=='__main__':
    artD()
