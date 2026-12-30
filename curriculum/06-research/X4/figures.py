"""Vector diagrams for the mathematical figures. Screen images are rendered from the same PDF paths."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sin,cos,atan2,pi
import pymupdf
def figures():
    blue='#122B3E'
    red='#AC4125'
    teal='#006862'
    grey='#86A8A6'
    def text(x,y,v,size=11,c=blue,font='Helvetica'):
        cv.setFillColor(HexColor(c))
        cv.setFont(font,size)
        cv.drawCentredString(x,y,str(v))
    def line(x,y,u,v,c=blue,w=.8):
        cv.setStrokeColor(HexColor(c));cv.setLineWidth(w)
        cv.line(x,y,u,v)
    def dot(x,y,c=red,r=3.4):
        cv.setFillColor(HexColor(c));cv.circle(x,y,r,stroke=0,fill=1)
    def arrow(x,y,u,v,c=teal):
        a=atan2(v-y,u-x)
        line(x,y,u,v,c,1.35)
        for b in (a-.5,a+.5):line(u,v,u-5*cos(b),v-5*sin(b),c,1.35)
    def graph(f,l,r,assoc,c):
        for i in range(200):
            x=l+(r-l)*i/200;y=l+(r-l)*(i+1)/200
            line(*assoc(x,f(x)),*assoc(y,f(y)),c,1.7)
    for k in (1,5,6,7,8,13,14,15,17,25,27,29,31,32):
        name=f'fig{k}'
        cv=Canvas(name+'.pdf',pagesize=(300,145),invariant=True)
        cv.setLineCap(1)
        if k==1:
            line(26,22,285,22);line(26,22,26,136)
            for j in range(7):
                line(26,22+j*18,278,22+j*18,'#CFDDDC',.5);text(14,19+j*18,j,9)
            for i in range(6):
                x=26+i*48
                text(x,8,i,9); y=22+18*max(i,1)
                if i:line(x-48,22+18*max(i-1,1),x,y,teal,1.7)
                dot(x,y,teal)
                if i:line(x-48,22+18*i,x,40+18*i,red,1)
                dot(x,40+18*i,red,2)
            text(52,117,'genus 0',10,red);text(215,65,'genus 1',10,teal)
            text(286,8,'n')
        if k==5:
            for x,y,v in [(55,113,'Sym^d X'),(245,113,'Sym^(d+1) X'),(55,24,'Pic^d X'),(245,24,'Pic^(d+1) X')]:text(x,y,v,13)
            for x in (55,245):arrow(x,104,x,42)
            for y in (29,118):arrow(96,y,195,y)
            text(146,127,'add x',10,red);text(146,38,'twist by x',10,red)
            text(29,70,'a(d)',10);text(217,70,'a(d+1)',10)
        if k==6:
            text(150,115,'A  x  A-flat',14);text(39,17,'A',14);text(262,17,'A-flat',14)
            arrow(130,106,48,35);arrow(170,106,252,35)
            text(71,81,'first',10,red);text(229,81,'second',10,red)
            text(150,56,'kernel',12,teal)
            text(150,40,'with connection',10,teal)
        if k==7:
            for y,v in [(128,'E(x)'),(8,'E')]:text(150,y,v,13,blue,'Times-Italic')
            for x,v in zip([42,150,258],['[1 : 0]','[1 : 1]','[0 : 1]']):
                arrow(150,25,x,59);arrow(x,85,150,120)
                text(x,68,v,12,red)
        if k==8:
            text(150,128,'(4, 2, 0, 0)',12);text(150,8,'(3, 2, 1, 0)',12)
            for x,v in [(63,'(4, 1, 1, 0)'),(237,'(3, 3, 0, 0)')]:
                arrow(150,121,x,86);arrow(x,60,150,25);text(x,69,v,12,red)
        if k==13:
            line(22,70,278,70,grey)
            for i in range(-4,5):dot(150+30*i,70,teal if i else red,4)
            text(150,31,'split extension',11,red);line(150,40,150,61,red)
            text(150,109,'isomorphic nonsplit extensions',11,teal)
            arrow(80,101,60,79);arrow(220,101,240,79)
            text(150,9,'t = 0',10);text(282,59,'t',10)
        if k==14:
            for i,x in enumerate((91,171,251)):text(x,126,['symmetries','variations','obstructions'][i],10)
            for j,a in enumerate((1,2,4)):
                y=99-36*j;text(26,y-3,'a = '+str(a),10)
                for i,v in enumerate((a,8+2*a,a)):
                    x=91+80*i
                    line(x-29,y,x-29+v*2.6,y,teal if i==1 else red,5)
                    text(x+25,y-3,v,10)
        if k==15:
            for i in range(4):
                x=36+76*i
                for y,v in [(109,'R'),(31,'k')]:text(x,y,v,14,blue,'Times-Italic')
                text(x,68,'degree '+str(3-i),9)
                if i:
                    arrow(x-62,113,x-14,113);text(x-38,121,'u')
                    arrow(x-14,35,x-62,35,red);text(x-38,16,'0')
        if k==17:
            text(59,114,'Ran representations',11);text(241,114,'Endofunctors',11)
            arrow(120,118,193,118);text(157,128,'Hecke',10,red)
            text(150,17,'QCoh of local systems',11)
            arrow(65,105,135,36);arrow(165,36,235,105)
            text(63,54,'localize',10,red);text(235,54,'act',10,red)
        if k==25:
            line(12,72,287,72,grey);line(150,8,150,137,grey)
            for x in (-1,1):line(150+50*x,72,150+50*x,72-46*x,grey)
            graph(lambda x:x**3-3*x,-2.04,2.04,lambda x,y:(150+50*x,72+23*y),teal)
            for x in (-1,1):dot(150+50*x,72-46*x)
            text(67,124,'(-1, 2)',10);text(232,18,'(1, -2)',10)
            text(285,60,'w',11);text(140,132,'z',11)
        if k==27:
            for y,seq in [(110,['0','P','J(Y)','J(X)','0']),(24,['0','J(X)','J(Y)','dual P','0'])]:
                for i,v in enumerate(seq):
                    x=14+68*i;text(x,y,v,11)
                    if i:arrow(x-48,y+4,x-20,y+4)
            text(184,124,'norm',10,red);text(116,38,'pullback',10,red)
            arrow(150,96,150,46,grey);text(196,69,'duality',10)
        if k==29:
            line(14,113,286,113,grey)
            for i,x in enumerate([48,116,184,252]):
                dot(x,113,teal)
                text(x,126,['r - 1','r','r + 1','r + 2'][i],12)
                arrow(x,105,150,41)
            dot(150,33,red);text(150,9,'one monodromy value',11,red)
        if k==31:
            line(8,72,292,72)
            for j in range(6):
                x=25+50*j;line(x,65,x,79);text(x,47,j-2,10)
            for j in (0,2,4):line(29+50*j,72,71+50*j,72,teal if j==2 else red,5)
            text(150,89,'base',11,teal)
            text(50,89,'s0 s1',11,red);text(250,89,'s1 s0',11,red)
            arrow(138,106,58,106);arrow(162,106,242,106)
        if k==32:
            for x in [69,231]:
                line(x-54,82,x+54,82,grey if x==69 else red,1.2);line(x,28,x,136,grey if x==69 else red,1.2)
            for a,b in [(-52,-9),(9,52)]:graph(lambda x:460/x,a,b,lambda x,y:(69+x,82+y),teal)
            text(69,7,'nearby fiber',10);text(231,7,'special fiber',10)
            arrow(136,82,164,82);dot(231,82,red)
        cv.showPage();cv.save()
        with pymupdf.open(name+'.pdf') as d:d[0].get_pixmap(matrix=pymupdf.Matrix(3,3)).save(name+'.png')
if __name__=='__main__':figures()
