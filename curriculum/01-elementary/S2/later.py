from pathlib import Path
from math import sin,cos,pi
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import pymupdf

D = Path(__file__).resolve().parent
I,R,B,G,Y = "#12334B","#D74A42","#2177AF","#168476","#FFBF45"
W,L,M,P,H="#FFFFFF","#EEF7FD","#E8F7F2","#FDEFEA","#FFF4DB"

def text(x,y,s,size=12,color=I):
    c.setFillColor(HexColor(color))
    c.setFont('Helvetica-Bold',size)
    c.drawCentredString(x,y,str(s))

def style(fill,edge=None,w=1):
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(edge or fill))
    c.setLineWidth(w)

def box(x,y,w,h,r,fill,edge=None,lw=1):
    style(fill,edge,lw)
    c.roundRect(x,y,w,h,r,fill=1,stroke=int(bool(edge)))

def line(x,y,a,b,col=I,w=1):
    style(col,None,w)
    c.line(x,y,a,b)

def dot(x,y,r,col=I,edge=None):
    style(col,edge)
    c.circle(x,y,r,stroke=int(bool(edge)),fill=1)

def poly(points,fill,edge=None,lw=1):
    style(fill,edge,lw)
    p=c.beginPath()
    p.moveTo(*points[0])
    for x,y in points[1:]:
        p.lineTo(x,y)
    p.close()
    c.drawPath(p,fill=1,stroke=int(bool(edge)))

def arrow(x,y,z,h,col=I):
    c.saveState()
    from math import atan2,degrees,hypot
    c.translate(x,y)
    c.rotate(degrees(atan2(h-y,z-x)))
    n=hypot(z-x,h-y)
    line(0,0,n-4,0,col,2)
    poly([(n,0),(n-6,3.7),(n-6,-3.7)],col)
    c.restoreState()

def pencil(x,y,h):
    box(x-2.6,y,5.2,h,1,Y,I,.65)
    line(x-1.1,y+2,x-1.1,y+h-2,W,.7)
    poly([(x-2.6,y+h),(x,y+h+7),(x+2.6,y+h)],H,I,.65)
    poly([(x-1,y+h+4),(x,y+h+7),(x+1,y+h+4)],I)

def nine():
    box(4,29,111,119,9,L)
    box(219,29,77,119,9,M)
    box(118,29,66,119,9,H)
    for index,x in enumerate([12,46,80,227,261]):
        color=B if index<3 else G
        for k in range(3): pencil(x+6+k*8,59,62-(k%2)*5)
        box(x,54,27,54,3,color,I,.9)
        line(x+4,102,x+23,102,W,.8)
        text(x+13.5,75,"10",13,W)
        line(x+4,60,x+23,60,W,.8)
    c.saveState()
    c.translate(-112,0)
    for k,h in enumerate([50,61,56,48]):
        pencil(248+k*10,69,h)
    poly([(241,93),(285,93),(280,54),(246,54)],R,I)
    box(239,90,48,6,2,W,I)
    text(263,66,"4",15,W)
    c.restoreState()
    text(59,36,"30",13,B)
    text(257,36,"20",13,G)
    text(151,36,"4 ones",11)
    text(201,80,"+",23)
    text(150,7,"34  +  20  =  54",17)

def unit(x,y,w,col,edge=I):
    box(x,y,w,w,1.1,col,edge,.6)
    line(x+1.6,y+w-1.6,x+w-1.6,y+w-1.6,W,.7)

def rod(x,y,w,col):
    for j in range(10): unit(x,y+j*w,w,col)

def ten():
    box(4,34,120,114,9,L)
    box(176,34,120,114,9,M)
    for j,col in enumerate([B,B,R]): rod(14+j*12,53,8,col)
    for j in range(10,13):
        unit(58+11*(j%5),117-14*(j//5),8,B if j<8 else R)
    box(54,99,60,30,4,W,G,1.7)
    for j in range(10):
        unit(58+11*(j%5),117-14*(j//5),8,B if j<8 else R)
    text(84,62,"13 ones",10)
    for j,col in enumerate([B,B,R,G]): rod(190+j*12,53,8,col)
    for j in range(3): unit(249+j*11,89,8,R)
    text(150,103,"10 ones",10,G)
    arrow(130,91,170,91,G)
    text(150,71,"1 ten",10,G)
    text(64,12,"28 + 15",16)
    text(236,12,"43",16)
    text(150,11,"=",19)

def cross(x,y,w,h):
    line(x-1,y-1,x+w+1,y+h+1,W,3.8)
    line(x-1,y-1,x+w+1,y+h+1,R,2.1)

def eleven():
    box(3,33,77,114,8,L)
    box(101,33,108,114,8,H)
    box(231,33,66,114,8,M)
    for j in range(5): rod(9+j*10,56,7,G if j==4 else B)
    for j in range(2): unit(65,90-j*11,7,Y)
    for j in range(4): rod(108+j*10,56,7,B)
    for j in range(12):
        unit(154+j%4*12,100-j//4*13,8,G if j<10 else Y)
    for j in range(2): cross(108+j*10,56,7,70)
    for j in range(7): cross(154+j%4*12,100-j//4*13,8,8)
    for j in range(2): rod(238+j*10,56,7,B)
    for j in range(5):
        unit(264+j%3*10,95-j//3*12,7,G if j<3 else Y)
    arrow(83,90,98,90,G)
    arrow(212,90,228,90,G)
    text(41,13,"52",16)
    text(155,13,"4 tens   12 ones",11)
    text(264,13,"25",16)
    text(155,133,"Take away 27",10,R)

def twelve():
    for y,x0,x1,lo,hi,col in [(116,30,251,29,63,B),(42,36.5,257.5,30,64,G)]:
        line(10,y,289,y,I,1.1)
        for k in range(-2,40):
            x=30+k*6.5
            tall=5 if (29+k)%5==0 else 2.3
            line(x,y-tall,x,y+tall,I,.75)
        line(x0,y,x1,y,col,4)
        for x,t in [(x0,lo),(x1,hi)]:
            dot(x,y,4.4,col,I)
            text(x,y+12 if lo==29 else y-21,t,14,col)
        box((x0+x1)/2-33,y-11,66,22,8,col)
        text((x0+x1)/2,y-4,"34 steps",11,W)
    for x in (30,251):
        arrow(x,101,x+6.5,56,R)
        text(x+23,75,"+1",12,R)
    text(145,74,"Same gap",12)

def bird(x,y,col):
    poly([(x-3,y+1),(x-5,y+3),(x-4,y-1),(x-1,y-2)],col)
    dot(x,y,3.2,col)
    dot(x+2,y+2.4,2.2,col)
    dot(x+2.6,y+3,.55,W)
    poly([(x+4,y+3.2),(x+6,y+2.4),(x+4,y+1.6)],Y)
    line(x-1.6,y+.1,x+.3,y-1,W,.65)

def thirteen():
    for left,n,fill,co in [(4,12,L,B),(115,20,M,G),(226,15,H,I)]:
        box(left,21,70,115,8,fill,co,1)
        for j in range(n):
            bird(left+9+13*(j%5),121-16*(j//5),co)
        line(left+8,55,left+62,55,co,.75)
        text(left+35,31,n,18,co)
    for x,s,co in [(94.5,"+8",G),(205.5,"-5",R)]:
        arrow(x-15,80,x+15,80,co)
        text(x,90,s,14,co)

def fourteen():
    for y,split,start,end in [(105,9,9,4),(31,8,8,5)]:
        for k in range(13):
            x=11+20*k+(21 if k>=split else 0)
            unit(x,y,17,R if k<9 else B)
            if k==8: dot(x+8.5,y+8,3,Y,I)
        pos=11+20*split+9
        line(pos,y-4,pos,y+21,I,1.2)
        text((11+pos)/2,y+26 if split==9 else y-19,start,15)
        text((pos+289)/2,y+26 if split==9 else y-19,end,15)
    arrow(180,99,198,53,G)
    text(97,73,"Move one cube",12,G)

def fifteen():
    for x,fill,price,label,col in [(52,L,27,'Kite',B),(150,M,8,'String',G),(248,H,16,'Star',R)]:
        box(x-45,7,90,144,8,fill)
        text(x,49,label,12)
        poly([(x-38,26),(x-28,39),(x+37,39),(x+37,13),(x-28,13)],W,col,1.15)
        dot(x-27,26,2.5,col)
        text(x+5,21,str(price)+" points",11.5,col)
    style(I,None,1.4)
    c.bezier(51,82,50,67,78,84,69,60)
    for x,y in [(57,74),(70,68)]:
        poly([(x-4,y-3),(x+4,y+3),(x+4,y-3),(x-4,y+3)],R,I,.6)
    for a,b,col in [((51,142),(23,119),Y),((23,119),(51,81),B),((51,81),(79,119),R),((79,119),(51,142),G)]:
        poly([(51,119),a,b],col,I,.9)
    style(G,None,1.5)
    c.bezier(162,83,160,50,183,91,185,64)
    box(133,82,34,47,3,Y,I,1.3)
    for j in range(9): line(135,86+4.5*j,165,82+4.5*j,W,1.4)
    for y in [76,125]: box(126,y,48,8,3,G,I,1.1)
    star=[]
    for j in range(10):
        a=pi/2+pi*j/5
        r=35 if j%2==0 else 16
        star.append((248+cos(a)*r,106+sin(a)*r))
    poly(star,Y,I,1.4)
    for j in range(0,10,2): line(248,106,*star[j],R,.8)

def seat(x,y,filled):
    box(x-9,y-9,18,18,4,B if filled else W,I,1)
    line(x-6,y-5,x+6,y-5,W if filled else G,1)
    if filled:
        dot(x,y+2,3.4,W)
    else:
        line(x-3,y+2,x+3,y+2,G,1)
        line(x,y-1,x,y+5,G,1)

def sixteen():
    box(6,35,288,118,20,L,B,1.1)
    for i in range(4):
        for j in range(10): seat(30+26*j+(6 if j>=5 else 0),132-25*i,10*i+j<36)
    dot(60,16,6,B)
    text(101,12,"36 filled",12)
    dot(194,16,6,W,G)
    text(231,12,"4 free",12,G)

def later():
    global c
    for n,draw in enumerate([nine,ten,eleven,twelve,thirteen,fourteen,fifteen,sixteen],9):
        base=D/f"fig{n}"
        c=Canvas(str(base.with_suffix('.pdf')),pagesize=(300,158),invariant=True)
        c.setLineCap(1)
        c.setLineJoin(1)
        box(0,0,300,158,0,W)
        draw()
        c.showPage()
        c.save()
        with pymupdf.open(base.with_suffix('.pdf')) as doc:
            doc[0].get_pixmap(matrix=pymupdf.Matrix(3,3),alpha=False).save(base.with_suffix('.png'))

if __name__=='__main__':
    later()
