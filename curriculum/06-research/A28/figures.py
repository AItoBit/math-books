"""Vector diagrams for the mathematical figures. Screen images are rendered from the same PDF paths."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sin,cos,atan2,pi
import pymupdf
def figures():
    blue='#0D2C44'
    red='#AC4115'
    teal='#005D84'
    grey='#90B1BF'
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
    grid='#D7D1E9'
    bg='#EDF3F8'
    def tag(x,y,v,w=58,col=blue,size=10):
        cv.setFillColor(HexColor(bg))
        cv.setStrokeColor(HexColor(col));cv.setLineWidth(.85)
        cv.roundRect(x-w/2,y-11,w,22,5,fill=1,stroke=1)
        text(x,y-3.4,v,size,col,'Helvetica-Bold')
    def node(x,y,v,col=teal,r=10):
        dot(x,y,col,r)
        text(x,y-3.4,v,10,'#FFFFFF','Helvetica-Bold')
    def head(x,v):text(x,126,v,10,blue,'Helvetica-Bold')
    def edges(pts,col=blue):
        for p,q in zip(pts,pts[1:]+pts[:1]):line(*p,*q,col,1.45)
    def axes(x,y,u,v):
        arrow(x,y,u,y,blue)
        arrow(x,y,x,v,blue)
    def strip(x,y,word):
        for i,ch in enumerate(word):node(x+22*i,y,str(ch),teal if ch=='1' else blue,8)
    def rect(x,y,w,h,col):
        cv.setFillColor(HexColor(col));cv.rect(x,y,w,h,fill=1,stroke=0)
    def matrix(x,y,rows,r=21):
        for i,row in enumerate(rows):
            for j,v in enumerate(row):
                u=x+r*j;t=y-r*i
                c=bg if v in ('0','.') else '#D1E8EF' if v!='*' else '#FFE6C7'
                rect(u-r*.45,t-r*.45,r*.9,r*.9,c)
                if v!='.':text(u,t-3,v,10,blue if v!='*' else red,'Helvetica-Bold')
    def gridCube(x,y,size,highlight):
        def pt(i,j,k):
            return x+(i-j)*size,y-(i+j)*.35*size+k*1.2*size
        for i in range(3):
            for j in range(3):
                for a,b in (((i,j,0),(i,j,2)),((0,i,j),(2,i,j)),((i,0,j),(i,2,j))):
                    line(*pt(*a),*pt(*b),grey,.6)
        for a,b,c in highlight:line(*pt(*a),*pt(*b),c,2.1)
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    dot(*pt(i,j,k),blue if i==2 or j==2 or k==2 else grey,2.16)
        return pt
    for k in (1,2,3,5,7,8,9,11,12,13,15,16,17,18,19,20,22,23,25,26,27,29,30,31,32,34):
        name=f'fig{k}'
        cv=Canvas(name+'.pdf',pagesize=(300,145),invariant=True)
        cv.setLineCap(1)
        if k==1:
            f=gridCube(143,59,32,[((0,1,1),(2,1,1),red),((1,0,1),(1,2,1),teal),((1,1,0),(1,1,2),blue)])
            p=f(1,1,1);dot(*p,red,4.3);arrow(238,111,p[0]+5,p[1]+2,red);text(245,118,'anchor',10,red)
        if k==2:
            gridCube(78,58,27,[((i,j,0),(i,j,2),teal if i+j!=2 else red) for i in range(3) for j in range(3)])
            matrix(194,90,['..*','.*.','*..'],24)
            text(218,20,'first two indices',10)
        if k==3:
            tag(69,112,'certificate',91);tag(224,112,'obstruction',91,red)
            arrow(69,97,134,62);arrow(224,97,166,62,red)
            tag(150,45,'exact rank',84,blue)
            text(53,62,'at most',10,teal);text(240,62,'at least',10,red)
        if k==5:
            head(70,'Factors');head(230,'Arrays')
            for x,y,v in [(70,88,'a, b, c'),(230,88,'T'),(70,25,'M a, b, c'),(230,25,'F(T)')]:
                tag(x,y,v,82)
            for y in (25,88):arrow(119,y,181,y)
            for x in (70,230):arrow(x,70,x,43,red)
        if k==7:
            matrix(56,107,['*000','+*00','++*0','+++*'],25)
            for i,t in enumerate(['*   pivot','0   required zero','+   unrestricted']):text(224,99-28*i,t,11,red if not i else blue)
        if k==8:
            f=gridCube(96,59,30,[])
            for i in range(3):dot(*f(i,i,i),red,4)
            matrix(190,96,['*00','0*0','00*'],24)
            text(215,23,'selected columns',10)
        if k==9:
            for y,t in [(105,'first linear form'),(43,'second linear form')]:
                tag(62,y,t,109);arrow(120,y,148,74)
            node(162,74,'x',red,12)
            arrow(178,74,207,74);tag(250,74,'output vector',83,blue,9)
        if k==11:
            matrix(55,110,['11..','11..','..22','..22'],25)
            text(217,93,'first task',11,teal);text(217,51,'second task',11,red)
            arrow(179,97,99,97);arrow(179,55,152,55,red)
        if k==12:
            for y,s,t in [(110,'ac','low'),(72,'(a+b)(c+d)','middle'),(34,'bd','high')]:
                tag(70,y,s,89);tag(233,y,t,76)
                arrow(118,y,191,y)
            for y in [110,34]:
                arrow(118,y,191,72,red);text(160,(y+72)/2+4,'-',12,red)
        if k==13:
            head(128,'Product number');head(251,'Matrix entry')
            for i in range(7):text(44+28*i,100,i+1,10)
            for i,(label,r) in enumerate([('top left','+..+- .+'.replace(' ','')),('top right','..+.+..'),('bottom left','.+.+...'),('bottom right','+-+..+.')]):
                y=81-20*i
                for j,v in enumerate(r):
                    if v!='.':node(44+28*j,y,v,red if v=='-' else teal,7.6)
                text(254,y-3,label,9.3)
        if k==15:
            for x,t in [(54,'I J K'),(150,'J K I'),(246,'K I J')]:
                tag(x,113,t,65);arrow(x,97,150,57)
            tag(150,42,'three equal axes',111,blue);text(150,13,'cyclic regrouping',10,red)
        if k==16:
            head(51,'Left');head(150,'Right');head(249,'Output')
            for x,ls in [(51,'ij0'),(150,'0lk'),(249,'t0r')]:
                for j,s in enumerate(ls):node(x,99-j*31,s,teal if s!='0' else grey)
            for y in (99,68,37):
                text(101,y-4,'+',12);text(199,y-4,'=',12)
        if k==17:
            for x,v in [(54,'X'),(150,'Y'),(246,'Z')]:
                head(x,v)
                a,b={'X':((0,1,1),(2,1,1)),'Y':((1,0,1),(1,2,1)),'Z':((1,1,0),(1,1,2))}[v]
                gridCube(x,55,19,[(a,b,red)])
        if k==18:
            for x,y,t in [(150,112,'X'),(65,33,'Z'),(235,33,'Y')]:node(x,y,t,teal,16)
            arrow(130,97,83,50,red);arrow(87,33,213,33,red);arrow(217,50,170,97,red)
        if k==19:
            for i in range(4):
                tag(62,114-28*i,'pivot' if i==1 else 'row '+str(i),70,red if i==1 else blue)
                if i!=1:arrow(104,86,184,114-28*i,red);tag(236,114-28*i,'adjusted',77)
            text(233,83,'removed',10,red)
        if k==20:
            for j,t in enumerate('XYZ'):
                x=59+91*j;head(x,t)
                for i in range(3):dot(x,93-i*34,blue,4)
            for y in [93,59,25]:line(59,y,241,y,teal,2)
            cv.setDash(3,3);line(59,25,150,93,red,1.4);line(150,93,241,59,red,1.4)
        if k==22:
            for i,w in enumerate(['10010','01001','00100']):
                y=97-32*i;text(53,y-3,'XYZ'[i],10,blue,'Helvetica-Bold')
                for j,b in enumerate(w):node(96+33*j,y,b,teal if b=='1' else grey)
            for j in range(5):text(96+33*j,121,j+1,9.5)
        if k==23:
            node(47,72,'1');arrow(61,72,119,107);arrow(61,72,119,37)
            for y,t in [(107,'q'),(37,'1')]:
                node(133,y,t);text(90,y+8,'0' if y>72 else '1',10,red)
                for u,v in [(y+17,'q x q' if t=='q' else 'q'),(y-17,'q' if t=='q' else '1')]:
                    arrow(151,y,213,u);tag(241,u,v,44)
        if k==25:
            for x,t in [(43,'term'),(150,'term'),(257,'remainder')]:tag(x,103,t,71)
            for x in [96,203]:text(x,100,'+',12)
            for x in [43,150,257]:arrow(x,89,150,47)
            tag(150,29,'entrywise sum',98,red)
        if k==26:
            head(72,'First face');head(223,'Second face')
            matrix(54,88,['01','10'],36);matrix(205,88,['10','00'],36)
        if k==27:
            axes(21,26,280,132)
            for i in range(170):
                def xy(j):return 150+(j-85)*1.33,26+94*((j-85)/85)**2
                line(*xy(i),*xy(i+1),teal,1.8)
            for x in [28,52,118,142]:dot(*xy(x))
            dot(150,26,red,5);dot(150,26,'#FFFFFF',3.2)
            text(150,9,'0',10);text(274,11,'t',10);text(98,127,'error bound',10)
        if k==29:
            head(69,'Punctured line');head(233,'Special value')
            for x in [19,39,59,79,99,119]:dot(x,85,teal)
            arrow(136,85,191,85,red);tag(232,85,'zero',59)
            text(73,42,'minor vanishes',10);text(230,42,'minor vanishes',10)
        if k==30:
            for i,t in enumerate('ijk'):
                x=57+i*93;node(x-15,113,t);node(x+15,113,'uvw'[i],red)
                arrow(x-15,97,x,59);arrow(x+15,97,x,59,red)
                tag(x,38,'('+t+', '+'uvw'[i]+')',54)
        if k==31:
            line(33,69,266,69,grey)
            for x,v,u,c in [(38,'0','target',blue),(93,'1','4/3',teal),(258,'4','-1/3',red)]:
                node(x,69,v,c);text(x,42,u,10,c)
            for x,y,c in [(93,95,teal),(258,129,red)]:
                cv.setStrokeColor(HexColor(c));cv.setLineWidth(1.4);cv.bezier(x,81,x,y,38,y,38,81)
        if k==32:
            head(80,'Product');head(223,'Interpolation')
            for i,(a,b) in enumerate([(3,4),(9,12),(27,32),(81,80)]):
                x=44+66*i
                for dx,n,col in [(-8,a,blue),(8,b,red)]:
                    rect(x+dx-6,24,12,.97*n,col);text(x+dx,28+.97*n,n,8.8,col)
                text(x,9,i+1,10)
            rect(43,127,9,8,blue);rect(176,127,9,8,red)
        if k==34:
            matrix(36,100,['*00','0*0','00*'],26)
            text(65,15,'matrix',10)
            node(144,74,'x',red)
            tag(226,74,'one factor',84);text(226,15,'third axis',10)
        cv.showPage();cv.save()
        with pymupdf.open(name+'.pdf') as d:
            d[0].get_pixmap(matrix=pymupdf.Matrix(3,3)).save(name+'.png')
if __name__=='__main__':figures()
