"""Vector diagrams for the mathematical figures. Screen images are rendered from the same PDF paths."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sin,cos,atan2,pi
import pymupdf
def figures():
    blue='#281F4A'
    red='#B13760'
    teal='#006A61'
    grey='#A6A2BD'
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
    bg='#F5F2FA'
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
    for k in (1,2,4,6,7,10,11,12,13,15,17,18,21,22,24,25,26,27,28,29,31,32,33,35,37):
        name=f'fig{k}'
        cv=Canvas(name+'.pdf',pagesize=(300,145),invariant=True)
        cv.setLineCap(1)
        if k==1:
            head(55,'Words');head(162,'Suffixes');head(258,'Both bits')
            for y,s in zip((102,75,48,21),('000','001','101','110')):
                strip(33,y,s)
            for y,s in zip((102,62,21),('00','01','10')):strip(151,y,s)
            for y,z in ((102,102),(75,62),(48,62),(21,21)):arrow(92,y,134,z)
            arrow(189,62,230,62,red);strip(248,62,'01')
        if k==2:
            head(65,'Full words');head(227,'Mask 101')
            for i,(a,b) in enumerate(zip(('000','011','100','111'),('00','01','10','11'))):
                y=102-i*27;strip(43,y,a);arrow(111,y,187,y);strip(216,y,b)
            cv.setDash(2,3);line(65,11,65,112,red,1.5)
        if k==4:
            for x,t in [(54,'Bit 0'),(128,'Bit 1'),(202,'Union'),(266,'Both')]:head(x,t)
            for i,(a,b) in enumerate([(0,0),(0,1),(1,0),(1,1)]):
                y=102-i*26
                for x,f in zip((54,128,202,266),(a,b,a or b,a and b)):
                    dot(x,y,teal if f else grid,7)
                arrow(152,y,177,y,red)
        if k==6:
            for x,n in zip((50,130,206,268),(8,4,2,1)):
                for i in range(n):dot(x,80+(i-(n-1)/2)*13,teal if i*2<n else grey,4.4)
                text(x,10,str(n)+' live')
            for p,q in [(65,113),(145,189),(221,251)]:arrow(p,80,q,80,red)
        if k==7:
            for x,t in [(84,'left case'),(216,'right case')]:
                line(150,121,x,74);tag(x,74,t,66)
                for u in (x-34,x+34):
                    line(x,63,u,25);node(u,22,'0' if u<x else '1')
            tag(150,121,'first case',78)
            text(96,110,'0',11,red);text(204,110,'1',11,red)
        if k==10:
            axes(32,22,272,129)
            arrow(32,22,60,116,teal);arrow(60,116,238,62,red)
            arrow(32,22,238,62,blue)
            text(94,124,'state',11,teal);text(168,106,'example',11,red)
            text(184,33,'new state')
        if k==11:
            axes(32,27,274,129)
            line(40,120,178,27,teal,2.4);line(178,27,258,27,teal,2.4)
            dot(178,27);text(178,11,'1');text(263,11,'score',9)
            text(76,128,'loss',10);text(227,49,'inactive',10,red)
        if k==12:
            line(31,30,271,30,teal,2)
            line(168,30,168,115,red,1.7);line(63,30,168,115,blue)
            for p in [(63,30),(168,30),(168,115)]:dot(*p)
            line(158,30,158,40);line(158,40,168,40)
            text(168,127,'response');text(215,78,'residual',11,red)
            text(168,11,'fitted');text(66,11,'alternative')
        if k==13:
            head(74,'Objective');head(232,'Distance term')
            for offset,ys in [(0,[103,77,58,46,40]),(155,[98,64,47,33,28])]:
                pts=[(21+offset+i*27,y) for i,y in enumerate(ys)]
                axes(13+offset,15,139+offset,112)
                for p,q in zip(pts,pts[1:]):line(*p,*q,teal,1.5)
                for p in pts:dot(*p)
        if k==15:
            tag(150,120,'observations',92)
            for x,t in [(67,'features'),(233,'Gram matrix')]:
                arrow(150,108,x,86);tag(x,70,t,85)
                arrow(x,57,150,32)
            tag(150,19,'predictions',96,red)
        if k==17:
            for y,w in [(106,'101'),(71,'011'),(30,'001')]:strip(30,y,w)
            for y in [106,71]:arrow(94,y,171,88)
            arrow(94,30,171,30,red)
            tag(221,88,'1 zero, 2 ones',95,teal);tag(221,30,'2 zeros, 1 one',95,red)
        if k==18:
            for i in range(6):line(30+40*i,62,70+40*i,62)
            for i in range(7):node(30+40*i,62,str(i),red if i==3 else teal if 1<=i<=5 else grey)
            for s,y in [(1,97),(2,119)]:
                for j in (-1,1):arrow(150,y,150+40*s*j,y,teal)
            text(150,24,'Receiver 3    /    depth two')
        if k in (21,22):
            for x,n,r in [(76,6,47),(187,3,28),(253,3,28)]:
                pts=[(x+r*sin(i*2*pi/n),71+r*cos(i*2*pi/n)) for i in range(n)]
                edges(pts)
                if k==22 and x==187:
                    for p,q in zip(pts,pts[1:]+pts[:1]):
                        a,b=p;u,v=q
                        arrow(.8*a+.2*u,.8*b+.2*v,.28*a+.72*u,.28*b+.72*v,red)
                for i,p in enumerate(pts):dot(*p,red if k==22 and i==0 and x!=253 else teal,5)
            text(76,6,'Cycle' if k==21 else 'No return in three',10)
            text(220,6,'Two triangles' if k==21 else 'A return in three',10)
        if k==24:
            for i in range(5):
                x=44+i*53
                line(x,21,x,126,grid);text(x,6,str(i))
                for c,b in [(red,52),(teal,-52),(blue,0)]:
                    y=74+b*(.5**i)
                    if i:line(x-53,74+b*(.5**(i-1)),x,y,c,1.3)
                    dot(x,y,c,2.5)
        if k==25:
            head(77,'Weights');head(222,'Values')
            for x,a,b in [(77,-1,2),(222,0,1)]:
                line(x-48,54,x+48,54)
                for i,v in enumerate((a,b)):
                    u=x-23+46*i
                    if v:line(u,54,u,54+25*v,red if v<0 else teal,14)
                    text(u,54+25*v+(9 if v>=0 else -17),str(v))
        if k==26:
            for y,t in [(106,'kept'),(38,'omitted')]:
                tag(44,y,t,68);arrow(80,y,113,y);tag(151,y,'mass, sum',70)
                arrow(189,y,215,72)
            tag(253,72,'merge',59,red)
        if k==27:
            for y,w in [(101,'01'),(46,'10')]:
                strip(29,y,w);arrow(72,y,116,74)
                text(250,y-4,'last = '+w[1],11,red)
            tag(157,74,'read 1/2',72)
        if k==28:
            axes(48,21,262,130)
            for i in range(3):
                x=67+i*86;text(x,6,str(i));text(31,18+45*i,str(i))
            line(67,21,153,66,blue,2)
            for y,c in [(111,red),(66,teal)]:
                line(153,66,239,y,c,2);dot(239,y,c)
            dot(67,21,blue);dot(153,66,blue)
            text(173,119,'stale residual',10,red)
            text(212,47,'refreshed',10,teal)
        if k==29:
            for offset,ok in [(0,True),(146,False)]:
                for x in [40,114]:
                    arrow(x+offset,96,77+offset,48)
                    node(x+offset,108,'0' if x==40 else '1',teal if x==40 or ok else red)
                node(77+offset,35,'2',teal if ok else red)
                text(77+offset,8,'checked' if ok else 'missing fact',10)
        if k==31:
            head(56,'Candidate');head(171,'Test 0');head(249,'Test 1')
            for y,t,r in [(89,'constant 0',False),(43,'identity',True)]:
                tag(56,y,t,82);tag(171,y,'pass',48,teal)
                tag(249,y,'pass' if r else 'fail',48,teal if r else red)
        if k==32:
            head(82,'Positions');head(226,'Verifier')
            for i,t in enumerate(('1, 2','1, 3','2, 3')):
                y=98-36*i
                tag(82,y,t,58);arrow(124,y,184,y)
                tag(226,y,'hit' if i else 'miss',56,teal if i else red)
        if k==33:
            head(71,'Training list');head(221,'Validation list')
            for x in (71,221):
                for i in range(4):
                    node(x+26*(i-1.5),86,('abaa' if x==71 else 'bcac')[i])
            tag(71,35,'fit',59);tag(221,35,'test',59,red)
            arrow(71,70,71,51);arrow(221,70,221,51);arrow(106,35,186,35)
        if k==35:
            for x,t in [(47,'Source'),(252,'Target')]:head(x,t)
            for j,(a,b,w) in enumerate([(100,100,3),(100,39,1),(39,39,4)]):
                line(56,a,243,b,teal,1.7*w)
                text(144,(a+b)/2+9,str(w),10,blue)
            for x,ab in [(47,[4,4]),(252,[3,5])]:
                for y,t in zip([100,39],ab):node(x,y,t)
        if k==37:
            line(25,73,275,73,blue)
            for x,t,c in [(54,'model A',teal),(151,'mixture',blue),(248,'model B',teal)]:
                dot(x,73,c,5);text(x,51,t,10,c)
            arrow(54,104,146,104,teal);arrow(248,104,156,104,teal)
            line(190,64,190,81,red,2);text(190,24,'target',10,red)
        cv.showPage();cv.save()
        with pymupdf.open(name+'.pdf') as d:
            d[0].get_pixmap(matrix=pymupdf.Matrix(3,3)).save(name+'.png')
if __name__=='__main__':figures()
