"""Vector diagrams for the mathematical figures. Screen images are rendered from the same PDF paths."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sin,cos,atan2,pi
import pymupdf
def figures():
    blue='#17203A'
    red='#AC4125'
    teal='#354CB0'
    grey='#7D88A9'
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
    from math import log10,log2,prod
    import json
    from pathlib import Path
    info=json.loads(Path('results.json').read_text())
    grid='#D1D9E9'
    def plot(xt,yt,legend=()):
        u,v=xt[0],xt[-1]
        a,b=yt[0],yt[-1]
        def coord(x,y):return (32+(x-u)*248/(v-u),22+(y-a)*95/(b-a))
        for y in yt:
            _,p=coord(0,y)
            line(32,p,280,p,grid,.6)
            text(16,p-3,f'{y:g}',9)
        line(32,22,280,22);line(32,22,32,117)
        for x in xt:
            p,_=coord(x,0)
            text(p,9,f'{x:g}',9)
            line(p,22,p,19)
        for i,(name,color) in enumerate(legend):
            x=150+(i-(len(legend)-1)/2)*(105 if len(legend)<=2 else 90)
            text(x,130,name,10,color,'Helvetica-Bold')
        return coord
    def trace(x,y,coord,color):
        points=[coord(a,b) for a,b in zip(x,y)]
        for p,q in zip(points,points[1:]):line(*p,*q,color,1.5)
        for p in points:dot(*p,color,2.4)
    def bars(x,y,v,dx,dy,color):
        for i,val in enumerate(v):
            cv.setFillColor(HexColor(color))
            cv.rect(x+i*dx,y,dx*.65,val*dy,stroke=0,fill=1)
        line(x-4,y,x+dx*len(v),y)
    for k in [2,3,4,5,7,8,10,11,13,15,19,20,22,24]:
        name=f'fig{k}'
        cv=Canvas(name+'.pdf',pagesize=(300,145),invariant=True)
        cv.setLineCap(1)
        if k==2:
            pos=plot([3,4,5,6,7,8,9],[0,.1,.2,.3,.4,.5],[('Standard deviation by sketch size',teal)])
            trace(range(3,10),[(2/2**i)**.5 for i in range(3,10)],pos,teal)
        if k==3:
            cv.setStrokeColor(HexColor(blue));cv.circle(92,73,54)
            for j in range(16):
                x,y=92+54*cos(j*pi/8),73+54*sin(j*pi/8)
                cv.setStrokeColor(HexColor('#8091CB'));cv.setLineWidth(.6)
                cv.circle(x,y,108*sin(pi/32))
                dot(x,y,teal,2.7)
            x=92+54*cos(pi/16);y=73+54*sin(pi/16)
            line(92,73,x,y,red,1.2);dot(x,y,red,2.3)
            text(224,105,'worst midpoint',10,red)
            arrow(187,101,x+4,y+2,red)
            text(220,48,'16 net points',11,teal)
            text(220,31,'radius 0.196',10)
        if k in (4,7):
            a,b,al,bl=([1]+[0]*7,[1/8]*8,'Before mixing','After mixing') if k==4 else ([1/8]*8,[.5]+[1/14]*7,'Uniform sampling','Leverage sampling')
            for x,arr,title,color in [(21,a,al,teal),(169,b,bl,red)]:
                text(x+55,127,title,10,color,'Helvetica-Bold')
                bars(x,23,arr,14,90 if k==4 else 180,color)
                for i in range(8):text(x+14*i+4,10,i+1,9)
                text(x+64,85 if k==4 else 81,'max = '+f'{max(arr):g}',10)
        if k==5:
            pos=plot(range(0,33,4),[0,.25,.5,.75,1],[('64 buckets',red),('256 buckets',teal)])
            for s,c in [(64,red),(256,teal)]:
                pts=[pos(r,1-prod(1-i/s for i in range(r))) for r in range(33)]
                for p,q in zip(pts,pts[1:]):line(*p,*q,c,1.6)
                for p in pts[::4]:dot(*p,c,2)
        if k in (8,13):
            p=cv.beginPath();p.moveTo(108,32);p.lineTo(222,32);p.lineTo(108,113);p.close()
            cv.setFillColor(HexColor('#E6EAFA'));cv.drawPath(p,stroke=0,fill=1)
            line(15,32,285,32);line(108,32,108,113,teal,1.65);line(108,32,222,32,teal,1.65)
            line(108,113,222,32,red,1.7);line(108,42,118,42);line(118,42,118,32)
            for x,y in [(108,32),(108,113),(222,32)]:dot(x,y,blue,2.5)
            a,b,d,e=('response','full fit','sketched fit','optimal residual') if k==8 else ('input column','projection','truncation','outside range')
            text(108,124,a);text(108,13,b);text(222,13,d);text(56,70,e,10,teal);text(205,85,'total error',10,red)
        if k==10:
            for x,a,b,label in [(72,58,11.6,'Original map'),(228,42,42,'Transformed map')]:
                line(x-65,80,x+65,80,grey);line(x,25,x,135,grey)
                cv.setStrokeColor(HexColor(teal));cv.setLineWidth(1.5)
                cv.ellipse(x-a,80-b,x+a,80+b)
                for i in range(12):dot(x+a*cos(i*pi/6),80+b*sin(i*pi/6),red,2.2)
                text(x,9,label,11)
            arrow(141,80,159,80,red)
        if k==11:
            pos=plot(range(-4,11,2),[0,1,2,3,4],[('Effective dimension by log base 2 of penalty',teal)])
            graph(lambda x:sum(a/(a+2**x) for a in [1,4,16,64]),-4,10,pos,teal)
            dot(*pos(3,2),red,3);text(*pos(4.7,2.4),'(3, 2)',10,red)
        if k==15:
            pos=plot([0,.2,.4,.6,.8,1],[0,.25,.5,.75,1],[('q = 0',blue),('q = 1',teal),('q = 4',red)])
            for q,c in [(0,blue),(1,teal),(4,red)]:graph(lambda x:x**(2*q+1),0,1,pos,c)
        if k==19:
            pos=plot([0,15,30,45,60,75,90],[0,.5,1,1.5,2],[('Signs',teal),('Gaussian',red)])
            graph(lambda x:sin(x*pi/90)**2,0,90,pos,teal)
            line(*pos(0,2),*pos(90,2),red,1.7)
        if k==20:
            pos=plot([0,4,8,12,16,20],[0,100,200,300,400],[('Product of k and residual sample count',teal)])
            trace(range(1,20),[i*(80-4*i) for i in range(1,20)],pos,teal)
            dot(*pos(10,400),red,3.4)
        if k==22:
            line(23,77,277,77)
            for x in range(5):
                u=42+54*x
                line(u,74,u,80);text(u,62,x+1,10)
            for x in [42,150,258]:
                line(x,77,x,106,teal,1.5);dot(x,106,teal,4);text(x,118,'1/3',11,teal)
            for s in [-1,1]:
                x=150+54*s*(8/3)**.5
                line(x,77,x,33.5,red,1.5);dot(x,33.5,red,4);text(x,17,'1/2',11,red)
        if k==24:
            pos=plot([0,4,8,12,16,20,24,28,32],[-10,-8,-6,-4,-2,0,2],[('Upper bound',red),('Observed error',teal)])
            d=info['slq']['error']
            x=list(map(int,d))
            trace(x,[log10(9*(7/9)**(2*i)/i) for i in x],pos,red)
            trace(x,[log10(abs(v)) for v in d.values()],pos,teal)
        cv.showPage();cv.save()
        with pymupdf.open(name+'.pdf') as d:d[0].get_pixmap(matrix=pymupdf.Matrix(3,3)).save(name+'.png')
if __name__=='__main__':figures()
