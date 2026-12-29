"""Vector diagrams for the mathematical figures. Screen images are rendered from the same PDF paths."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sin,cos,atan2,pi
import pymupdf
def figures():
    blue='#153239'
    red='#AC3053'
    teal='#006A61'
    grey='#849F9A'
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
    from math import log, exp, erf, sqrt, pi
    from statistics import NormalDist
    import json
    from pathlib import Path
    data=json.loads(Path('results.json').read_text())
    grid='#D6E6E4'
    def plot(xt,yt,legend=()):
        u,v=xt[0],xt[-1]
        a,b=yt[0],yt[-1]
        def coord(x,y):return (35+(x-u)*244/(v-u),24+(y-a)*94/(b-a))
        for y in yt:
            _,p=coord(0,y)
            line(35,p,279,p,grid,.6)
            text(16,p-3,f'{y:g}',8.8)
        line(35,24,279,24);line(35,24,35,118)
        for x in xt:
            p,_=coord(x,0)
            text(p,10,f'{x:g}',8.8)
            line(p,24,p,21)
        for i,(name,color) in enumerate(legend):
            x=151+(i-(len(legend)-1)/2)*(117 if len(legend)<=2 else 86)
            text(x,131,name,10,color,'Helvetica-Bold')
        return coord
    def trace(x,y,coord,color):
        points=[coord(a,b) for a,b in zip(x,y)]
        for p,q in zip(points,points[1:]):line(*p,*q,color,1.5)
        for p in points:dot(*p,color,2.15)
    def poly(points,fill,outline):
        p=cv.beginPath();p.moveTo(*points[0])
        for x,y in points[1:]:p.lineTo(x,y)
        p.close()
        cv.setFillColor(HexColor(fill));cv.setStrokeColor(HexColor(outline))
        cv.setLineWidth(.75);cv.drawPath(p,stroke=1,fill=1)
    for k in [2,3,4,6,8,9,10,13,15,17,19,21,25,26,27,29,30,31,32]:
        name=f'fig{k}'
        cv=Canvas(name+'.pdf',pagesize=(300,145),invariant=True)
        cv.setLineCap(1)
        if k in (2,25):
            pos=plot([1,10,20,30,40,50],[0,.25,.5,.75,1] if k==2 else [1.8,2.2,2.6,3,3.4],[('Independent',teal),('Identical copies',red)])
            curve=(lambda x:1-.95**x) if k==2 else (lambda x:NormalDist().inv_cdf((1+.95**(1/x))/2))
            graph(curve,1,50,pos,teal)
            line(*pos(1,curve(1)),*pos(50,curve(1)),red,1.6)
        if k==3:
            pos=plot(range(-3,4),[-3,-2,-1,0,1,2,3],[('Hard',teal),('Soft',red)])
            for s in [-1,1]:
                line(*pos(s,s),*pos(3*s,3*s),teal,1.7)
                line(*pos(s,0),*pos(3*s,2*s),red,1.7)
                dot(*pos(s,s),teal,3);dot(*pos(s,s),'#FFFFFF',1.6)
                dot(*pos(s,0),teal,2)
            line(*pos(-1,0),*pos(1,0),teal,1.6)
        if k==4:
            pos=plot(range(-4,5),[0,.1,.2,.3,.4],[('Mean -1',red),('Mean +1',teal)])
            def norm(x):return exp(-x*x/2)/sqrt(2*pi)
            pts=[pos(i/50,norm(1+abs(i/50))) for i in range(-200,201)]
            poly([pos(-4,0)]+pts+[pos(4,0)],'#FBE0C2','#E7B481')
            for j,c in [(-1,red),(1,teal)]:graph(lambda x:norm(x-j),-4,4,pos,c)
        if k==6:
            pos=plot([.5,.6,.7,.8,.9,1],[0,.25,.5,.75,1],[('Signal exponent by sparsity exponent',teal)])
            graph(lambda x: x-.5 if x<=.75 else (1-sqrt(1-x))**2,.5,1,pos,teal)
            text(*pos(.69,.70),'detectable',11,teal);text(*pos(.84,.12),'indistinguishable',9,red)
            dot(*pos(.75,.25),red,2.5)
        if k==8:
            pos=plot(range(0,11,2),[0,4,8,12,16],[('Risk',blue),('Variance',teal),('Squared bias',red)])
            x=list(range(11))
            y=[sum(9/i**2 for i in range(j+1,11)) for j in x]
            trace(x,x,pos,teal);trace(x,y,pos,red);trace(x,[a+b for a,b in zip(x,y)],pos,blue)
        if k==9:
            def xy(a,b):return 118+34*a,62+34*b
            line(50,62,268,62,grey);line(118,11,118,137,grey)
            poly([xy(-1,0),xy(0,1),xy(1,0),xy(0,-1)],'#E1F1EC',teal)
            x,y=xy(2,.5)
            for r in (.38,.73,sqrt(1.25),1.48):
                cv.setStrokeColor(HexColor(red));cv.circle(x,y,r*34)
            line(x,y,*xy(1,0),blue)
            dot(*xy(1,0),teal,3.2);dot(x,y,red,3.2)
            text(263,85,'(2, 0.5)',10,red);text(114,13,'(1, 0)',10,teal);arrow(130,17,151,58,teal)
            text(66,112,'Unit ball',10,teal)
            arrow(66,104,100,74,teal)
        if k==10:
            for s in (-1,1):
                poly([(150,75),(150+s*20,135),(150+s*118,135),(150+s*118,15),(150+s*20,15)],'#DAECE8',teal)
            line(16,75,285,75,blue);line(150,9,150,139,red,1.5)
            text(81,98,'allowed',11,teal);text(223,98,'allowed',11,teal)
            text(218,45,'null line',10,red);arrow(192,47,154,47,red)
        if k==13:
            pos=plot([1,2,3,4],[-.5,0,.5,1,1.5,2,2.5],[('Before projection',red),('After projection',teal)])
            trace([1,2,3,4],[1.5,2,1.5,-.25],pos,red)
            trace([1,2,3,4],[1.75,1.75,1.5,0],pos,teal)
        if k==15:
            pos=plot(range(-6,7,2),[0,.25,.5,.75,1],[('Success probability',teal),('Scaled curvature',red)])
            f=lambda x:1/(1+exp(-x))
            graph(f,-6,6,pos,teal)
            graph(lambda x:4*f(x)*(1-f(x)),-6,6,pos,red)
        if k==17:
            pos=plot([1,5,10,15,20],[0,5,10,15,20],[('Algebraic rank',red),('Effective rank',teal)])
            x=range(1,21)
            trace(x,x,pos,red)
            trace(x,[sum(1/i for i in range(1,j+1)) for j in x],pos,teal)
        if k==19:
            for x,t in [(76,'Conditional graph'),(224,'Marginal graph')]:
                text(x,130,t,10,blue,'Helvetica-Bold')
                for s in (-1,1):
                    line(x+s*46,40,x,108,teal,1.7)
                    text(x+s*36,78,'0.7',9,teal)
                if x>100:
                    line(x-46,40,x+46,40,red,1.7)
                    text(x,27,'0.49',10,red)
                for j,(u,v) in enumerate([(x-46,40),(x,108),(x+46,40)]):
                    dot(u,v,blue,9)
                    text(u,v-3,j+1,9,'#FFFFFF')
        if k==21:
            pos=plot([0,.5,1,1.5,2,2.5,3],[0,.25,.5,.75,1],[('Squared alignment by spike size',teal)])
            graph(lambda x:0 if x<=.5 else (1-.25/x**2)/(1+.25/x),0,3,pos,teal)
            dot(*pos(.5,0),red,3)
        if k==26:
            pos=plot([0,.4,.8,1.2,1.6,2,2.4],[0,.25,.5,.75,1],[('Conditional tail probability',teal)])
            f=lambda t:(1-erf(2.4/sqrt(2)))/(1-erf(t/sqrt(2)))
            graph(f,0,2.4,pos,teal)
            for x in [0,2.1]:dot(*pos(x,f(x)),red,2.8)
        if k==27:
            pos=plot([1,2,3,4],[0,.02,.04,.06,.08,.1],[('Ordered values',red),('Critical line',teal)])
            line(*pos(1,.02),*pos(4,.08),teal,1.6)
            for i,v in enumerate([.013,.042,.055,.081],1):dot(*pos(i,v),red,2.8)
        if k==29:
            pos=plot([6,8,10,12],[0,.25,.5,.75,1],[('Quarter power',red),('Third power',teal)])
            line(*pos(6,1),*pos(12,1),red,1.6)
            trace([6,8,10,12],[2**(-x/6) for x in [6,8,10,12]],pos,teal)
            text(*pos(9,.13),'log base 2 of sample size',9)
        if k==30:
            pos=plot([0,2,4,6,8,10,12],[0,.25,.5,.75,1],[('Unit scale',teal),('Scale six',red)])
            r=data['coverage']['median_radius']
            line(*pos(r,0),*pos(r,1),grey)
            for s,c in [(1,teal),(6,red)]:
                f=lambda x:erf(x/(s*sqrt(2)))
                graph(f,0,12,pos,c);dot(*pos(r,f(r)),c,2.8)
        if k==31:
            pos=plot([0,.3,.6,.9,1.2,1.5],[0,.3,.6,.9,1.2],[('Corrected',teal),('Labels alone',red)])
            line(*pos(0,1),*pos(1.5,1),red,1.5)
            graph(lambda x:1-1.6*x+10*x*x/9,0,1.5,pos,teal);dot(*pos(.72,.424),blue,2.9)
        if k==32:
            pos=plot([0,1,2,3],[0,.3,.6,.9,1.2],[('Pooled',red),('By group',teal)])
            line(*pos(0,.9),*pos(3,.9),blue,.8)
            for j in range(2):
                for l,c in [(0,red),(1,teal)]:
                    r=data['coverage']['pooled'][j] if not l else data['coverage']['stratified'][j]['coverage']
                    x=79+134*j+24*l
                    y=pos(0,r['mean'])[1]
                    cv.setFillColor(HexColor(c));cv.rect(x-8,24,16,y-24,stroke=0,fill=1)
                    dy=2*r['se']*94/1.2
                    line(x,y-dy,x,y+dy,blue,1.2);dot(x,y,blue,1.45)
                    for z in [y-dy,y+dy]:line(x-3,z,x+3,z,blue,.85)
            cv.setFillColor(HexColor('#FFFFFF'));cv.rect(0,1,300,19,stroke=0,fill=1)
            text(91,8,'Unit scale',10);text(225,8,'Scale six',10)
        cv.showPage();cv.save()
        with pymupdf.open(name+'.pdf') as d:d[0].get_pixmap(matrix=pymupdf.Matrix(3,3)).save(name+'.png')
if __name__=='__main__':figures()
