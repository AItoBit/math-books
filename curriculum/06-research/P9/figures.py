"""Vector illustrations for P9. Pure Python, no plotting or font dependencies."""
from html import escape
from itertools import product
from math import cos, exp, isfinite, pi, sin, sqrt

INK = "#152e43"
TEAL = "#00766f"
ORANGE = "#c04b27"
GRID = "#d9e4e7"
RULE = "#779199"
SHADE = "#b6e2dc"


def samples(lo, hi, steps=200):
    return [lo + (hi-lo)*i/steps for i in range(steps+1)]


def fmt(x):
    return f"{x:g}".replace("-", "−")


class Chart:
    def __init__(self, title):
        self.items = [
            '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 500 300" '
            'width="500" height="300" role="img" aria-label="'+escape(title)+'">',
            '<title>'+escape(title)+'</title>',
            '<rect width="500" height="300" fill="#fff"/>',
            '<g font-family="Arial, Helvetica, sans-serif" font-size="16" '
            f'fill="{INK}" stroke-linejoin="round" stroke-linecap="round">']

    def done(self):
        return "".join(self.items) + "</g></svg>"

    def line(self, x, y, u, v, color=GRID, w=1, dash=""):
        style = f' stroke-dasharray="{dash}"' if dash else ""
        self.items.append(f'<path d="M{x:.2f},{y:.2f}L{u:.2f},{v:.2f}" '
                          f'stroke="{color}" stroke-width="{w}"{style}/>')

    def label(self, x, y, label, anchor="middle", vertical=False):
        rot = f' transform="rotate(-90 {x} {y})"' if vertical else ""
        self.items.append(f'<text x="{x:.2f}" y="{y:.2f}" '
                          f'text-anchor="{anchor}"{rot}>{escape(str(label))}</text>')

    def axes(self, xlim, ylim, xticks, yticks, xlabel, ylabel, legend=()):
        left, right, top, bot = 68, 477, 46 if legend else 18, 243
        if any(len(fmt(t)) >= 5 for t in yticks):
            left = 79
        x0, x1 = xlim
        y0, y1 = ylim
        self.X = lambda x: left + (x-x0)/(x1-x0)*(right-left)
        self.Y = lambda y: bot - (y-y0)/(y1-y0)*(bot-top)
        self.xlim, self.ylim = xlim, ylim
        for tick in xticks:
            t, v = tick if isinstance(tick,tuple) else (tick,fmt(tick))
            x = self.X(t)
            self.line(x,top,x,bot, RULE if t == 0 else GRID)
            self.line(x,bot,x,bot+5,INK,1.3)
            self.label(x,266,v)
        for t in yticks:
            y = self.Y(t)
            self.line(left,y,right,y, RULE if t == 0 else GRID)
            self.line(left-5,y,left,y,INK,1.3)
            self.label(left-9,y+5,fmt(t),"end")
        self.line(left,top,left,bot,INK,1.5)
        self.line(left,bot,right,bot,INK,1.5)
        self.label((left+right)/2,291,xlabel)
        self.label(16,(top+bot)/2,ylabel,vertical=True)
        for j, name in enumerate(legend):
            x = [68,278][j]
            self.line(x,19,x+32,19,[TEAL,ORANGE][j],3.5,"7 5" if j else "")
            self.label(x+42,24,name,"start")

    def path(self, pts, color=TEAL, shade=False):
        xy = []
        for x,y in pts:
            assert isfinite(x) and isfinite(y)
            assert self.xlim[0]-1e-6 <= x <= self.xlim[1]+1e-6, x
            assert self.ylim[0]-1e-6 <= y <= self.ylim[1]+1e-6, y
            xy.append(f"{self.X(x):.2f},{self.Y(y):.2f}")
        d = "M" + " ".join(xy)
        if shade:
            d += f' L{xy[-1].split(",")[0]},{self.Y(0):.2f} L{xy[0].split(",")[0]},{self.Y(0):.2f}Z'
            self.items.append(f'<path fill="{SHADE}" d="{d}"/>')
        else:
            style = ' stroke-dasharray="7 5"' if color == ORANGE else ""
            self.items.append(f'<path d="{d}" fill="none" stroke="{color}" stroke-width="3.2"{style}/>')

    def curve(self, xs, f, color=TEAL, shade=False):
        self.path(((x,f(x)) for x in xs),color,shade)

    def hint(self, x, y, y0=0):
        self.line(self.X(x),self.Y(y0),self.X(x),self.Y(y),RULE,1.7,"4 4")

    def point(self, x, y, color=TEAL):
        self.items.append(f'<circle cx="{self.X(x):.2f}" cy="{self.Y(y):.2f}" '
                          f'r="4.5" fill="{color}" stroke="#fff" stroke-width="1.4"/>')


def dyck():
    chart = Chart("Five walks of six steps staying at or above zero and returning to zero")
    paths = []
    for steps in product((1,-1),repeat=6):
        h = [0]
        for step in steps:
            h.append(h[-1]+step)
        if h[-1] == 0 and min(h) == 0:
            paths.append(h)
    assert len(paths) == 5
    for i,h in enumerate(paths):
        x = [52,205,358,129,282][i]
        y = 102 if i < 3 else 241
        for j in range(4):
            chart.line(x,y-j*27,x+120,y-j*27,INK if j==0 else GRID)
        for j in range(7):
            chart.line(x+20*j,y,x+20*j,y-81,INK if j==0 else GRID)
        for j in (0,3):
            chart.label(x-9,y+5-27*j,j,"end")
        for j in (0,3,6):
            chart.label(x+20*j,y+21,j)
        for j in range(6):
            chart.line(x+20*j,y-27*h[j],x+20*(j+1),y-27*h[j+1],TEAL,3.4)
    chart.label(16,135,"Height",vertical=True)
    chart.label(265,291,"Step")
    return chart.done()


def figure(i):
    """Return a self-contained, formula-derived SVG of plate number i."""
    if i == 1:
        return dyck()
    if i == 2:
        c = Chart("Semicircle density with the interval from 1.4 to 2 shaded")
        c.axes((-2,2),(0,.35),[-2,-1,0,1,1.4,2],[0,.1,.2,.3],"x","Density")
        rho = lambda x: sqrt(max(0,4-x*x))/(2*pi)
        c.curve([2*cos(t) for t in samples(0,1,60) if 2*cos(t)>=1.4]+[1.4],rho,shade=True)
        c.hint(1.4,rho(1.4))
        c.curve([2*cos(t) for t in samples(0,pi)],rho)
    elif i == 3:
        c = Chart("Two cubic characteristic polynomials with double roots at minus and plus one")
        c.axes((-2.2,2.2),(-6.2,6.2),[-2,-1,0,1,2],[-6,-4,-2,0,2,4,6],
               "x","Polynomial value",("Product +1","Product −1"))
        for color,sgn in ((TEAL,1),(ORANGE,-1)):
            c.curve(samples(-2.2,2.2,220),lambda x:x**3-3*x-2*sgn,color)
            c.point(-sgn,0,color)
            c.point(2*sgn,0,color)
    elif i == 4:
        c = Chart("Mass bounds from single vertices and isolated edges against mean degree")
        c.axes((0,4),(0,1),[0,.5,1,2,3,4],[0,.2,.4,.6,.8,1],
               "Degree parameter  d","Mass bound",("Isolated vertices","Isolated edges"))
        c.curve(samples(0,4),lambda x:exp(-x))
        c.curve(samples(0,4),lambda x:x*exp(-2*x),ORANGE)
        c.point(.5,.5/exp(1),ORANGE)
    elif i == 5:
        c = Chart("Variance of a rotating quadratic form for sign and Gaussian coordinates")
        c.axes((0,1),(0,2.15),[0,.25,.5,.75,1],[0,.5,1,1.5,2],
               "Rotation  t / π","Variance",("Signs","Gaussian"))
        c.curve(samples(0,1),lambda x:sin(2*pi*x)**2)
        c.path([(0,2),(1,2)],ORANGE)
    elif i == 6:
        c = Chart("Continuous parts of the sample covariance laws at two aspect ratios")
        c.axes((0,6),(0,.9),range(7),[0,.2,.4,.6,.8],"Eigenvalue","Density",
               ("Aspect  1/4","Aspect  2"))
        for r,color in ((.25,TEAL),(2,ORANGE)):
            a,b=(1-sqrt(r))**2,(1+sqrt(r))**2
            c.curve([1+r-2*sqrt(r)*cos(t) for t in samples(0,pi)],
                    lambda x:sqrt(max(0,(b-x)*(x-a)))/(2*pi*r*x),color)
    elif i == 7:
        c = Chart("Plateau at 2.25 followed by the physical sample covariance outlier")
        c.axes((0,2.5),(2,4),[0,.5,1,1.5,2,2.5],[2,2.25,2.5,3,3.5,4],
               "Excess spike  d","Top eigenvalue",("Physical limit","Rejected branch"))
        outlier = lambda d:(1+d)*(1+.25/d)
        lower = (2.75-sqrt(2.75**2-1))/2
        c.hint(.5,2.25,2)
        c.path([(0,2.25)]+[(x,outlier(x)) for x in samples(.5,2.5,125)])
        c.curve(samples(lower,.5,90),outlier,ORANGE)
        c.point(.5,2.25)
    elif i == 8:
        c = Chart("Risk diverges at aspect one and is clipped at four on both sides")
        c.axes((0,4),(0,4),[0,.5,1,2,3,4],[0,1,2,3,4],"Aspect  c","Prediction risk",
               ("Noise variance  1/4","Noise variance  1"))
        c.hint(1,4)
        for s,color in ((.25,TEAL),(1,ORANGE)):
            start = (2+s+sqrt((2+s)**2+12))/6
            c.curve(samples(0,4/(4+s),100),lambda x:s*x/(1-x),color)
            c.curve([start+(4-start)*t*t for t in samples(0,1,120)],
                    lambda x:1-1/x+s/(x-1),color)
            for x,y in ((.5,s),(2,.5+s)):
                c.point(x,y,color)
    elif i == 9:
        c = Chart("Poisson smoothing of equal masses at minus and plus one half")
        c.axes((-2,2),(0,1.45),[-2,-1,-.5,0,.5,1,2],[0,.3,.6,.9,1.2],
               "Energy  E","Smoothed density",("Height  0.12","Height  1"))
        for h,color in ((.12,TEAL),(1,ORANGE)):
            c.curve(samples(-2,2,240),
                    lambda x:h/(2*pi)*(1/((x-.5)**2+h*h)+1/((x+.5)**2+h*h)),color)
    elif i == 10:
        c = Chart("Power of the dimension in the entry and averaged local law errors")
        c.axes((0,1),(-1,0),[0,.25,.5,.75,1],[-1,-.75,-.5,-.25,0],
               "Height exponent  a","Error exponent",("Entry","Average"))
        for p,color in ((.5,TEAL),(1,ORANGE)):
            c.path([(0,-p),(1,0)],color)
            c.point(.5,-p/2,color)
    elif i == 11:
        c = Chart("Spike recovery begins at strength one with linear and quadratic growth")
        c.axes((0,3),(0,1.4),[0,.5,1,1.5,2,2.5,3],[0,.25,.5,.75,1,1.25],
               "Spike strength  θ","Limiting value",("Squared overlap","Eigenvalue excess"))
        c.hint(1,1.4)
        c.curve(samples(0,3,198),lambda x:0 if x<=1 else 1-x**-2)
        c.curve(samples(0,3,198),lambda x:0 if x<=1 else x+1/x-2,ORANGE)
    elif i == 12:
        c = Chart("A vertical probe at the cusp and its leading cube root approximation")
        c.axes((0,1),(0,1.05),[0,.25,.5,.75,1],[0,.2,.4,.6,.8,1],
               "Height  η","Imaginary part",("Cusp probe","Cube root"))
        lo,hi=1,2
        for _ in range(52):
            y=(lo+hi)/2
            if y**3<1+y*y:
                lo=y
            else:
                hi=y
        c.path((y**3/(1+y*y),y/(1+y*y)) for y in samples(0,lo))
        c.path(((u**3,u) for u in samples(0,1)),ORANGE)
    elif i == 13:
        c = Chart("Normalized pair intensity for six angular Fourier modes, in turns")
        ticks=[(-.5,"−1/2"),(-1/3,"−1/3"),(-1/6,"−1/6"),0,
               (1/6,"1/6"),(1/3,"1/3"),(.5,"1/2")]
        c.axes((-.5,.5),(0,1.05),ticks,[0,.2,.4,.6,.8,1],
               "Angular difference  (turns)","Pair intensity")
        c.curve(samples(-.5,.5,240),lambda t:0 if t==0 else 1-(sin(6*pi*t)/(6*sin(pi*t)))**2)
    elif i == 14:
        c = Chart("The sine kernel changes sign while the pair intensity stays nonnegative")
        c.axes((-4,4),(-.3,1.05),range(-4,5),[-.2,0,.25,.5,.75,1],
               "Separation  x","Value",("Sine kernel","Pair intensity"))
        sinc = lambda x:1 if x==0 else sin(pi*x)/(pi*x)
        c.curve(samples(-4,4,240),sinc)
        c.curve(samples(-4,4,240),lambda x:1-sinc(x)**2,ORANGE)
    elif i == 15:
        c = Chart("The quartic equilibrium density develops an interior zero at t equal to two")
        c.axes((-2.1,2.1),(0,.55),[-2,-1,0,1,2],[0,.1,.2,.3,.4,.5],
               "Spectral coordinate  x","Density",("t = 1","t = 2"))
        for t,color in ((1,TEAL),(2,ORANGE)):
            b=2*(t+sqrt(t*t+12))/3
            c.curve([sqrt(b)*cos(u) for u in samples(0,pi)],
                    lambda x:(x*x+b/2-t)*sqrt(max(0,b-x*x))/(2*pi),color)
    elif i == 16:
        c = Chart("Inverse gamma overlap density with the right tail from one shaded")
        c.axes((0,4),(0,1.45),[0,(1/3,"1/3"),1,2,3,4],[0,.3,.6,.9,1.2],
               "Scaled overlap  s","Density")
        density = lambda s:exp(-1/s)/s**3 if s>0 else 0
        tail=samples(1,4,80)
        c.curve(tail,density,shade=True)
        c.hint(1,density(1))
        c.curve(samples(0,1,120)[:-1]+tail,density)
        c.point(1/3,density(1/3))
    else:
        raise ValueError("P9 has figures 1 through 16")
    return c.done()


if __name__ == "__main__":
    from xml.etree.ElementTree import fromstring
    for index in range(1,17):
        svg=figure(index)
        root=fromstring(svg)
        assert root.tag=="{http://www.w3.org/2000/svg}svg"
        assert root.attrib["viewBox"]=="0 0 500 300"
        print(index,len(svg.encode("utf-8")))
