"""Print and Verso share these sampled curves and exact finite diagrams."""
from math import cos, exp, pi, sin

PANELS = {
    2: ("Averaging a sharp cutoff",
        "In one turn the Dirichlet sum D₃ dips below zero. The average of D₀ through D₃ stays nonnegative. At the center use the continuous value 4 for the average."),
    4: ("Successive rotations",
        "The first twelve positions for steps 1/4 and √2 − 1, starting at zero turns. A repeated dot hides an earlier visit. The picture alone cannot establish a limiting distribution."),
    5: ("A bell and its transform",
        "The graph of exp(−πx²) on the line. In cycles per unit the transform has the same graph. Half a unit from the center its height is exp(−π/4)."),
    9: ("Polar coordinates",
        "The point with coordinates (3, 4) has length 5. Dividing by 5 locates its direction on the unit circle, with cosine 3/5 and sine 4/5."),
    10: ("A right angle in signal space",
         "S is the orthogonal projection of f onto the retained band. Moving from S to another candidate p adds the squared length of that displacement to the squared residual."),
    16: ("Two nested windows",
         "The smaller window keeps indices −1 through 1. The larger one adds four modes. The drawing shows magnitudes, so the energy gained is the sum of the squares of the four rust-colored heights."),
    17: ("Weights in the first four means",
         "A row gives the weights of the indicated mean. A mode contributes once for every partial sum that includes it. Only the constant mode has weight one in every row."),
    18: ("A missing response",
         "The middle plot has responses 1, 1/2, 0 and 1/2. Multiply corresponding magnitudes. Varying the input at bin 2 leaves every output coefficient unchanged."),
    19: ("One turn or five?",
         "The real parts of the two complex tones agree at the four sample times j/4, marked by dots. Their imaginary parts also agree, as the proof using residues shows. The right edge starts the next period."),
    20: ("Amplification of coefficient error",
         "For a fixed noise magnitude the amplification is the reciprocal of the response magnitude. At 1/4 the error is multiplied by four. A zero response is outside the graph."),
}

def panel(n, line, dot, label, colors):
    ink, sea, rust, grid = colors
    def trace(x, y, start, stop, f, dx, dy, color, count=200):
        ts = [start + (stop-start)*j/count for j in range(count+1)]
        line([(x+dx*t, y-dy*f(t)) for t in ts], color, 1.8)
    def axes(left, zero, right, x, top=20, bottom=132):
        line([(left,zero), (right,zero)],grid,1)
        line([(x,top), (x,bottom)],grid,1)
    if n == 2:
        axes(25,106,425,225)
        def kernel(m,t):
            return 1+2*sum(cos(2*pi*j*t) for j in range(1,m+1))
        trace(225,106,-.5,.5,lambda t:kernel(3,t),400,12,rust)
        trace(225,106,-.5,.5,lambda t:sum(kernel(m,t) for m in range(4))/4,400,12,sea)
        label(34,26,"Dirichlet",rust)
        label(34,44,"Four-term average",sea)
        label(239,20,"7",rust)
        label(244,53,"4",sea)
        label(17,140,"−1/2")
        label(408,140,"1/2")
    elif n == 4:
        for x,step,name in [(123,.25,"Rational step"),(327,2**.5-1,"Irrational step")]:
            def pos(t):
                return x+51*cos(2*pi*t),65-51*sin(2*pi*t)
            line([pos(i/128) for i in range(129)],grid)
            for i in range(12):
                dot(*pos(step*i),sea,3.8)
            dot(*pos(0),rust,4)
            label(x+60,69,"0",rust)
            label(x-34,139,name)
    elif n == 5:
        axes(23,117,427,225,10)
        trace(225,117,-2,2,lambda t:exp(-pi*t*t),99,98,sea)
        for i in range(-2,3):
            label(221+99*i,133,str(i))
        label(232,19,"1")
        y=117-98*exp(-pi/4)
        line([(274.5,117),(274.5,y),(355,y)],grid)
        dot(274.5,y,rust)
        label(294,y-7,"exp(−π/4)",rust)
    elif n == 9:
        axes(68,118,378,164,9)
        line([(164,118),(242,118),(242,14),(164,118)],sea,1.9)
        line([(232,118),(232,108),(242,108)],ink,1)
        line([(164+26*cos(i*pi/100),118-26*sin(i*pi/100)) for i in range(101)],grid)
        dot(179.6,97.2,rust)
        dot(242,14,sea)
        for x,y,t in [(197,135,"3"),(250,72,"4"),(192,56,"5"),(254,18,"(3, 4)"),(147,135,"0")]:
            label(x,y,t)
    elif n == 10:
        line([(26,110),(420,110)],grid,2)
        line([(128,110),(128,17),(335,110)],sea,2)
        line([(128,110),(335,110)],rust,3)
        line([(128,97),(141,97),(141,110)],ink,1)
        for x,y,t in [(128,110,"S"),(128,17,"f"),(335,110,"p")]:
            dot(x,y,ink)
            label(x-14,y+3 if y<100 else y+20,t)
        label(55,64,"residual",sea)
        label(199,131,"displacement",rust)
        label(257,61,"total error",sea)
    elif n == 16:
        line([(27,118),(423,118)],grid)
        for k,h in enumerate([20,49,71,94,71,49,20]):
            x=57+56*k
            c=sea if 2<=k<=4 else rust
            line([(x,118),(x,118-h)],c,3)
            dot(x,118-h,c,4)
            label(x-6,136,str(k-3))
        label(39,26,"Added",rust)
        label(325,26,"Retained",sea)
    elif n == 17:
        for i in range(4):
            y=31+29*i
            label(9,y,"N = "+str(i+1))
            for j in range(-3,4):
                x=228+54*j
                weight=max(0,1-abs(j)/(i+1))
                if i==0:
                    label(x-4,10,str(j))
                line([(x-17,y),(x+17,y)],grid,2)
                if weight:
                    line([(x-17,y),(x-17+34*weight,y)],sea,5)
    elif n == 18:
        for i,(name,hs,c) in enumerate([("Input",[2,3,4,1],ink),("Response",[4,2,0,2],rust),("Output",[2,1.5,0,.5],sea)]):
            x=22+150*i
            label(x+21,19,name,c)
            line([(x,114),(x+106,114)],grid)
            for k,h in enumerate(hs):
                a=x+12+27*k
                line([(a,114),(a,114-18*h)],c,3)
                dot(a,114-18*h,c)
                label(a-3,131,str(k))
        label(134,81,"×")
        label(283,81,"=")
    elif n == 19:
        axes(25,76,425,25,24,128)
        for k,col in [(5,rust),(1,sea)]:
            trace(25,76,0,1,lambda t:cos(2*pi*k*t),400,44,col,320)
        for j,t in enumerate(["0","1/4","1/2","3/4"]):
            x=25+100*j
            line([(x,29),(x,123)],grid,.65)
            dot(x,76-44*cos(pi*j/2),ink,4)
            label(x-5,141,t)
        label(112,14,"One turn",sea)
        label(260,14,"Five turns",rust)
    else:
        axes(51,122,410,51,10)
        trace(51,122,.125,1,lambda a:1/a,336,13,sea)
        for a,t in [(.125,"1/8"),(.25,"1/4"),(.5,"1/2"),(1,"1")]:
            x,y=51+336*a,122-13/a
            line([(x,122),(x,y)],grid)
            dot(x,y,rust)
            label(x-7,139,t)
            label(x+7,y-3,str(int(1/a)),rust)
        label(216,26,"Error multiplier",sea)
        label(221,54,"Response magnitude →")


# Brief reminders on continuation pages. Each one opens the chapter's full note.
PAGE_SCOPE = {
    1: "Unit speed and reflected data",
    2: "Finite sums and the sine quotient",
    3: "L² equality almost everywhere",
    4: "One irrational rotation mode",
    5: "Real line, frequency in cycles",
    6: "Euclidean isometries",
    7: "Positive sample count",
    8: "Unit residue classes",
    9: "Complex modulus and phase",
    10: "Normalized circle measure",
    11: "Schwartz functions on the line",
    12: "Averages on finite groups",
    13: "Interior pluck on a string of length π",
    14: "Euclidean space and single modes",
    15: "Positive Gaussian scale",
    16: "Nested L² projections",
    17: "Cesàro convergence in norm",
    18: "Finite abelian convolution",
    19: "Complex tones on a uniform grid",
    20: "Noise in the recovered spectrum",
}
