"""Vector figures for applications, tensor methods and research projects."""
from math import cos, sin, hypot, pi

from figures import INK, LIGHT, RUST, TEAL


CAP = {
    71: "Values on a unit path. The squared differences across its two edges contribute 4 and 1 to the Laplacian energy.",
    72: "A two-state chain stays with probability 3/4. The equal distribution is stationary and the excess over one half shrinks by a factor of two per step.",
    73: "A Fourier butterfly uses a single product wb twice. The sum and difference branches produce the two outputs.",
    74: "Forward Euler multiplies an eigenmode by 1+z. Strict decay occurs inside the disk. Its boundary gives constant magnitude.",
    76: "One heat step with r = 1/4. The next central value uses three temperatures from the same time level.",
    77: "The two observations and their mean lie on a line of direction (2,1). The orthogonal direction has zero sample variance.",
    79: "A Bloch ball section. The two diagonal populations place the state on the vertical axis. Exchanging them reflects it through the center.",
    80: "The forward pass swaps coordinates and then applies a row. The reverse pass carries a sensitivity of 4 back through the transposed maps in reverse order.",
    84: "The composite is zero. At the middle space every cycle has z = 0 and adding a boundary changes only x, leaving y as the homology coordinate.",
    85: "Orthogonal splitting for the weighted three-coordinate complex. The Hodge Laplacian multiplies the three components by 4, 0 and 9.",
    86: "Barcode of a rank-one arrow between planes. Two bars meet each observation time, but only one crosses from the first to the second.",
    106: "Joining the two cores contracts their common index k. Only the free indices i and j remain in the output.",
    107: "The two slices at nonzero t approach the displayed slices of W. Tensor rank jumps from two to three at the limit.",
    108: "A section of the rank-one surface. At the base point the linearized constraint is horizontal, leaving a quadratic gap after a finite step.",
    114: "A unit path and two equally likely samples. On a signal constant on either side of the bridge, the mean energy is correct but each sample fails the relative test for every tolerance below one.",
    116: "A low-rank adapter adds BAx to the frozen output Wx. Only the update branch must pass through dimension r.",
    117: "Before adding the two attention blocks, convert the first block to the larger score maximum. Divide the summed numerator by the summed mass only once.",
    118: "Quantization with spacing one half. Each input moves to the nearest grid value. The integer codes run from −3 to 3.",
    119: "Each pair of highlighted input tiles updates one output tile. Accumulate over the shared index and apply the final operation before writing the tile.",
    120: "A scalar residual certificate for 3y = 1. The defect gives a positive gap, and the proposed error bound passes the final comparison with equality.",
}

WHITE = "#FFFFFF"
PALE = "#DDEDEB"


def arrow(p, a, b, color=INK, width=1.6):
    dx, dy = b[0]-a[0], b[1]-a[1]
    d = hypot(dx, dy)
    u, v = dx/d, dy/d
    p.line(a, b, color, width)
    for side in (-4, 4):
        p.line((b[0]-8*u-side*v, b[1]-8*v+side*u), b, color, width)


def box(p, x, y, w, text, color=TEAL, size=14, h=32):
    p.rect(x-w/2, y-h/2, w, h, color)
    p.label((x, y-size*.34), text, WHITE, size)


def node(p, x, y, text, color=TEAL, radius=15):
    p.dot((x, y), color, radius)
    p.label((x, y-5), text, WHITE, 15)


def path(p, points, color=INK, width=1.4):
    for a, b in zip(points, points[1:]):
        p.line(a, b, color, width)


def pair_matrix(p, x, y, rows, color=TEAL):
    """Two rows and columns around a given center."""
    for side in (-1, 1):
        a = x+side*28
        path(p, [(a-side*5,y-25),(a,y-25),(a,y+25),(a-side*5,y+25)], color)
    for i, row in enumerate(rows):
        for j, entry in enumerate(row):
            p.label((x-13+26*j, y+7-23*i), str(entry), color, 14)


def paint(plate, chapter):
    p = plate
    if chapter == 71:
        p.label((236,174), "Signal on three vertices", INK, 16)
        for x, delta, term, color in [(151,"1 − 3 = −2","4",TEAL),(321,"3 − 2 = 1","1",RUST)]:
            p.line((x-85,110), (x+85,110), color, 3)
            p.label((x,129),delta,color,14)
            p.label((x,80),"energy  "+term,color,14)
        for x, label in [(66,"1"),(236,"3"),(406,"2")]:
            node(p,x,110,label,INK,18)
        p.label((236,26),"Total energy   4 + 1 = 5",INK,16)

    elif chapter == 72:
        for x, label, sign in [(108,"A",-1),(364,"B",1)]:
            arc = [(x+sign*(31+29*cos(i*pi/24)),112+30*sin(i*pi/24)) for i in range(-18,19)]
            path(p,arc,TEAL,1.8)
            arrow(p,arc[-3],arc[-1],TEAL)
            p.label((x+sign*48,154),"3/4",TEAL,14)
            node(p,x,112,label,INK,23)
        arrow(p,(130,124),(342,124),RUST)
        arrow(p,(342,100),(130,100),RUST)
        p.label((236,135),"1/4",RUST,14)
        p.label((236,78),"1/4",RUST,14)
        p.label((236,31),"Excess at A after one step   (p − 1/2) / 2",INK,15)

    elif chapter == 73:
        p.label((91,180),"Even and odd parts",INK,14)
        p.label((367,180),"Outputs",INK,14)
        for y, t in [(141,"a"),(65,"b")]:
            node(p,52,y,t,INK)
        arrow(p,(67,65),(99,65),TEAL)
        box(p,134,65,68,"× w")
        p.line((67,141),(177,141),INK,1.8)
        p.line((168,65),(177,65),TEAL,1.8)
        for y, color in [(65,TEAL),(141,INK)]:
            p.dot((177,y),color,2.4)
            arrow(p,(177,y),(294,y),color)
            arrow(p,(177,y),(296,206-y+(10 if y==141 else -10)),color)
        p.label((178,39),"wb",TEAL,14)
        for y,op in [(141,"+"),(65,"−")]:
            node(p,310,y,op,RUST)
            arrow(p,(326,y),(358,y))
            p.label((397,y-5),"a "+op+" wb",INK,16)

    elif chapter == 74:
        p.dot((162,106),TEAL,76,False)
        # Fill lightly without losing the boundary in the PDF or SVG.
        p.dot((162,106),PALE,74.5)
        arrow(p,(46,106),(288,106),INK,1)
        arrow(p,(238,18),(238,194),INK,1)
        for x,text in [(86,"−2"),(162,"−1"),(238,"0")]:
            p.dot((x,106),RUST if x==162 else TEAL,3)
            p.label((x + (-13 if x == 86 else 11 if x == 238 else 0),87),text)
        p.label((266,116),"Re z")
        p.label((263,181),"Im z")
        p.label((162,137),"decay",TEAL,14)
        p.label((370,146),"z = hµ",INK,17)
        p.label((370,111),"|1 + z| < 1",TEAL,16)
        p.label((370,73),"Center at −1",RUST,14)
        p.label((370,53),"Radius 1",RUST,14)

    elif chapter == 76:
        p.label((48,161),"next",INK,13)
        p.label((48,47),"now",INK,13)
        for y in (52,166):
            p.line((85,y),(443,y),LIGHT,1.4)
        for x, t, weight in [(116,"1","1/4"),(264,"5","1/2"),(412,"3","1/4")]:
            if x!=264:
                p.dot((x,166),LIGHT,7,False)
            u=(x-264)/148
            arrow(p,(x-15*u,68),(264+18*u,149),TEAL,2)
            p.label(((x+264)/2+(38*u if u else 21),104),weight,TEAL,14)
            node(p,x,52,t,INK)
        node(p,264,166,"3.5",RUST,20)
        p.label((264,14),"1/4 + 5/2 + 3/4 = 7/2",INK,13)

    elif chapter == 77:
        # Equal scales in both coordinate directions.
        def point(x,y):
            return 54+34*x, 28+34*y
        for i in range(1,6):
            p.line(point(i,0),point(i,5),LIGHT,.5)
            p.line(point(0,i),point(6,i),LIGHT,.5)
        arrow(p,point(0,0),point(6.6,0))
        arrow(p,point(0,0),point(0,5.25))
        p.line(point(0,1.5),point(6,4.5),TEAL,2)
        p.line(point(2,5),point(4,1),RUST,1.5)
        for a,b in [(1,2),(5,4)]:
            p.dot(point(a,b),TEAL,5)
            p.label((point(a,b)[0],point(a,b)[1]+12),f"({a}, {b})",INK,13)
        p.dot(point(3,3),INK,4)
        p.label((135,93),"(3, 3)")
        p.label((369,156),"Principal direction",TEAL,14)
        p.label((369,133),"(2, 1)",TEAL,16)
        p.label((369,85),"Zero variance",RUST,14)
        p.label((369,62),"(−1, 2)",RUST,16)

    elif chapter == 79:
        p.dot((138,105),TEAL,77,False)
        ring = [(138+77*cos(i*pi/40),105+18*sin(i*pi/40)) for i in range(81)]
        path(p,ring,LIGHT)
        p.line((61,105),(215,105),LIGHT)
        p.line((138,28),(138,182),INK)
        p.label((138,189),"z = 1")
        p.label((138,10),"z = −1")
        p.dot((138,105),INK,2.4)
        for z, text, color in [(0.4,"diag(0.7, 0.3)",TEAL),(-0.4,"diag(0.3, 0.7)",RUST)]:
            y = 105+77*z
            p.dot((138,y),color,5)
            p.line((146,y),(247,y),color)
            p.label((344,y-5),text+"     z = "+("0.4" if z>0 else "−0.4"),color,15)
        p.label((344,101),"swap",INK,13)
        arrow(p,(278,123),(278,88),INK,1.3)

    elif chapter == 80:
        p.label((236,181),"Forward evaluation",TEAL,15)
        p.label((236,17),"Reverse differentiation",RUST,15)
        for x, value, grad in [(67,"(x, y)","(12, 8)"),(236,"(y, x)","(8, 12)"),(405,"2y + 3x","4")]:
            box(p,x,142,87,value)
            box(p,x,59,87,grad,RUST)
        for x, name in [(151.5,"B"), (320.5,"A")]:
            arrow(p,(x-39,142),(x+39,142),TEAL)
            arrow(p,(x+39,59),(x-39,59),RUST)
            p.label((x,153),name,TEAL,14)
            p.label((x,70),name+"ᵀ",RUST,14)
        p.label((236,96),"B swaps coordinates     A = (2, 3)",INK,13)

    elif chapter == 84:
        p.label((236,177),"Chain maps",INK,16)
        for x, w, text in [(54,58,"t"),(236,120,"(x, y, z)"),(418,58,"z")]:
            box(p,x,126,w,text)
        arrow(p,(85,126),(173,126))
        arrow(p,(298,126),(386,126))
        p.label((129,139),"f")
        p.label((342,139),"g")
        p.label((129,94),"f(t) = (t, 0, 0)",INK,13)
        p.label((342,94),"g(f(t)) = 0",INK,13)
        p.line((39,75),(433,75),LIGHT)
        p.label((130,45),"cycle  (x, y, 0)",TEAL,15)
        arrow(p,(198,50),(272,50),RUST)
        p.label((344,45),"class  y",RUST,15)
        p.label((236,19),"quotient by the x-axis",INK,12)

    elif chapter == 85:
        p.label((236,177),"Orthogonal components of (x, y, z)",INK,16)
        for x, value, title, action, color in [
            (91,"(x, 0, 0)","Boundaries","(4x, 0, 0)",TEAL),
            (236,"(0, y, 0)","Harmonic","(0, 0, 0)",RUST),
            (381,"(0, 0, z)","Coboundaries","(0, 0, 9z)",TEAL)]:
            p.label((x,147),title,color,14)
            box(p,x,118,94,value,color)
            arrow(p,(x,99),(x,64),color)
            p.label((x,43),action,color,15)
        for x in (164,308):
            for y in (114,43):
                p.label((x,y),"+",INK,16)
        p.label((236,13),"After applying the Hodge Laplacian",INK,13)

    elif chapter == 86:
        p.label((236,179),"Intervals for f(x, y) = (x + y, 0)",INK,15)
        for x, t in [(137,"1"),(277,"2"),(417,"3")]:
            p.line((x,35),(x,164),LIGHT)
            p.label((x,16),t,INK,13)
        for y, x, u, label, color in [(144,137,417,"survives",TEAL),
                                        (101,137,277,"dies",RUST),(58,277,417,"born",INK)]:
            p.label((65,y-4),label,color,14)
            p.line((x,y),(u,y),color,3)
            p.dot((x,y),color,5)
            p.dot((u,y),color,5,False)
        arrow(p,(105,35),(444,35),INK,1)

    elif chapter == 106:
        p.label((236,181),"Contract the shared index",INK,16)
        p.line((43,129),(429,129),INK,1.5)
        p.line((133,129),(339,129),RUST,3)
        p.label((236,143),"k = 1, 2",RUST,14)
        for x, text in [(133,"U"),(339,"V")]:
            box(p,x,129,55,text,TEAL,17,42)
        for x in [32,440]:
            p.label((x,125),"i" if x==32 else "j",INK,14)
        arrow(p,(236,114),(236,83),RUST,1.6)
        p.line((43,54),(429,54),INK,1.5)
        box(p,236,54,104,"C = UV",INK,16,40)
        p.label((32,50),"i",INK,14)
        p.label((440,50),"j",INK,14)
        p.label((236,12),"Rows of C     (1, 5)   and   (−1, 2)",INK,13)

    elif chapter == 107:
        p.label((116,174),"T(t) for t ≠ 0",TEAL,16)
        p.label((356,174),"Limit W",RUST,16)
        for x, rows, color in [
            (68,((0,1),(1,"t")),TEAL),(164,((1,"t"),("t","t²")),TEAL),
            (308,((0,1),(1,0)),RUST),(404,((1,0),(0,0)),RUST)]:
            pair_matrix(p,x,109,rows,color)
        arrow(p,(203,109),(269,109),INK,2)
        p.label((236,125),"t to 0",INK,13)
        p.label((116,47),"Rank 2",TEAL,16)
        p.label((356,47),"Rank 3",RUST,16)
        p.label((236,17),"First slice determinant   −1   throughout",INK,13)

    elif chapter == 108:
        origin=(143,52)
        curve=[(143+82*t,52+82*t*t) for t in (i/40 for i in range(-51,52))]
        path(p,curve,TEAL,2.3)
        p.line((24,52),(262,52),RUST,2)
        p.dot(origin,INK,4)
        p.label((143,29),"base point",INK,13)
        p.line((225,52),(225,134),INK,1.4)
        p.dot((225,134),TEAL,4)
        p.label((240,88),"t²",INK,14)
        p.label((225,32),"t = 1",INK,13)
        p.label((361,172),"Matrix section",INK,15)
        pair_matrix(p,361,125,((1,"t"),("t","u")),INK)
        p.label((361,71),"Rank one    u = t²",TEAL,15)
        p.label((361,36),"Tangent    u = 0",RUST,15)

    elif chapter == 114:
        p.label((175,182),"Bridge weight",INK,15)
        p.label((382,182),"Energy",INK,15)
        for y, w, text, color in [(146,1,"(a − b)²",INK),
                                   (91,0,"0",RUST),(36,2,"2(a − b)²",TEAL)]:
            p.line((55,y),(127,y),INK,1.8)
            p.line((223,y),(295,y),INK,1.8)
            if w:
                p.line((127,y),(223,y),color,2*w)
            p.label((175,y+9),str(w),color,14)
            for x in (55,127,223,295):
                node(p,x,y,"a" if x<175 else "b",INK,12)
            p.label((382,y-5),text,color,15)

    elif chapter == 116:
        p.label((217,180),"Frozen layer",INK,15)
        node(p,36,111,"x",INK)
        node(p,364,111,"+",RUST)
        for y,color in [(145,INK),(67,TEAL)]:
            p.line((50,111),(74,y),color,1.7)
            p.line((324,y),(349,111),color,1.7)
        arrow(p,(74,145),(160,145))
        box(p,217,145,111,"W   m × n",INK)
        arrow(p,(272,145),(324,145))
        arrow(p,(74,67),(99,67),TEAL)
        box(p,138,67,78,"A   r × n")
        arrow(p,(178,67),(231,67),TEAL)
        p.label((204,79),"r",TEAL,14)
        box(p,271,67,78,"B   m × r")
        p.line((310,67),(324,67),TEAL,1.7)
        p.label((207,22),"Trainable update   BA",TEAL,15)
        arrow(p,(380,111),(438,111),RUST)
        p.label((410,128),"Wx + BAx",RUST,14)

    elif chapter == 117:
        p.label((97,181),"Local (mass, sum)",INK,14)
        p.label((240,181),"At log 2",INK,14)
        p.label((393,181),"Merge",INK,14)
        for y, m, value, factor, scaled, color in [
            (139,"m = 0","(2, 8)","× 1/2","(1, 4)",TEAL),
            (71,"m = log 2","(1, 10)","× 1","(1, 10)",RUST)]:
            p.label((47,y-4),m,color,13)
            box(p,115,y,68,value,color)
            arrow(p,(151,y),(204,y),color)
            p.label((178,y+9),factor,color,13)
            box(p,240,y,68,scaled,color)
            arrow(p,(276,y),(350,105+(7 if y>105 else -7)),color)
        box(p,391,105,79,"(2, 14)",INK,16)
        p.label((236,17),"Output   14 / 2 = 7",INK,16)

    elif chapter == 118:
        def pos(a):
            return 236+125*a
        p.label((236,178),"Nearest grid point",INK,15)
        p.line((32,68),(440,68),INK)
        for i in range(-3,4):
            x=pos(i/2)
            p.dot((x,68),TEAL,4)
            p.label((x,45),f"{i/2:g}".replace("-","−"),TEAL,14)
        p.label((236,13),"Reconstructed value   =   code / 2",INK,13)
        for a,b in [(-.4,-.5),(.6,.5),(1.1,1),(1.4,1.5)]:
            p.dot((pos(a),136),RUST,4)
            p.label((pos(a),149),str(a).replace("-","−"),RUST,13)
            arrow(p,(pos(a),131),(pos(b),76),RUST)

    elif chapter == 119:
        for x,name in [(38,"A"),(188,"B"),(338,"C")]:
            p.label((x+47,177),name,INK,16)
            for i in range(4):
                for j in range(4):
                    color=LIGHT
                    if name=="A" and i==1:
                        color=RUST if j==2 else TEAL
                    if name=="B" and j==2:
                        color=RUST if i==2 else TEAL
                    if name=="C" and (i,j)==(1,2):
                        color=RUST
                    p.rect(x+24*j,68+24*(3-i),22,22,color)
        p.label((160,108),"×",INK,19)
        arrow(p,(293,114),(327,114),INK,1.8)
        p.label((160,40),"Stream pairs from one row and one column",TEAL,13)
        p.label((386,40),"Keep the accumulator",RUST,13)
        p.label((236,13),"Fuse the final operation, then write once",INK,14)

    elif chapter == 120:
        p.label((236,183),"3y = 1      x = 33/100      B = 1/4",INK,16)
        for x, formula, value in [(115,"B(1 − 3x)","r = 1/400"),(357,"1 − 3B","q = 1/4")]:
            p.label((x,150),formula,INK,14)
            box(p,x,119,124,value)
            arrow(p,(x,101),(236+(41 if x>236 else -41),77),TEAL)
        box(p,236,60,205,"r = (1 − q) × 1/300",INK,15)
        p.label((236,15),"Certified absolute error at most 1/300",RUST,15)
    else:
        raise ValueError(f"No applications figure for chapter {chapter}")
