"""The same vector figures are used by the printed and web editions."""
from math import cos, sin, pi, exp
from html import escape

INK, SEA, RUST, GRID = "#153744", "#08736e", "#ae4229", "#c5d8d7"
FIGURES = {
    "Probability": (1, "The tail of a series", "The shaded bars start at trial 4. A tail sum bounds the chance of any failure from that trial onward."),
    "Topology": (4, "Separating two points", "Disjoint open neighborhoods of two points in the plane. The boundary circles are excluded."),
    "Loops": (1, "One turn and two turns", "Both paths end at the same point on the circle. Their lifted angles, measured in turns, have different endpoints."),
    "Equations": (8, "The forward Euler multiplier", "For a = −4 the multiplier is 1 − 4h. Its magnitude stays below one precisely between the two open endpoints."),
    "Curves": (1, "Motion at constant speed", "On a unit circle traversed at unit speed, velocity is tangent and acceleration points toward the center."),
    "Fourier": (1, "Reflection at a fixed end", "An odd extension changes sign across the origin. At the join the two traces have value zero."),
    "Numerical": (1, "Keeping a sign change", "The function x² − 2 is negative at 1 and positive at 1.5. Bisection keeps the left half of the interval from 1 to 2."),
    "Inference": (12, "Residuals at three design points", "For the responses 0, 4 and 2, the fitted line has intercept 2 and slope 1. The residuals −1, 2 and −1 sum to zero and balance about the center."),
    "Operations": (2, "Two scarce resources", "The shaded region contains the feasible production plans. The two capacity lines meet at the unique maximizing plan."),
}


EXTRA = {
    "Inference": (8, "An optimal test for each size budget", "Start with record 11. Then spend the next half unit of size on the two mixed records. The last quarter goes to 00. The successive slopes are 9/4, 3/4 and 1/4."),
    "Probability": (12, "A moving pulse", "Read a column for pointwise convergence. Every row still contains one error of size one. Counting measure gives that single point mass one."),
    "Topology": (9, "Two witnesses in a single fiber", "For the map x ↦ 3x² + 2, the inputs at −1 and 1 map to 5. Restricting the input to the right half gives the same range on this interval."),
    "Loops": (11, "Two winding numbers", "Identify opposite sides of the square. A lift of the same path in the plane crosses two horizontal units and one vertical unit. Its displacement is (2,1)."),
    "Equations": (12, "The sign of the rate", "The left slope field is 3 − 2y and the right field is 2y − 3. Three trajectories in each panel start on opposite sides of the equilibrium or on it."),
    "Curves": (9, "A parameter cell and its image", "The differential sends the unit square to the parallelogram spanned by its columns. Its area is the length of the base times the perpendicular height."),
    "Fourier": (13, "Plucking at one third of the length", "The third sine mode has a node at the plucking point. The height profile has a corner there. Its coefficient at this frequency vanishes."),
    "Numerical": (9, "Keeping a dyadic bracket", "For the square root of two, the first three decisions retain [1, 3/2], [5/4, 3/2] and [11/8, 3/2]. Each endpoint comparison uses integers."),
    "Operations": (11, "An inequality with slack everywhere", "The middle resource line stays above the shaded polygon. The other lines meet at (18/11, 16/11), so they alone determine the upper boundary."),
}


# Shared geometric constructions for the print, web and offline editions.
TOPOLOGY_ART = {
    3: ("Tube", "A common width", "Three rectangles cover the vertical segment over x. Their horizontal intervals have a common open intersection, shown in gold. Its product with the segment stays in the union."),
    5: ("Cylinder", "A basic cylinder", "Rows represent four binary sequences. The two highlighted columns impose the tests x₁ = 1 and x₃ = 0. Only rows A and C pass. Dots stand for unrestricted later coordinates."),
    10: ("Frontier", "A puncture in an interval", "The open set consists of two intervals. Its closure fills the middle point and adds both endpoints. All three of these points are on the boundary."),
    13: ("Frame", "Connected slices around a hole", "Outside the removed rectangle every point can reach the fixed row or column by varying one coordinate. The drawing shows two possible routes in the plane."),
    14: ("Detour", "A choice of middle vertex", "A forbidden point rules out the upper broken line. The lower route avoids it. Moving the middle vertex along the transverse line supplies a continuum of choices."),
    16: ("Fibers", "Forgetting a coordinate", "Projection sends each column to one point. The labels show a measurement that is constant down each fiber, so the bottom row determines the entire measurement."),
    17: ("Scale", "Two scales at a center", "The distance from x to p is below r, and the distance from p to q is below δ, with δ at most r. The larger ball about x contains q.")
}


def drawing(module):
    shapes = []
    def line(points, color=INK, width=1.6, fill="none"):
        shapes.append(("line", points, color, width, fill))

    def dot(x, y, color=RUST, radius=3, fill=None):
        shapes.append(("dot", x, y, color, radius, fill or color))

    def label(x, y, s, color=INK):
        shapes.append(("text", x, y, color, s))

    def arc(x, y, radius):
        line([(x + radius*cos(j*pi/64), y + radius*sin(j*pi/64)) for j in range(129)], SEA)

    if module == "TopologyTube":
        for x1,x2,y1,y2 in [(70,250,10,57),(134,360,46,99),(197,296,88,133)]:
            line([(x1,y1),(x2,y1),(x2,y2),(x1,y2),(x1,y1)], SEA, 1.4, "#eaf6f3")
        line([(197,18),(250,18),(250,125),(197,125),(197,18)],"#c89732",1,"#fae7ad")
        line([(222,18),(222,125)],INK,2.5)
        for y in (18,125):
            dot(222,y,INK)
        label(218,141,"x")
        label(267,26,"first rectangle",SEA)
        label(370,74,"second",SEA)
        label(306,121,"third",SEA)
    elif module == "TopologyCylinder":
        for j in (1,3):
            x=106+j*38
            line([(x-12,5),(x+18,5),(x+18,139),(x-12,139),(x-12,5)],GRID,1,"#edf7f5")
        for r,row in enumerate(["0123456", "1100110", "0010001", "0100101", "0111001"]):
            y=21+r*27
            if r:
                label(62,y,"ABCD"[r-1])
                label(385,y,"pass" if r in (1,3) else "fail",SEA if r in (1,3) else RUST)
            else:
                label(43,y,"Index")
            for j,bit in enumerate(row):
                label(106+j*38,y,bit,SEA if j in (1,3) else INK)
            label(365,y,"…")
    elif module == "TopologyFrontier":
        for j,name in enumerate(["Open set","Closure","Boundary"]):
            y=30+j*42
            label(28,y+4,name)
            line([(115,y),(410,y)],GRID,1)
            if j<2:
                line([(148,y),(378,y)],SEA,3.5)
            for x in (148,263,378):
                dot(x,y,RUST if j==2 else SEA,4.4,"#ffffff" if j==0 else RUST if j==2 else SEA)
    elif module == "TopologyFrame":
        line([(46,8),(404,8),(404,137),(46,137),(46,8)],GRID,1)
        line([(176,40),(278,40),(278,96),(176,96),(176,40)],RUST,1.3,"#f9e7df")
        label(207,72,"A × B",RUST)
        line([(96,8),(96,137)],SEA,1.5)
        line([(46,115),(404,115)],SEA,1.5)
        for x,y,points in [(345,67,[(345,115),(96,115)]),(222,22,[(96,22),(96,115)])]:
            line([(x,y),*points],INK,2.4)
            dot(x,y,INK)
        dot(96,115,SEA,4)
        label(105,107,"base",SEA)
    elif module == "TopologyDetour":
        line([(225,3),(225,141)],GRID,1.3)
        for y,tone in [(16,RUST),(129,SEA)]:
            line([(65,72),(225,y),(385,72)],tone,1.8)
            dot(225,y,tone)
        dot(145,44,RUST,4.5)
        label(82,31,"excluded",RUST)
        label(238,130,"admissible",SEA)
        for x,name in [(65,"a"),(385,"b")]:
            dot(x,72,INK)
            label(x-3,88,name)
    elif module == "TopologyFibers":
        for x,value,color in [(145,"2",SEA),(225,"5",RUST),(305,"3",INK)]:
            line([(x,15),(x,120)],GRID,1.5)
            for y in (16,45,74,122):
                dot(x,y,color,4)
                label(x+12,y+4,value,color)
            line([(x-4,98),(x,104),(x+4,98)],color,1.6)
        label(32,49,"X × Y")
        label(32,126,"X")
        label(356,102,"projection")
    elif module == "TopologyScale":
        for y,start,end,tone,name in [(28,39,399,INK,"2r"),(68,129,309,SEA,"r"),(108,210,350,RUST,"δ")]:
            line([(start,y),(end,y)],tone,2.4)
            for x in [start,end]:
                dot(x,y,tone,3.5,"#ffffff")
            label(10,y+4,name,tone)
        for x,name,y in [(219,"x",28),(280,"p",68),(332,"q",108)]:
            line([(x,16),(x,121)],GRID,1)
            dot(x,y,INK)
            label(x-3,138,name)
    elif module == "ProbabilityPanel":
        label(18, 19, "Stage")
        label(379, 19, "Point")
        for i in range(7):
            label(95+44*i, 19, str(i))
        for n in range(5):
            y = 35+22*n
            label(18, y+4, "n = "+str(n))
            line([(82,y), (374,y)], GRID, .7)
            for i in range(7):
                dot(98+44*i, y, RUST if i == n else SEA, 5 if i == n else 3,
                    RUST if i == n else "#ffffff")
        label(388, 62, "1", RUST)
        dot(380, 58, RUST, 5)
        label(388, 90, "0", SEA)
        dot(380, 86, SEA, 3, "#ffffff")
    elif module == "TopologyPanel":
        line([(44,117), (409,117)], GRID)
        line([(223,130), (223,9)], GRID)
        line([(75,28), (371,28)], RUST, 1)
        line([(223+148*x/80, 103-75*(x/80)**2) for x in range(-80,81)], SEA, 2)
        for x,t in ((75, "−1"),(371,"1")):
            line([(x,28), (x,117)], GRID, .9)
            dot(x,28)
            label(x-5,133,t)
        label(230,19,"5")
        label(230,102,"2")
        dot(223,103,SEA)
        label(416,121,"x")
    elif module == "LoopsPanel":
        def segment(x, y, X, Y):
            line([(x,y),(X,Y)], RUST, 2.2)
            dot(x,y,RUST,2.4)
            dot(X,Y,RUST,2.4)
        line([(40,120),(136,120),(136,24),(40,24),(40,120)],SEA,1.3,"#e1f4ef")
        segment(40,120,136,72)
        segment(40,72,136,24)
        for i in range(3):
            line([(211+96*i,120),(211+96*i,24)], GRID)
        for j in (24,120):
            line([(211,j),(403,j)], GRID)
        segment(211,120,403,24)
        label(45,14,"On the torus")
        label(216,14,"Lift to the plane")
        label(205,137,"(0,0)")
        label(404,20,"(2,1)")
    elif module == "EquationsPanel":
        for x0,a in ((20,-2),(247,2)):
            line([(x0,20),(x0,126),(x0+180,126)],INK,1)
            for j in range(10):
                for i in range(-3,4):
                    x,y = x0+9+18*j,73-15*i
                    dy = -a*15*i*5/155
                    line([(x-5,y-dy),(x+5,y+dy)],GRID,.9)
            for d in (-1,0,1):
                line([(x0+j,73-d*(42 if a<0 else 4)*exp(a*j/155)) for j in range(181)],
                     SEA if d else RUST, 1.8)
            label(x0+4,13,"Attraction" if a<0 else "Repulsion",SEA)
            label(x0+183,77,"1.5",RUST)
            label(x0+171,139,"t")
    elif module == "CurvesPanel":
        line([(34,118),(124,118),(124,28),(34,28),(34,118)], SEA,1.6,"#e1f4ef")
        label(58,135,"Unit cell")
        line([(149,73),(205,73)],INK)
        line([(197,68),(205,73),(197,78)],INK)
        label(164,62,"Dφ")
        line([(232,118),(364,118),(414,32),(282,32),(232,118)],SEA,1.6,"#e1f4ef")
        line([(282,32),(282,118)],RUST,1.1)
        line([(282,108),(292,108),(292,118)],RUST,1)
        label(294,134,"u")
        label(241,70,"v")
        label(290,78,"height",RUST)
    elif module == "FourierPanel":
        line([(36,88),(414,88)],GRID)
        line([(162,16),(162,129)],GRID)
        line([(36,88),(162,24),(414,88)],SEA,2)
        line([(36+378*i/160,88-28*sin(3*pi*i/160)) for i in range(161)],RUST,1.5)
        dot(162,24,SEA)
        dot(162,88)
        label(172,23,"h",SEA)
        label(26,104,"0")
        label(149,141,"π/3")
        label(416,103,"π")
        label(283,20,"Initial profile",SEA)
        label(283,36,"Third sine mode",RUST)
    elif module == "NumericalPanel":
        for n,(a,b,tag) in enumerate([(0,8,"1  to  2"),(0,4,"1  to  3/2"),
                                      (2,4,"5/4  to  3/2"),(3,4,"11/8  to  3/2")]):
            y = 25+n*30
            line([(46,y),(318,y)],GRID)
            label(6,y+4,"n = "+str(n))
            for j in range(9):
                line([(46+34*j,y-4),(46+34*j,y+4)],GRID,.7)
            line([(46+34*a,y),(46+34*b,y)],SEA,3)
            dot(46+34*a,y,SEA)
            dot(46+34*b,y,SEA)
            label(333,y+4,tag)
        pos = 46+272*(2**.5-1)
        line([(pos,7),(pos,128)],RUST,.9)
        label(pos-8,141,"√2",RUST)
    elif module == "OperationsPanel":
        def xy(x,y):
            return 31+85*x,125-27*y
        line([xy(0,4.35),xy(0,0),xy(3.12,0)],INK,1)
        line([xy(0,0),xy(2,0),xy(18/11,16/11),xy(0,2),xy(0,0)],SEA,1,"#e1f4ef")
        line([xy(0,2),xy(3,1)],SEA,1.5)
        line([xy(1,4),xy(2,0)],INK,1.5)
        line([xy(0,4),xy(3,0)],RUST,1.5)
        dot(*xy(18/11,16/11),INK)
        label(17,21,"4")
        label(17,75,"2")
        label(198,140,"2")
        label(283,140,"3")
        label(317,41,"x + 3y = 6",SEA)
        label(317,63,"4x + y = 8")
        label(317,85,"4x + 3y = 12",RUST)
    elif module == "Probability":
        line([(25, 117), (425, 117)], GRID)
        for i in range(10):
            x, y = 33 + 38*i, 117 - 92*(0.72**i)
            line([(x, 117), (x, y), (x+24, y), (x+24, 117)], SEA, 1, "#bde3da" if i >= 3 else "#ffffff")
            label(x+8, 131, str(i+1))
        label(32, 16, "Failure probability")
        label(231, 43, "Tail from trial 4", SEA)
        line([(148, 57), (148, 48), (399, 48), (399, 57)], SEA, 1)
    elif module == "InferencePanel":
        def roc(size, power):
            return 50 + 240*size, 123 - 104*power
        line([roc(0, 1.06), roc(0, 0), roc(1.05, 0)], INK, 1)
        knots = [(0, 0), (.25, 9/16), (.75, 15/16), (1, 1)]
        for a, b in knots[1:]:
            line([roc(0, b), roc(a, b), roc(a, 0)], GRID, .9)
            label(roc(a, 0)[0]-7, 139, { .25: "1/4", .75: "3/4", 1: "1" }[a])
        line([roc(*k) for k in knots], SEA, 2.4)
        for k in knots:
            dot(*roc(*k), RUST, 3)
        label(34, 138, "0")
        label(9, 68, "9/16")
        label(8, 30, "15/16")
        label(32, 17, "1")
        label(52, 11, "Power", SEA)
        label(310, 127, "Size", SEA)
        label(316, 29, "Reject in order")
        for i, t in enumerate(["1.   Two defects", "2.   One defect", "3.   No defects"]):
            label(316, 50+21*i, t, RUST)
    elif module == "Inference":
        line([(44, 8), (44, 126), (420, 126)], GRID)
        line([(54, 106.32), (399, 39.88)], SEA, 2.3)
        for x, y, d, tag in [(92, 99, 26, "−1"), (227, 73, -52, "2"), (362, 47, 26, "−1")]:
            line([(x, y), (x, y+d)], RUST, 1.8)
            dot(x, y, SEA, 3.5, "#ffffff")
            dot(x, y+d, RUST, 4)
            label(x+9, y+d/2+4, tag, RUST)
        label(84, 141, "−1")
        label(223, 141, "0")
        label(359, 141, "1")
        label(53, 18, "Response")
        label(283, 42, "Fitted line", SEA)
    elif module == "Topology":
        for x, name, point in [(139, "U", "x"), (305, "V", "y")]:
            arc(x, 73, 55)
            dot(x, 73)
            label(x+9, 76, point)
            label(x-7, 45, name, SEA)
    elif module == "Loops":
        line([(78, 13), (78, 117), (390, 117)], GRID)
        for n in (1, 2):
            line([(78, 117-48*n), (368, 117-48*n)], GRID, 0.6)
            line([(78,117), (368,117-48*n)], SEA if n == 1 else RUST, 2.4)
            dot(368,117-48*n, SEA if n == 1 else RUST)
            label(57,121-48*n,str(n))
        label(63,132,"0")
        label(345,132,"time 1")
        label(103,21,"Lifted angle")
    elif module == "Equations":
        for y in (22, 68, 114):
            line([(46,y),(414,y)],GRID)
        line([(66,10),(66,124)], GRID)
        line([(66,22),(366,114)], SEA, 2.5)
        line([(366,114),(408,127)], RUST, 2.5)
        for x,y in [(66,22),(366,114)]:
            dot(x,y,SEA,3.8,"#ffffff")
        label(45,26,"1")
        label(41,118,"−1")
        label(56,138,"0")
        label(350,138,"1/2")
        label(206,84,"1/4")
        label(408,61,"h")
        label(269,35,"|1 − 4h| < 1",SEA)
    elif module == "Curves":
        arc(154,75,55)
        line([(209,75),(209,20)],SEA,2.4)
        line([(203,29),(209,20),(215,29)],SEA)
        line([(209,75),(154,75)],RUST,2.4)
        line([(164,69),(154,75),(164,81)],RUST)
        line([(199,75),(199,65),(209,65)],INK,0.8)
        dot(209,75,INK)
        label(224,26,"velocity",SEA)
        label(135,96,"acceleration",RUST)
        label(222,79,"position")
    elif module == "Fourier":
        line([(33,72),(407,72)],GRID)
        line([(220,10),(220,133)],GRID)
        for k in (-1,1):
            line([(220+k*i*1.7,72-k*47*sin(i*pi/100)) for i in range(101)],SEA if k==1 else RUST,2.3)
        dot(220,72,INK)
        label(81,50,"reflected",RUST)
        label(301,103,"original",SEA)
        label(232,87,"0")
    elif module == "Numerical":
        line([(36,80),(417,80)],GRID)
        line([(55,80),(235,80)],SEA,4)
        line([(55+3.6*i,80-30*((1+i/100)**2-2)) for i in range(101)],INK,2)
        for x,y,t in [(55,110,"1"),(235,72.5,"1.5"),(415,20,"2")]:
            line([(x,y),(x,80)],GRID)
            dot(x,y)
            label(x-6,130 if x==55 else 99,t)
        label(72,39,"Retained interval",SEA)
    else:
        def xy(x,y):
            return 65+37*x,120-13*y
        line([xy(0,0),xy(4,0),xy(3,2),xy(0,3.5),xy(0,0)], SEA,1,"#bde3da")
        line([xy(0,8.5),xy(0,0),xy(7.5,0)],INK,1)
        line([xy(0,8),xy(4,0)],SEA,1.8)
        line([xy(0,3.5),xy(7,0)],RUST,1.8)
        dot(*xy(3,2))
        label(184,85,"(3, 2)")
        label(222,24,"2x + y = 8",SEA)
        label(222,42,"x + 2y = 7",RUST)
        label(346,124,"x")
        label(49,16,"y")
        label(54,133,"0")
    return shapes


def svg(module):
    custom = {f"Topology{key}": (title, desc) for key, title, desc in TOPOLOGY_ART.values()}
    if module in custom:
        title, desc = custom[module]
    else:
        _, title, desc = (EXTRA if module.endswith("Panel") else FIGURES)[module.removesuffix("Panel")]
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 450 146" role="img">',
           f'<title>{escape(title)}</title><desc>{escape(desc)}</desc>',
           '<rect width="450" height="146" fill="#ffffff"/>']
    for kind, *args in drawing(module):
        if kind == "text":
            x,y,c,t = args
            out.append(f'<text x="{x}" y="{y}" fill="{c}" font-family="sans-serif" font-size="11">{escape(t)}</text>')
        elif kind == "line":
            pts,c,w,fill = args
            coords = " ".join(f"{x:.2f},{y:.2f}" for x,y in pts)
            out.append(f'<polyline points="{coords}" stroke="{c}" fill="{fill}" stroke-width="{w}"/>')
        else:
            x,y,c,r,fill = args
            out.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{fill}" stroke="{c}" stroke-width="1.5"/>')
    return "\n".join(out+["</svg>"])
