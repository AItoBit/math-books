"""The same vector figures are used by the printed and web editions."""
from math import cos, sin, pi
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

    if module == "Probability":
        line([(25, 117), (425, 117)], GRID)
        for i in range(10):
            x, y = 33 + 38*i, 117 - 92*(0.72**i)
            line([(x, 117), (x, y), (x+24, y), (x+24, 117)], SEA, 1, "#bde3da" if i >= 3 else "#ffffff")
            label(x+8, 131, str(i+1))
        label(32, 16, "Failure probability")
        label(231, 43, "Tail from trial 4", SEA)
        line([(148, 57), (148, 48), (399, 48), (399, 57)], SEA, 1)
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
    _, title, desc = FIGURES[module]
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
