"""Vector illustrations for the six course openings. Coordinates are in PDF points."""
from math import atan2, cos, sin
from reportlab.lib.colors import HexColor


def diagram(c, name, accent):
    ink, alt, grid = "#163445", "#C45228", "#C8DADE"
    c.setLineCap(1)
    c.setLineJoin(1)

    def line(p, q, color=ink, w=1.6, arrow=False):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(w)
        c.line(*p, *q)
        if arrow:
            a = atan2(q[1]-p[1], q[0]-p[0])
            for b in (a-.42, a+.42):
                c.line(*q, q[0]-10*cos(b), q[1]-10*sin(b))

    def text(x, y, s, color=ink, size=13):
        c.setFillColor(HexColor(color))
        c.setFont("bold", size)
        c.drawCentredString(x, y, s)

    def point(p, color=ink, size=4):
        c.setFillColor(HexColor(color))
        c.circle(*p, size, fill=1, stroke=0)

    def polygon(pts, fill):
        p = c.beginPath()
        p.moveTo(*pts[0])
        for v in pts[1:]:
            p.lineTo(*v)
        p.close()
        c.setFillColor(HexColor(fill))
        c.drawPath(p, stroke=0, fill=1)

    if name == "Manifolds":
        apex = (235, 58)
        rim = [(64, 105), (95, 209), (213, 254), (337, 236), (436, 133)]
        for i, (p, q) in enumerate(zip(rim, rim[1:])):
            polygon([apex, p, q], ["#B9DDDB", "#D5EAE7"][i % 2])
            line(p, q, accent, 2.7, True)
            text(*[(54, 159), (146, 242), (280, 260), (406, 195)][i], f"edge {i+1}", accent, 11)
        for p in rim[1:-1]:
            for offset, color in [(3, alt), (-3, ink)]:
                x, y = p
                a = (apex[0] + offset + .1*(x-apex[0]), apex[1] + .1*(y-apex[1]))
                b = (x + offset - .1*(x-apex[0]), y - .1*(y-apex[1]))
                line(*( (a,b) if offset < 0 else (b,a) ), color, 1.4, True)
        line(apex, rim[0], accent, 2.7, True)
        line(rim[-1], apex, accent, 2.7, True)
        for p in rim + [apex]:
            point(p)
        text(235, 31, "apex")
        return "A fan of four triangles. Follow the arrows along any shared edge to see why it disappears from the sum of the boundaries."
    if name == "AbstractAlgebra":
        for i, y in enumerate((220, 155, 90)):
            col = accent if i == 1 else ink
            c.setFillColor(HexColor("#ECDCEA" if i == 1 else "#E1EBED"))
            c.ellipse(70, y-25, 247, y+25, stroke=0, fill=1)
            for j, x in enumerate((94, 135, 177, 219)):
                text(x, y-5, str(i+3*j), col, 17)
            line((258, y), (366, y), col, 1.8, True)
            text(395, y-5, str(i), col, 17)
        text(159, 271, "Hours on a twelve-hour clock")
        text(392, 271, "Remainder modulo 3")
        return ("Which hours look the same on a three-hour dial? The four readings in the "
                "middle row differ by multiples of three. Follow them into the quotient in Lessons 4–6.")
    if name == "FiniteProbability":
        root = (57, 155)
        for y, event in [(229, "A"), (81, "A fails")]:
            p = (208, y)
            line(root, p, accent, 2.2)
            text(116, y-4, event, accent)
            for j, dy in enumerate([36, -36]):
                q = (369, y+dy)
                line(p, q, alt if not j else ink, 2)
                point(q, alt if not j else ink)
                text(417, y+dy-5, "B" if not j else "B fails", alt if not j else ink)
            point(p)
        point(root)
        text(57, 130, "Start")
        return "Counting a second event. The two orange endpoints split B according to whether A occurred. The branches indicate which events occurred."
    if name == "ComplexPlane":
        center = (250, 155)
        c.setLineWidth(1)
        c.setStrokeColor(HexColor(grid))
        c.circle(*center, 103)
        line((70, 155), (433, 155), ink, 1.2, True)
        line((250, 24), (250, 286), ink, 1.2, True)
        text(452, 150, "Re")
        text(275, 278, "Im")
        for p, q, s, col in [((353,155),(365,133),"1",accent), ((250,258),(233,255),"i",alt),
                             ((147,155),(132,134),"−1",accent), ((250,52),(228,47),"−i",alt)]:
            line(center, p, col, 2.8, True)
            point(p, col, 3)
            text(*q, s, col, 16)
        line((250,177), (272,177))
        line((272,177), (272,155))
        return "A quarter turn. Start on the positive real axis and follow the four unit directions in counterclockwise order."
    if name == "NumericalLinearAlgebra":
        o, b, p = (83, 55), (418, 55), (203.6, 215.8)
        line(o, (245, 271), grid, 1.8)
        line(o, b, ink, 2.6, True)
        line(o, p, accent, 3, True)
        line(p, b, alt, 2, True)
        a, t, d = (194.6, 203.8), (206.6, 194.8), (215.6, 206.8)
        line(a, t)
        line(t, d)
        text(146, 169, "3u", accent, 16)
        text(347, 160, "residual", alt)
        text(418, 29, "b = (5, 0)")
        text(83, 29, "0")
        text(301, 241, "(9/5, 12/5)", accent)
        return "Projection onto the line through u = (3/5, 4/5). The residual from the projection to b is perpendicular to u."
    if name != "LinearOptimization":
        raise KeyError(name)
    def xy(x, y):
        return 121+56*x, 40+56*y
    for i in range(5):
        line(xy(i, 0), xy(i, 4), grid, .7)
        line(xy(0, i), xy(4, i), grid, .7)
        text(*xy(i, -.35), str(i))
        if i:
            text(*xy(-.32, i-.07), str(i))
    poly = [xy(*v) for v in [(0, 0), (2, 0), (2, 2), (1, 3), (0, 3)]]
    polygon(poly, "#C2E5D7")
    for p, q in zip(poly, poly[1:]):
        line(p, q, accent, 2.4)
    line(xy(0, 0), xy(4.4, 0), ink, 1.5, True)
    line(xy(0, 0), xy(0, 4.35), ink, 1.5, True)
    line(xy(.65, 4.025), xy(10/3, 0), alt, 2)
    point(xy(2, 2), alt, 5)
    text(*xy(2.62, 2.08), "(2, 2)", alt)
    text(*xy(2.63, 3.42), "3x + 2y = 10", alt)
    text(*xy(.91, .88), "feasible", accent)
    text(*xy(4.65, -.04), "x")
    text(*xy(-.28, 4.3), "y")
    return "An objective line meets a feasible polygon. The shaded region satisfies x + y ≤ 4, x ≤ 2 and y ≤ 3 in the nonnegative quadrant."
