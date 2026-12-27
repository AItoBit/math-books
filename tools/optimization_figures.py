"""A common vector drawing for print, Verso and the reflowable reader."""
from html import escape
from math import atan2, cos, sin

INK, GREEN, RUST, GRID = "#163445", "#126850", "#AC4824", "#BBD0D5"
CAPTIONS = {
    1: "At (2, 2) the profit line touches the feasible polygon. Moving it up would exclude every feasible point.",
    3: "Two lower and two upper bounds give four comparisons. Read the arrows from a lower bound to an upper bound.",
    10: "The path increases x first and then y. The labels give profit at each stop.",
    11: "The value rises by three, then two, then zero per additional hour. The two breaks occur at h = 2 and h = 5.",
    15: "The latest delivery at five arrives an hour after the earliest departure at four. The window is empty.",
    21: "At price two the objective line coincides with an entire edge. Both endpoints and all rational points between them win.",
    22: "The four cells show optimal shipments. Row sums recover supplies and column sums recover demands.",
    23: "Each arrow gives flow / capacity. The two source arcs are full and the transfer has one unit to spare.",
    25: "The shaded relaxation reaches (4/3, 4/3). The dots are the feasible whole-crate plans.",
}


def figure(n, canvas=None):
    """Use a 500 by 161 coordinate system, measured from the top left."""
    desc = escape(CAPTIONS[n])
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 500 161" role="img">'
           f'<title>{desc}</title><rect width="500" height="161" fill="#F2F7F6"/>']
    c = canvas
    if c:
        from reportlab.lib.colors import HexColor
        c.setFillColor(HexColor("#F2F7F6"))
        c.rect(0, 0, 500, 161, fill=1, stroke=0)

    def line(x, y, a, b, color=INK, width=1.5, arrow=False):
        if c:
            c.setStrokeColor(HexColor(color))
            c.setLineWidth(width)
            c.line(x, 161-y, a, 161-b)
        out.append(f'<path d="M{x} {y}L{a} {b}" stroke="{color}" stroke-width="{width}"/>')
        if arrow:
            for angle in (-.48, .48):
                t = atan2(b-y, a-x)+angle
                line(a, b, a-7*cos(t), b-7*sin(t), color, width)

    def point(x, y, color=GREEN, size=3.6):
        if c:
            c.setFillColor(HexColor(color))
            c.circle(x, 161-y, size, fill=1, stroke=0)
        out.append(f'<circle cx="{x}" cy="{y}" r="{size}" fill="{color}"/>')

    def label(x, y, s, color=INK, size=12):
        if c:
            c.setFont("bold", size)
            c.setFillColor(HexColor(color))
            c.drawCentredString(x, 161-y, str(s))
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
                   f'font-family="sans-serif" text-anchor="middle">{escape(str(s))}</text>')

    if n in (1, 10, 21, 25):
        def xy(i, j):
            return 65+50*i, 132-33*j
        vertices = ([(0, 0), (2, 0), (4/3, 4/3), (0, 2)] if n == 25
                    else [(0, 0), (2, 0), (2, 2), (1, 3), (0, 3)])
        pts = [xy(*v) for v in vertices]
        if c:
            path = c.beginPath()
            path.moveTo(65, 29)
            for x, y in pts[1:]:
                path.lineTo(x, 161-y)
            path.close()
            c.setFillColor(HexColor("#BBE2D6"))
            c.drawPath(path, fill=1, stroke=0)
        out.append('<polygon fill="#BBE2D6" points="' +
                   ' '.join(f"{x},{y}" for x, y in pts) + '"/>')
        for u, v in zip(pts, pts[1:]):
            line(*u, *v, GREEN, 2)
        line(52, 132, 269, 132, arrow=True)
        line(65, 139, 65, 10, arrow=True)
        label(282, 136, "x")
        label(49, 18, "y")
        for i in range(4):
            label(65+50*i, 151, i)
            if i:
                label(48, 136-33*i, i)
        if n == 25:
            for i in range(3):
                for j in range(3-i):
                    point(*xy(i, j))
            point(*xy(4/3, 4/3), RUST, 4.5)
            label(381, 70, "Fractional total = 8/3", RUST)
            label(381, 94, "Best whole total = 2", GREEN)
        elif n == 10:
            for u, v in [(pts[0], pts[1]), (pts[1], pts[2])]:
                line(*u, *v, RUST, 3, True)
            for pt in pts[:3]:
                point(*pt, RUST)
            for i, t in enumerate(["(0, 0)     profit 0", "(2, 0)     profit 6", "(2, 2)     profit 10"]):
                label(377, 57+25*i, t, RUST if i == 2 else INK)
        else:
            if n == 1:
                line(*xy(1, 3.5), *xy(10/3, 0), RUST, 2)
                point(*xy(2, 2), RUST, 5)
                label(380, 67, "3x + 2y = 10", RUST, 15)
                label(380, 92, "One winner at (2, 2)")
            else:
                line(*xy(1, 3), *xy(2, 2), RUST, 4)
                for pt in pts[2:4]:
                    point(*pt, RUST, 4.5)
                label(380, 67, "2x + 2y = 8", RUST, 15)
                label(380, 92, "From (1, 3) to (2, 2)")
    elif n == 3:
        for i, a in enumerate("ab"):
            label(120, 47+76*i, a, GREEN, 16)
            for j in range(2):
                line(137, 42+76*i, 361, 42+76*j, GREEN, 1.4, True)
        for i, a in enumerate("cd"):
            label(380, 47+76*i, a, INK, 16)
        label(55, 85, "Lower")
        label(445, 85, "Upper")
    elif n == 11:
        line(54, 132, 447, 132, arrow=True)
        line(54, 132, 54, 10, arrow=True)
        label(32, 19, "V")
        label(463, 136, "h")
        for x, y in [(2, 6), (5, 12)]:
            line(54+52*x, 132, 54+52*x, 132-8*y, GRID)
            line(54, 132-8*y, 54+52*x, 132-8*y, GRID)
            label(54+52*x, 150, x)
            label(35, 136-8*y, y)
        for (x, y, u, v), t in zip([(54,132,158,84),(158,84,314,36),(314,36,418,36)],
                                    ["3h", "2h + 2", "12"]):
            line(x, y, u, v, GREEN, 2.8)
            point(x, y, RUST)
            label((x+u)/2, (y+v)/2-12, t, GREEN)
    elif n == 15:
        for i in range(8):
            line(68+52*i, 67, 68+52*i, 75)
            label(68+52*i, 92, i)
        line(68, 71, 432, 71)
        line(328, 51, 454, 51, GREEN, 3, True)
        line(276, 111, 46, 111, RUST, 3, True)
        point(328, 51)
        point(276, 111, RUST)
        label(354, 31, "Start at five or later", GREEN)
        label(202, 137, "Start by four", RUST)
    elif n == 22:
        for i, row in enumerate([["", "Shop 1", "Shop 2", "Supply"],
                                 ["Depot 1", 3, 2, 5], ["Depot 2", 0, 4, 4],
                                 ["Demand", 3, 6, 9]]):
            for j, v in enumerate(row):
                label(83+111*j, 30+36*i, v, GREEN if i in (1,2) and j in (1,2) else INK, 13)
        for k in (0, 1):
            line(34, 41+72*k, 465, 41+72*k, GRID)
            line(137+222*k, 8, 137+222*k, 150, GRID)
    elif n == 23:
        for u, v, x, y, t in [(79,76,237,29,"3 / 3"),(79,84,237,131,"2 / 2"),
                               (263,29,421,76,"2 / 2"),(263,131,421,84,"3 / 4"),
                               (250,40,250,120,"1 / 2")]:
            line(u, v, x, y, GREEN, 2, True)
            label((u+x)/2+(28 if u == x else 0), (v+y)/2+(-10 if v+y < 160 else 19 if v+y > 160 else 4), t)
        for x, y, t in [(65,80,"S"),(250,25,"U"),(250,135,"L"),(435,80,"T")]:
            point(x, y, INK, 13)
            label(x, y+4, t, "#FFFFFF")
    return "".join(out) + "</svg>"

