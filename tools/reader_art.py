"""Original vector bookplates. Each construction uses the same 400 by 320 drawing area."""

from html import escape
from math import cos, exp, pi, sin, sqrt
from random import Random

# Ink, light ink and foil are shared across the series.
CREAM, FOIL = "#fdf4d7", "#ffd887"
COLORS = ("214d58", "91422d", "233f6b", "396051", "773645",
          "624271", "22625e", "9a5134", "283e54", "536438",
          "285379", "714052", "785531", "27515e", "933f35",
          "3d566d", "374378", "276052", "924234", "674463",
          "80522f", "314f72", "604a70", "286267", "8a3c4a",
          "2a4867", "705334", "254f53", "793946", "614378",
          "81432f", "295768", "3e5b3e", "3f467b")


def illustration(module, research=False, curriculum=False):
    art = []
    rng = Random(module)

    def line(points, color=CREAM, width=1.5, opacity=.84, fill="none"):
        pts = " ".join(f"{x:.1f},{y:.1f}" for x, y in points)
        art.append(f'<polyline points="{pts}" stroke="{color}" stroke-width="{width}" '
                   f'opacity="{opacity}" fill="{fill}"/>')

    def dot(p, r=5, color=FOIL, opacity=1):
        art.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="{color}" opacity="{opacity}"/>')

    def curve(fn, n=96, **kw):
        line((fn(i/n) for i in range(n+1)), **kw)

    def polar(theta, radius, x=200, y=160):
        return x+radius*cos(theta), y+radius*sin(theta)

    def grid(n, transform, accent=True):
        for i in range(-n, n+1):
            t = i/n
            for swap in [False, True]:
                curve(lambda s: transform(t, 2*s-1) if swap else transform(2*s-1, t),
                      36, color=FOIL if i == 0 and accent else CREAM,
                      width=2.8 if i == 0 else 1.3, opacity=1 if i == 0 else .7)

    if module in {"Discrete", "AlgebraicTopology", "LinearOptimization"}:
        n = {"Discrete": 12, "AlgebraicTopology": 9, "LinearOptimization": 8}[module]
        pts = [polar(2*pi*i/n-pi/2, 139) for i in range(n)]
        for i, p in enumerate(pts):
            for j in range(i):
                if module == "Discrete" or (i-j) % n in (1, 3, n-1, n-3):
                    line([p, pts[j]], CREAM, 1.4, .58)
        step = 5 if module == "Discrete" else 3
        line([pts[(step*i) % n] for i in range(n+1)], FOIL, 2.3)
        for i, p in enumerate(pts):
            dot(p, 7 if i % 3 == 0 else 5, FOIL if i % 3 == 0 else CREAM)

    elif module in {"LinearAlgebra", "Operators", "FunctionalAnalysis"}:
        skew = module == "Operators"
        def xyz(i, j, k):
            return 199+95*i-69*j+(18 if skew else 0)*k, 160+39*i+35*j-74*k
        for sign in (-1, 1):
            for edge in range(3):
                for i in range(9):
                    p = (i-4)/4
                    if edge == 0:
                        pair = [xyz(s, p, sign) for s in (-1, 1)]
                    elif edge == 1:
                        pair = [xyz(sign, s, p) for s in (-1, 1)]
                    else:
                        pair = [xyz(p, sign, s) for s in (-1, 1)]
                    line(pair, CREAM, 1.3, .7 if sign == 1 else .36)
        if module == "FunctionalAnalysis":
            for i in range(6):
                curve(lambda t: xyz(cos(2*pi*t), sin(2*pi*t), (i-2)/4), color=FOIL)
        else:
            points = [xyz(-1, -1, -1), xyz(1, -1, -1), xyz(1, 1, -1), xyz(1, 1, 1)]
            if skew:
                points = [xyz(1, -1, 0), xyz(0, 1, 1), xyz(-1, 0, -1)]
            line(points + points[:1], FOIL, 3.1)
            for p in points:
                dot(p, 6)

    elif module in {"RealAnalysis", "Fourier", "StochasticProcesses", "Numerical"}:
        for i in range(11):
            a = (i-5)/5
            w = [rng.gauss(0, 5) for _ in range(120)]
            def wave(t):
                x = 2*pi*t
                if module == "Fourier":
                    y = sum(sin(k*x)/k for k in range(1, 2*i+2, 2))*77 + 62*a
                elif module == "StochasticProcesses":
                    y = sum(w[:int(t*120)]) + 106*t*a
                elif module == "Numerical":
                    y = 110*(2*t-1)**3 + a*58*sin(pi*t)
                else:
                    y = (80+36*a)*sin(1.25*x+.65*a) + 32*sin(2.5*x+a)
                return 22+t*356, 160-y
            curve(wave, 120, color=FOIL if i == 5 else CREAM,
                  opacity=1 if i == 5 else .6, width=3 if i == 5 else 1.5)
            if i == 5:
                for t in (0, .4, .8, 1):
                    dot(wave(t), 5)

    elif module in {"Statistics", "Probability", "Inference"}:
        line([(21, 278), (383, 278)], CREAM)
        for j in range(27):
            x = 26+13*j
            y = 278-224*exp(-((j-13)/6.7)**2)
            line([(x, 278), (x, y)], FOIL if 9 <= j <= 17 else CREAM, 8, .75)
        for i in range(4):
            curve(lambda t: (22+356*t, 278-(250-35*i)*exp(-((t-.5)/(.19+i*.04))**2)),
                  width=2.3, color=FOIL if i == 0 else CREAM)
        if module != "Statistics":
            line([(200, 17), (200, 291)], CREAM, 1.6)
            dot((200, 28), 6)
        if module == "Inference":
            for x in (132, 268):
                line([(x, 70), (x, 289)], FOIL, 2.6)

    elif module in {"StatisticsPractice", "SamplingTechniques", "FiniteProbability"}:
        for j in range(10):
            for i in range(12):
                h = ((i+j*5) % 7 == 0 if module == "SamplingTechniques" else
                     (i+j < 9 if module == "FiniteProbability" else abs(8-j-0.64*i)<1.2))
                dot((46+i*28, 34+j*28), 7.7 if h else 5, FOIL if h else CREAM, .99 if h else .53)
        if module == "StatisticsPractice":
            line([(24, 277), (377, 51)], FOIL, 2.8)

    elif module in {"Calculus", "Manifolds", "SmoothManifolds", "Curves"}:
        def sheet(u, v):
            if module == "Curves":
                return 200+126*cos(pi*u)*(.58+.42*v*v), 160+108*v+32*sin(pi*u)*(.58+.42*v*v)
            if module == "SmoothManifolds":
                h = 70*sin(2*u)*cos(2*v)
            elif module == "Manifolds":
                h = 65*(u*u-v*v)
            else:
                h = 113*exp(-2.2*(u*u+v*v))-37
            return 200+95*u-80*v, 160+39*u+44*v-h
        grid(9, sheet)
        dot(sheet(0, 0), 5.2)

    elif module in {"ComplexAnalysis", "ComplexPlane", "NumericalLinearAlgebra", "CalculusPractice"}:
        def plane(u, v):
            if module == "ComplexPlane":
                return 104+91*exp(u)*cos(1.48*v), 160+52*exp(u)*sin(1.48*v)
            if module == "ComplexAnalysis":
                return 200+138*(u+.23*(u*u-v*v)), 160+97*(v+.46*u*v)
            if module == "CalculusPractice":
                return 200+139*u, 160+99*v-42*sin(pi*u)
            return 200+119*u-47*v, 160+34*u+106*v
        grid(7, plane)
        if module == "NumericalLinearAlgebra":
            curve(lambda t: plane(cos(2*pi*t), sin(2*pi*t)), color=FOIL, width=3)
        dot(plane(0, 0), 5.2)

    elif module in {"AbstractAlgebra", "TopologySeminar", "Physics", "Loops"}:
        n = {"AbstractAlgebra": 10, "TopologySeminar": 5, "Physics": 3, "Loops": 2}[module]
        for j in range(12):
            def orbit(t):
                a = t*2*pi
                r = 99+40*cos(n*a+j*.14)
                return polar(a+j*.06, r)
            curve(orbit, 280, color=FOIL if j in (0, 11) else CREAM, width=2 if j in (0,11) else 1.25)
        dot((200, 160), 6)

    elif module in {"Geometry", "Topology", "NonlinearDynamics", "Equations"}:
        n = 23 if module == "Geometry" else 13
        for i in range(n):
            angle = pi*i/n
            if module == "Geometry":
                curve(lambda t: polar(2*pi*t, 73, *polar(2*angle, 69)),
                      color=FOIL if i % 6 == 0 else CREAM, opacity=.7)
            elif module == "Topology":
                curve(lambda t: polar(2*pi*t, 4*i+58, 110+i*13, 135+35*cos(angle*2)),
                      color=FOIL if i % 6 == 0 else CREAM)
            elif module == "Equations":
                curve(lambda t: polar(2*pi*t, 140*exp(-2.2*t), 200, 160) if i == 0 else
                      polar(2*pi*t+2*angle, 140*exp(-2.2*t)), color=FOIL if i % 4 == 0 else CREAM)
            else:
                curve(lambda t: (200+149*sin(t*2*pi), 160+(95+i*4)*sin(4*pi*t+angle*.6)),
                      color=FOIL if i % 4 == 0 else CREAM)
    elif module in {"Operations", "MeasureIntegration"}:
        for i in range(15):
            x = 47+20*i
            h = 55+156*(.5+.5*cos(i*.4)) if module == "MeasureIntegration" else min(53+21*i, 372-20*i)
            line([(x, 277), (x, 277-h), (x+20, 277-h), (x+20, 277)], CREAM, 1.7)
            if i % 2:
                line([(x+10, 277), (x+10, 277-h)], CREAM, 17, .15)
        line([(33, 277), (363, 277)], FOIL, 2)
        if module == "MeasureIntegration":
            curve(lambda t: (47+300*t, 144-78*cos(6*t)), color=FOIL, width=3)
        else:
            line([(47, 224), (203, 61), (356, 212)], FOIL, 3)
            dot((203, 61), 7)
    elif module == "F15":
        for j in range(12):
            center = polar(j*pi/6, 70)
            curve(lambda t: polar(t*2*pi, 70, *center))
            dot(center, 4)
        curve(lambda t: polar(t*2*pi, 140), color=FOIL, width=3)
    elif module == "F16":
        for j in range(9):
            for k in range(9):
                point = (72+j*32, 288-k*32)
                dot(point, 6 if j == k else 3, FOIL if j == k else CREAM, 1 if j <= k else .4)
            line([(72+j*32, 288), (72+j*32, 32)], opacity=.4)
            line([(72, 32+j*32), (328, 32+j*32)], opacity=.4)
        line([(72, 288), (328, 32)], FOIL, 3)
    elif module in {"F17", "F20"}:
        spans = [(33, 367)]
        for j in range(6):
            y = 35+50*j
            children = []
            for left, right in spans:
                mid = (left+right)/2
                cut = (right-left)/(3 if module == "F17" else 2)
                for a, b in ((left, left+cut), (right-cut, right)):
                    if j < 5:
                        line([(mid, y), ((a+b)/2, y+50)], CREAM, 1.6, .52)
                    children.append((a, b))
                if module == "F17":
                    line([(left, y), (right, y)], FOIL, 6)
                else:
                    dot((mid, y), 8-j, FOIL if left == 33 else CREAM)
            spans = children
    elif module == "F18":
        for j in range(-8, 9):
            curve(lambda t: (42+316*t, 170+13*j-105*(2*t-1)**2*(j/9+.5)))
        for j in range(-4, 5):
            dot((200+39.5*j, 170-52.5*(j/4)**2), 5)
    elif module == "F19":
        for j in range(10):
            for k in range(10):
                x, y = 74+j*28, 34+k*28
                line([(x-9, y), (x+9, y)], FOIL if j >= k else CREAM, 16, .85 if j >= k else .23)
    elif module == "F21":
        for j in range(15):
            y = 160
            points = [(32, y)]
            for k in range(48):
                y = min(290, max(30, y+rng.choice([-12, 12])))
                points.append((39+7*k, y))
            line(points, FOIL if j == 14 else CREAM, 3 if j == 14 else 1.3, 1 if j == 14 else .46)
        dot(points[-1], 6)
    elif module == "F22":
        for j in range(8):
            x, y = 35+19*j, 32+15*j
            line([(x,y), (400-x,y), (400-x,320-y), (x,320-y), (x,y)], FOIL if j%3 == 0 else CREAM, 2)
        dot((200,160), 6)
    elif module == "F23":
        for i in range(17):
            curve(lambda t: (200+144*cos(2*pi*t), 160+(30+i*6)*sin(2*pi*t)),
                  color=FOIL if i%8 == 0 else CREAM)
        dot((56,160), 7)
        dot((344,160), 7)
    elif module in {"F24", "F25", "A12"}:
        rows = {"F24": [1, 4, 7, 3, 1], "F25": [4, 2, 1, 2, 4], "A12": [1, 3, 6, 3, 1]}[module]
        last = []
        for i, n in enumerate(rows):
            points = [(200+(j-(n-1)/2)*min(100, 310/n), 35+62*i) for j in range(n)]
            for k, p in enumerate(last):
                for j, q in enumerate(points):
                    if module != "F25" or j == k//2 or k == j//2:
                        line([p, q], FOIL if k == 0 else CREAM, 1.9)
            for point in points:
                dot(point, 7, FOIL if i%2 == 0 else CREAM)
            last = points
    elif module == "ATG":
        # A triangular network of stations, with its three boundary edges in gold.
        vertices = [polar(2*pi*j/3-pi/2, 164, 200, 185) for j in range(3)]
        for i, a in enumerate(vertices):
            b, c = vertices[i-1], vertices[(i+1) % 3]
            for j in range(1, 10):
                t = j/10
                line([(a[0]+t*(p[0]-a[0]), a[1]+t*(p[1]-a[1])) for p in (b, c)],
                     width=1.6, opacity=.72)
        line(vertices + vertices[:1], FOIL, 3)
        for point in vertices:
            dot(point, 8)
    elif module == "C26Sketches":
        for j in range(13):
            angle = pi*j/13
            curve(lambda t: (200+146*cos(2*pi*t)*cos(angle)-46*sin(2*pi*t)*sin(angle),
                             160+146*cos(2*pi*t)*sin(angle)+46*sin(2*pi*t)*cos(angle)),
                  color=FOIL if j == 10 else CREAM, width=3 if j == 10 else 1.5)
        line([polar(-3*pi/13, r) for r in (-163, 163)], FOIL, 2.5)
        dot((200, 160), 6)
    elif module == "X13LearningTheory":
        # Compare the same six vertices joined as a cycle and as two triangles.
        for radius, color, step in ((143, CREAM, 1), (102, FOIL, 2)):
            points = [polar(pi*i/3-pi/2, radius) for i in range(6)]
            for i, point in enumerate(points):
                line([point, points[i-step]], color, 3)
                dot(point, 8, color)
    elif module == "S1":
        # A hundred chart with four complete tens and two extra counters.
        for row in range(10):
            for col in range(10):
                filled = row * 10 + col < 42
                dot((65 + 30*col, 25 + 30*row), 9 if filled else 6,
                    FOIL if filled else CREAM, 1 if filled else .45)

    elif module.startswith("study-A"):
        # A polygon with two families of diagonals for the algebra editions.
        index = int(module.removeprefix("study-A"))
        size = index + 4
        points = [polar(2*pi*i/size - pi/2, 139) for i in range(size)]
        for i, point in enumerate(points):
            line([point, points[i-1]], width=2)
            line([point, points[(i+2) % size]], color=FOIL, opacity=.55)
            dot(point, 5)

    elif module.startswith("study-T"):
        # Congruence classes of lattice points, with the zero class in foil.
        modulus = int(module.removeprefix("study-T")) + 2
        for row in range(9):
            for col in range(11):
                zero = (row + 2*col) % modulus == 0
                dot((40 + 32*col, 28 + 33*row), 8 if zero else 4,
                    FOIL if zero else CREAM, 1 if zero else .6)

    elif module == "F9":
        # A finite binary tree, with one branch picked out by successive bits.
        def node(depth, i):
            return 16 + 368*(i + .5)/(2**depth), 28 + 53*depth

        for depth in range(1, 6):
            for i in range(2**depth):
                line([node(depth-1, i//2), node(depth, i)], width=1.8)
                dot(node(depth, i), 4, CREAM)
        branch = [node(d, 21 >> (5-d)) for d in range(6)]
        line(branch, FOIL, 4)
        for point in branch:
            dot(point, 7)

    elif module in {"F8", "F8-opening"}:
        # A finite structure with an inner cycle and a matching to an outer cycle.
        n = 9 if module == "F8" else 6
        for radius, step in ((143, 1), (76, 2)):
            points = [polar(2*pi*i/n-pi/2, radius) for i in range(n)]
            for i, point in enumerate(points):
                line([point, points[i-step]], FOIL if step == 2 else CREAM, 2.8)
                if step == 1:
                    line([point, polar(2*pi*i/n-pi/2, 76)], CREAM, 2)
                dot(point, 7, FOIL if step == 2 else CREAM)

    elif curriculum:
        # Vary each plate by its catalogue number, independently of shelf order.
        number = int(module[1:])
        if module.startswith("P"):
            for i in range(9):
                spread = .085 + i*.027
                center = .5 + .12*sin((i+1)*number)
                curve(lambda t: (22+356*t, 284-(250-14*i)*exp(-((t-center)/spread)**2)),
                      color=FOIL if i == 4 else CREAM, width=3 if i == 4 else 1.8)
            line([(22, 284), (378, 284)], FOIL, 2)
        elif module.startswith(("F", "D")):
            n = 9 + number
            points = [polar(2*pi*i/n-pi/2, 144) for i in range(n)]
            for i, point in enumerate(points):
                for step in (1, 3, n//2):
                    line([point, points[i-step]], FOIL if step == 3 else CREAM, 1.8)
                dot(point, 6)
        else:
            for i in range(9):
                curve(lambda t: (200+160*cos(2*pi*t+i*.09),
                                 160+130*sin((2+number%4)*pi*t+i*.17+number)),
                      160, color=FOIL if i == 4 else CREAM, width=3 if i == 4 else 1.3)

    elif research:
        lobes = rng.randint(3, 8)
        for i in range(10):
            curve(lambda t: polar(2*pi*t, 104+37*sin(2*pi*t*lobes+i*.3)),
                  color=FOIL if i == 0 else CREAM)
    else:
        raise ValueError(f"Missing illustration for {module}")
    return "".join(art)


def cover(book, position):
    """Make a standalone, resizable front cover for both HTML and EPUB."""
    title = book["short"]
    research = "target" in book
    badge = escape(book.get("code", book["module"])) if research else f"{position:02}"
    caption = "RESEARCH   /   WORKING DRAFT" if research else f"YEAR {book['year']}   /   SEMESTER {book['semester']}"
    return bookplate(title, badge, caption, position, illustration(book["module"], research))


def curriculum_cover(code, title, caption):
    position = sum((i+1)*ord(c) for i, c in enumerate(code))
    return bookplate(title, code.split("-")[0], caption, position,
                     illustration(code, curriculum=True))


def study_cover(key, title, motif, caption):
    """Match the library bookplates while distinguishing editions by their key."""
    position = sum((i + 1) * ord(c) for i, c in enumerate(key))
    return bookplate(title, "", caption, position, illustration(motif))


def bookplate(title, badge, caption, position, art):
    color = "#" + COLORS[(position-1) % len(COLORS)]
    lines = []
    for word in title.split():
        if not lines or len(lines[-1]) + len(word) >= 19:
            lines.append(word)
        else:
            lines[-1] += " " + word
    size = min(45, 136/len(lines), 740/max(map(len, lines)))
    label = "".join(
        f'<text x="43" y="{464+i*size*1.07:.1f}" font-size="{size:.1f}">{escape(s)}</text>'
        for i,s in enumerate(lines))
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="480" height="672" viewBox="0 0 480 672">
<title>{escape(title)}</title>
<defs><linearGradient id="wash" x1="0" x2="0.85" y1="0" y2="1">
<stop stop-color="#fff" stop-opacity=".07"/><stop offset="1" stop-opacity=".16"/>
</linearGradient></defs>
<rect width="480" height="672" fill="{color}"/>
<rect width="480" height="672" fill="url(#wash)"/>
<g fill="{CREAM}" font-family="Georgia, serif">
<g font-family="Arial, sans-serif" font-weight="bold" letter-spacing="3.1">
<text x="44" y="58" font-size="16">MATH BOOKS</text>
<text x="438" y="58" font-size="19" text-anchor="end" fill="{FOIL}">{badge}</text>
</g>
<path d="M44 79 H436 M44 597 H436" stroke="{CREAM}" opacity=".57"/>
<g transform="translate(40 85)" stroke-linejoin="round" stroke-linecap="round">{art}</g>
<g font-weight="bold">{label}</g>
<text x="44" y="637" font-size="16" letter-spacing="2.8" font-family="Arial, sans-serif">{caption}</text>
</g></svg>'''
