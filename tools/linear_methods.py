"""Vector diagrams for linear maps, spectral localization, and iterative methods."""
from math import cos, sin, pi, sqrt, hypot
from figures import LIGHT, TEAL, INK, RUST

CAP = {
    13: "Each pair of arrows is independent, yet the diagonal is the sum of the two axis vectors. A relation among three vectors can involve all three.",
    15: "The xy and xz planes meet along the x-axis. Their sum has dimension 2 + 2 − 1 = 3.",
    17: "On the slice z=2, all points of the line x+y=3 map to (3,2). Moving one step along (−1,1,0) preserves both output coordinates.",
    18: "For a real m by n matrix of rank r, the two spaces on each side are orthogonal complements. A maps the row space bijectively onto the column space.",
    19: "Modulo the horizontal axis S, an entire horizontal line represents one point. Both marked vectors project to 2.",
    20: "The map f sends (4,1) to 3. Pulling the functional back along f gives the same reading of 9 on the original vector.",
    22: "A unit square undergoes a shear, then a scaling by 3 in each direction. The last parallelogram contains nine sheared unit cells.",
    29: "Follow the arrows to apply N. Each row marks the basis vectors killed by that power of N.",
    30: "For T = diag(2,5) the two complementary projectors recover the components of (3,2) in the two primary subspaces.",
    35: "Projecting b = (5,0) onto the column line spanned by (1,2) gives the fitted value (1,2). The residual (4,−2) is perpendicular to that line.",
    53: "The rows (1,1) and (2,5) give Gershgorin disks centered at 1 and 5, with radii 1 and 2. The two eigenvalues 3 ± √6 lie inside.",
    56: "At ε = 1/4 the identity and the shear with rows (1,4) and (0,1) have the same eigenvalue. The outer contour shows how much farther the shear’s pseudospectrum extends in the Euclidean operator norm.",
    65: "Eliminating vertex 2 couples its two neighbors. Starting at the endpoint 1 leaves the existing edge between 2 and 3 and creates no fill.",
    67: "Conjugate gradients for A = diag(2,1) and b = (1,1). The first search line is tangent to the energy ellipse at the first iterate. The second direction leads to the center.",
    68: "For A = diag(1,2) and b = (1,1), GMRES minimizes the distance to the origin along the residual line b − cAb. The foot of the perpendicular occurs at c = 3/5.",
    93: "A down shift on the left moves rows down. The same shift on the right moves columns left. Matching diagonals cancel inside the overlap, leaving at most two independent columns.",
}

MINT = "#DDEEEA"
BLUSH = "#FAE8DF"
SLATE = "#4A697A"


def _arrow(p, start, end, color=INK, width=1.6, head=6):
    """Draw a segment with a two-stroke arrowhead at its terminal point."""
    p.line(start, end, color, width)
    x, y = end
    u, v = x-start[0], y-start[1]
    scale = head / hypot(u, v)
    u, v = u*scale, v*scale
    for side in (-.48, .48):
        p.line((x-u+side*v, y-v-side*u), end, color, width)


def _path(p, points, color=INK, width=1.5):
    for a, b in zip(points, points[1:]):
        p.line(a, b, color, width)


def _dashes(p, a, b, color=SLATE, n=10):
    def at(t):
        return tuple(v + (w-v)*t/n for v, w in zip(a, b))
    for k in range(n):
        p.line(at(k), at(k+.58), color, 1)


def _ellipse(p, x, y, a, b, color=LIGHT, width=1.3):
    _path(p, [(x+a*cos(k*pi/60), y+b*sin(k*pi/60)) for k in range(121)],
          color, width)


def _notes(p, rows, x=353, y=149, spacing=28):
    for k, (s, color) in enumerate(rows):
        p.label((x, y-spacing*k), s, color, 13 if k == 0 else 12)


def paint(plate, chapter):
    p = plate
    if chapter == 13:
        o, x, y, d = (60, 39), (185, 39), (60, 164), (185, 164)
        _dashes(p, x, d)
        _dashes(p, y, d)
        for tip, color in [(x,TEAL), (y,RUST), (d,INK)]:
            _arrow(p, o, tip, color, 2.5, 9)
        p.dot(o, INK, 2)
        p.label((47, 21), "0")
        p.label((185, 19), "(1,0)", TEAL)
        p.label((58, 176), "(0,1)", RUST)
        p.label((186, 176), "(1,1)")
        _notes(p, [("A zero relation", INK), ("x = (1,0)", TEAL),
                   ("y = (0,1)", RUST), ("x + y = (1,1)", INK),
                   ("1 x + 1 y − 1 (x + y) = 0", INK)], x=342, y=158)
    elif chapter == 15:
        # Project the two planes with a common axis, marking its overlap.
        for color, (dx, dy) in ((TEAL, (32, 68)), (RUST, (-32, 40))):
            for t in (-1, -.5, .5, 1):
                p.line((63+t*dx, 106+t*dy), (227+t*dx, 106+t*dy),
                       color, 1.7 if abs(t) == 1 else .55)
            for x in (63, 145, 227):
                p.line((x-dx, 106-dy), (x+dx, 106+dy), color, 1.5)
        _arrow(p, (27, 106), (265, 106), INK, 2.7)
        p.dot((145, 106), INK, 3)
        p.label((275, 102), "x")
        p.label((181, 185), "y", TEAL)
        p.label((106, 156), "z", RUST)
        _notes(p, [("U = xy plane", TEAL), ("W = xz plane", RUST),
                   ("U ∩ W = x-axis", INK), ("U + W = R³", INK)], x=367)
    elif chapter == 17:
        p.label((112, 186), "Inputs at z = 2", INK, 13)
        _arrow(p, (27, 38), (218, 38), SLATE, 1)
        _arrow(p, (60, 14), (60, 168), SLATE, 1)
        p.label((228, 34), "x")
        p.label((48, 158), "y")
        p.line((39,164),(185,18),TEAL,2)
        for k in range(4):
            x, y = 165 - 35*k, 38 + 35*k
            p.dot((x,y),TEAL,3)
            p.label((x+22,y+5),f"({3-k},{k})",TEAL,11)
        _arrow(p,(148,45),(113,80),RUST,2.1)
        p.label((215,145),"T(x,y,z) = (x+y,z)",INK,12)
        _arrow(p,(216,108),(329,108),INK,1.8)
        p.dot((356,108),TEAL,4)
        p.label((391,103),"(3,2)",TEAL,16)
        p.label((366,186),"One output",INK,13)
        p.label((337,36),"The kernel direction disappears.",RUST,12)
    elif chapter == 18:
        for x, name, image, kernel, nullity in [
            (104, "Domain   Rⁿ", "im Aᵀ", "ker A", "n − r"),
            (368, "Codomain   Rᵐ", "im A", "ker Aᵀ", "m − r")]:
            p.label((x, 187), name, INK, 13)
            for y, title, dim, col, fill in [
                (116, image, "r", TEAL, MINT),
                (25, kernel, nullity, RUST, BLUSH)]:
                p.rect(x-79, y, 158, 53, fill)
                p.label((x, y+30), title, col, 14)
                p.label((x, y+10), f"dimension {dim}", INK, 11)
            p.label((x, 91), "orthogonal", SLATE, 11)
        _arrow(p, (189, 142), (283, 142), TEAL, 2)
        p.label((236, 153), "A", TEAL, 14)
        p.label((236, 122), "bijection", INK, 11)
        p.label((236, 51), "A(ker A) = 0", RUST, 10)
    elif chapter == 19:
        p.label((132, 186), "Representatives")
        p.label((372, 186), "Quotient   R² / S")
        p.line((70, 25), (70, 165), LIGHT)
        _arrow(p, (369, 23), (369, 166))
        for k in (-1, 0, 1, 2):
            col = TEAL if k == 2 else INK if k == 0 else SLATE
            y = 68 + 36*k
            p.line((27, y), (239, y), col, 2.4 if k == 2 else 1.1)
            _arrow(p, (252, y), (355, y), col, 1.3)
            p.dot((369, y), col, 3)
            p.label((389, y-4), str(k), col)
        for x, s in ((48, "(−1,2)"), (224, "(7,2)")):
            p.dot((x, 140), RUST)
            p.label((x, 151), s, RUST, 11)
        p.label((131, 47), "S", INK)
        p.label((304, 151), "projection", TEAL, 11)
    elif chapter == 20:
        for x, name, t, val, col, fill in [
            (98, "V = R²", "(4,1)", "3x − 3y", TEAL, MINT),
            (374, "W = R", "3", "3t", RUST, BLUSH)]:
            p.label((x, 184), name, INK, 13)
            for y, s in [(132, t), (65, val)]:
                p.rect(x-70, y-13, 140, 35, fill)
                p.label((x, y), s, col, 14)
            p.label((x, 99), "vector", SLATE, 10)
            _arrow(p, (x, 50), (x, 33), col)
            p.label((x+42, 38), "evaluate", SLATE, 10)
            p.label((x, 19), "value 9", col, 13)
        _arrow(p, (180, 135), (292, 135), TEAL, 2)
        _arrow(p, (292, 70), (180, 70), RUST, 2)
        p.label((236, 150), "f(x,y) = x − y", TEAL, 12)
        p.label((236, 84), "pullback", RUST, 12)
        p.label((236, 48), "φ after f", INK, 12)
    elif chapter == 22:
        for x, count, shear, text, col in [
            (31, 1, 0, "Area 1", INK),
            (134, 1, .5, "Area 1", TEAL),
            (285, 3, .5, "Area 9", RUST)]:
            u, h = 35, 35*count
            y = 110 - h/2
            for i in range(count+1):
                p.line((x+i*u, y), (x+i*u+h*shear, y+h), col, 1.7)
                p.line((x+i*u*shear, y+i*u), (x+h+i*u*shear, y+i*u), col, 1.7)
            p.label((x+h*(1+shear)/2, 24), text, col)
        _arrow(p, (78, 110), (118, 110), INK)
        _arrow(p, (204, 110), (262, 110), INK)
        p.label((98, 124), "shear", SLATE, 11)
        p.label((233, 124), "scale ×3", SLATE, 11)
    elif chapter == 29:
        for j, s in enumerate(("0", "e₁", "e₂", "e₃")):
            x = 119 + 92*j
            if j:
                _arrow(p, (x-17, 177), (x-75, 177), RUST, 1.8)
                p.label((x-46, 187), "N", RUST, 10)
            p.label((x, 172), s, INK, 15)
        for j, title in enumerate(("ker N", "ker N²", "ker N³"), 1):
            y = 155-43*j
            p.label((60, y+6), title, TEAL, 13)
            p.rect(171, y-1, 92*j-12, 31, MINT)
            for k in range(j):
                p.dot((211+k*92, y+14), TEAL, 4)
            p.label((125, y+6), f"dim {j}", SLATE, 11)
        p.label((283, 7), "Each dot marks a basis vector", SLATE, 10)
    elif chapter == 30:
        o, x, y, v = (36, 40), (189, 40), (36, 142), (189, 142)
        _arrow(p, (21, 40), (239, 40), LIGHT)
        _arrow(p, (36, 24), (36, 187), LIGHT)
        _dashes(p, y, v)
        _dashes(p, x, v)
        _arrow(p, o, v, INK, 2.1)
        _arrow(p, o, x, TEAL, 2.6)
        _arrow(p, o, y, RUST, 2.6)
        p.label((189, 154), "v = (3,2)", INK)
        p.label((169, 19), "Pv = (3,0)", TEAL)
        p.label((108, 153), "Qv = (0,2)", RUST)
        _notes(p, [("T = diag(2,5)", INK), ("P = (5I − T)/3", TEAL),
                   ("Q = (T − 2I)/3", RUST), ("P + Q = I", INK), ("PQ = 0", INK)],
               y=161)
    elif chapter == 35:
        # Both coordinate axes use 40 points per unit.
        o, a, b = (49, 44), (89, 124), (249, 44)
        p.line((24, 44), (271, 44), LIGHT)
        p.line((49, 18), (49, 188), LIGHT)
        p.line((35, 16), (119, 184), TEAL, 2.3)
        _arrow(p, o, b, INK, 1.8)
        _arrow(p, a, b, RUST, 2.3)
        _path(p, [(85, 116), (93, 112), (97, 120)], SLATE, 1)
        p.dot(a, TEAL)
        p.label((65, 130), "(1,2)", TEAL)
        p.label((227, 24), "b = (5,0)", INK)
        p.label((193, 98), "r = (4,−2)", RUST)
        p.label((158, 167), "im A", TEAL)
        _notes(p, [("Normal equations", INK), ("Aᵀr = 0", RUST),
                   ("4 + 2(−2) = 0", INK)], x=365, y=130)
    elif chapter == 53:
        # A = [[1,1],[2,5]]. Its roots are 3 ± sqrt(6).
        # A common scale of 40 leaves room for the larger disk and its labels.
        def x(t):
            return 92 + 40*t
        y = 104
        _ellipse(p, x(1), y, 40, 40, TEAL, 1.9)
        _ellipse(p, x(5), y, 80, 80, RUST, 1.9)
        _arrow(p, (29, y), (441, y), SLATE, 1)
        _arrow(p, (x(0), 22), (x(0), 175), SLATE, 1)
        for j in (0,1,2,3,5,7):
            p.line((x(j), y-3), (x(j), y+3), INK)
            offset = {0:-10, 2:9, 3:-10, 7:10}.get(j,0)
            p.label((x(j)+offset, y-18), str(j), INK, 11)
        for j in (-1, 1):
            p.dot((x(3+j*sqrt(6)), y), INK, 3.1)
        p.label((132, 156), "r = 1", TEAL)
        p.label((292, 143), "r = 2", RUST)
        p.label((442, 86), "Re", SLATE, 11)
        p.label((92, 185), "Im", SLATE, 11)
        p.dot((123, 32), INK, 3)
        p.label((165, 28), "eigenvalue", INK, 10)
    elif chapter == 56:
        # For a shear with entry k, the smallest singular value of zI−A
        # is (sqrt(k² + 4|z−1|²) − k)/2. Both disks use the same scale.
        x, y, eps, s = 136, 105, .25, 78
        _ellipse(p, x, y, eps*s, eps*s, TEAL, 2.1)
        r = s*sqrt(eps*eps+4*eps)
        _ellipse(p, x, y, r, r, RUST, 2.1)
        _arrow(p, (25, y), (247, y), SLATE, 1)
        p.line((x-s, y-4), (x-s, y+4), SLATE, 1)
        p.dot((x, y), INK, 3)
        p.label((x, y-13), "1", INK, 10)
        p.label((43, 88), "0", SLATE, 10)
        p.label((240, 88), "Re", SLATE, 10)
        _notes(p, [("ε = 1/4", INK), ("Identity", TEAL),
                   ("radius 1/4", TEAL), ("Shear", RUST),
                   ("radius √17 / 4", RUST)], x=349, y=164, spacing=27)
    elif chapter == 65:
        def vertex(x, y, n):
            p.dot((x, y), INK, 13, False)
            p.label((x, y-4), str(n), INK, 12)
        p.label((103, 176), "Path graph", INK, 12)
        p.line((40, 105), (164, 105), INK, 2)
        for i in range(3):
            vertex(40 + i*62, 105, i+1)
        for y, pair, col, action, result in [
            (150, (1, 3), RUST, "Eliminate 2", "New edge"),
            (60, (2, 3), TEAL, "Eliminate 1", "Existing edge")]:
            _arrow(p, (194, 105), (288, y), col, 1.7)
            p.label((236, y+4 if y>100 else y-9), action, col, 11)
            p.line((324, y), (427, y), col, 2.7)
            vertex(324, y, pair[0])
            vertex(427, y, pair[1])
            p.label((375, y-31), result, col, 12)
    elif chapter == 67:
        # Energy level 2(x−1/2)²+(y−1)² = 1/6 is tangent to y=x.
        x, y, s = 136, 129, 106
        o, a, b = (x-s/2, y-s), (x+s/6, y-s/3), (x, y)
        for r in (.64, sqrt(1/6), .20):
            _ellipse(p, x, y, r*s/sqrt(2), r*s,
                     SLATE if r == sqrt(1/6) else LIGHT, 1.2)
        _dashes(p, a, (228, 168), SLATE, 10)
        _arrow(p, o, a, TEAL, 2.5)
        _arrow(p, a, b, RUST, 2.5)
        for pt, col in [(o, INK), (a, TEAL), (b, RUST)]:
            p.dot(pt, col, 3)
        p.label((65, 17), "x₀", INK, 13)
        p.label((180, 80), "x₁", TEAL, 13)
        p.label((114, 139), "x₂", RUST, 13)
        _notes(p, [("Energy contours", INK), ("x₀ = (0,0)", INK),
                   ("x₁ = (2/3, 2/3)", TEAL), ("x₂ = (1/2, 1)", RUST)],
               x=348, y=149)
    elif chapter == 68:
        # r(c)=(1−c,1−2c), so r(3/5) is perpendicular to (1,2).
        o, a, b = (107, 81), (143, 63), (197, 171)
        _arrow(p, (29, 81), (252, 81), LIGHT, 1)
        _arrow(p, (107, 16), (107, 194), LIGHT, 1)
        p.line((123, 23), (208, 193), TEAL, 2)
        _arrow(p, o, b, SLATE, 1.6)
        _arrow(p, o, a, RUST, 2.5)
        _path(p, [(135, 67), (139, 75), (147, 71)], INK, 1)
        p.dot(o, INK, 2.5)
        p.dot(a, RUST, 3)
        p.dot(b, TEAL, 3)
        p.label((95, 63), "0", INK)
        p.label((214, 162), "b", TEAL, 14)
        p.label((180, 52), "r(3/5)", RUST, 12)
        _notes(p, [("Residual space", INK), ("r(c) = b − cAb", TEAL),
                   ("r(3/5) = (2/5, −1/5)", RUST),
                   ("Ab = (1,2)", TEAL), ("r(3/5) · Ab = 0", INK)],
               x=348, y=158, spacing=26)
    elif chapter == 93:
        # Left multiplication by the subdiagonal shift moves row i to i+1.
        for x, name, rows in [
            (30, "T", ("abcd","eabc","feab","gfea")),
            (300, "ST − TS", (("−b","−c","−d","0"),"000d","000c","000b"))]:
            p.label((x+70,185),name,INK,15)
            for i, row in enumerate(rows):
                for j, entry in enumerate(row):
                    u, v = x + 35*j, 30 + 35*(3-i)
                    color = (TEAL if i == 0 else RUST) if x == 300 and entry != "0" else INK
                    fill = {TEAL: MINT, RUST: BLUSH, INK: "#FFFFFF"}[color]
                    p.rect(u,v,33,33,fill)
                    p.label((u+16.5,v+11),entry,color,15)
        _arrow(p,(185,101),(285,101),INK,1.7)
        p.label((235,119),"Shift",INK,13)
        p.label((235,76),"and subtract",INK,12)
    else:
        raise ValueError(f"No diagram for chapter {chapter}")
