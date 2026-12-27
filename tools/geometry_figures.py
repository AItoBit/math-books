"""Geometry chapter plates. All planar constructions use equal coordinate scales."""

from math import asin, atan2, cos, hypot, pi, sin, sqrt

from figures import INK, LIGHT, RUST, TEAL


CAP = {
    1: "On the directed unit base AB, the two equilateral apices have opposite signed heights. The perpendicular bisector meets each circle at exactly these two points.",
    2: "The line y = 0 crosses AB and AC halfway along each side. The entire segment BC stays below the line because its endpoints both have height −2.",
    3: "Swing the diagonal of the unit square onto the horizontal axis about O. The new endpoint has coordinate √2, although all four original vertices have rational coordinates.",
    4: "Three circles of radius 2 with centers on one line intersect in pairs. Each common chord lies on a different vertical line, so the three radical axes have no common point.",
    5: "The cut AP gives two triangles of height 3. Their bases have lengths 2 and 4, so their areas are 3 and 6. The altitude meets the base at F, one unit from B.",
    6: "Each label k denotes the vertex zᵏ, where z turns the unit radius through 2π/17. The eight filled teal vertices form the first period in §29.",
    7: "Both disk lines pass through P = (1/2, 0) and avoid the vertical diameter. The upper endpoint of the t = 1 arc lies on the excluded boundary.",
    8: "Three dashed edges meet at the hidden vertex of this cube. Counting each edge at both ends gives 3V = 2E. Counting it from its two faces gives 4F = 2E.",
}


def _path(p, points, color=INK, width=1.5):
    for a, b in zip(points, points[1:]):
        p.line(a, b, color, width)


def _arc(p, center, radius, start, stop, color, width=1.2):
    # Short chords keep the PDF and SVG outlines coincident to subpixel accuracy.
    count = max(8, int(radius * abs(stop - start) / 2))
    angles = [start + (stop - start) * i / count for i in range(count + 1)]
    _path(p, [(center[0] + radius*cos(a), center[1] + radius*sin(a))
              for a in angles], color, width)


def _dash(p, a, b, color=INK, width=1):
    count = max(1, round(hypot(b[0]-a[0], b[1]-a[1]) / 7))

    def point(t):
        return tuple(x + t*(y-x) for x, y in zip(a, b))

    for i in range(count):
        p.line(point(i/count), point((i+.58)/count), color, width)


def _label(p, x, y, text, color=INK):
    p.label((x, y), text, color, 11)


def _apices(p):
    x, y, s = 157, 105, 84
    a, b = (x-s/2, y), (x+s/2, y)
    h = sqrt(3)*s/2
    for center in (a, b):
        _arc(p, center, s, 0, 2*pi, "#8AA6B0")
    _dash(p, (x, y-h), (x, y+h))
    _path(p, [(x, y+7), (x+7, y+7), (x+7, y)], INK, 1)
    p.line(a, b, INK, 2)
    for sign, color, name in [(1, TEAL, "C"), (-1, RUST, "D")]:
        apex = (x, y+sign*h)
        _path(p, [a, apex, b], color, 2)
        p.dot(apex, color, 2.8)
        _label(p, x, apex[1] + (10 if sign == 1 else -17), name, color)
    for pt, name, dx in [(a, "A", -13), (b, "B", 13)]:
        p.dot(pt, INK, 2.8)
        _label(p, pt[0]+dx, y-4, name)
    _label(p, x-10, y-16, "M")
    _label(p, 379, 141, "Signed height")
    p.label((379, 106), "C     +√3 / 2", TEAL, 14)
    p.label((379, 77), "D     −√3 / 2", RUST, 14)
    _label(p, 379, 42, "AM = MB = 1/2")


def _pasch(p):
    a, b, c = (198, 177), (90, 33), (342, 33)
    _path(p, [a, b, c, a], INK, 1.8)
    p.line((31, 105), (443, 105), RUST, 1.7)
    _label(p, 410, 115, "y = 0", RUST)
    for v, name, offset in [(a, "A (0, 2)", 12), (b, "B (−3, −2)", -20),
                            (c, "C (4, −2)", -20)]:
        p.dot(v, INK, 3)
        _label(p, v[0], v[1]+offset, name)
    for v, name, shift in [(b, "P", -14), (c, "Q", 14)]:
        mid = ((a[0]+v[0])/2, (a[1]+v[1])/2)
        p.dot(mid, RUST, 3)
        _label(p, mid[0]+shift, mid[1]+9, name, RUST)
    _label(p, 202, 132, "y > 0", TEAL)
    _label(p, 213, 64, "y < 0", TEAL)


def _diagonal(p):
    ox, oy, s = 81, 39, 139
    o, a, b, c = (ox, oy), (ox+s, oy), (ox+s, oy+s), (ox, oy+s)
    tip = (ox+s*sqrt(2), oy)
    p.line((34, oy), (430, oy), INK, 1)
    _path(p, [o, a, b, c, o], TEAL, 1.9)
    p.line(o, b, RUST, 2.1)
    _arc(p, o, s*sqrt(2), 0, pi/4, RUST, 1.3)
    _path(p, [(ox+s-9, oy), (ox+s-9, oy+9), (ox+s, oy+9)], TEAL, 1)
    for pt, name, color in [(o, "O", INK), (a, "1", INK), (tip, "√2", RUST)]:
        p.dot(pt, color, 2.8)
        _label(p, pt[0], oy-19, name, color)
    p.dot(b, INK, 2.8)
    _label(p, b[0], b[1]+11, "(1, 1)")
    _label(p, ox-13, oy+s/2-4, "1", TEAL)
    _label(p, 130, 116, "√2", RUST)
    _label(p, 367, 130, "Diagonal squared")
    p.label((367, 102), "1² + 1² = 2", INK, 15)


def _powers(p):
    x, y, s = 157, 105, 43
    for a in (-1, 0, 1):
        cx = x+a*s
        _arc(p, (cx, y), 2*s, 0, 2*pi, INK, 1)
        p.dot((cx, y), INK, 2.5)
        _label(p, cx + {-1: -13, 0: 9, 1: 10}[a], y-17, str(a).replace("-", "−"))
    for j, (a, b, col, label) in enumerate([
        (-1, 0, TEAL, "x = −1/2"), (-1, 1, RUST, "x = 0"), (0, 1, TEAL, "x = 1/2")
    ]):
        cx = x+s*(a+b)/2
        h = s*sqrt(4-(a-b)**2/4)
        _dash(p, (cx, 8), (cx, 202), col, 1.1)
        p.line((cx, y-h), (cx, y+h), col, 1.7)
        for sign in (-1, 1):
            p.dot((cx, y+sign*h), col, 2.6)
        p.label((380, 121-29*j), label, col, 13)
    _label(p, 380, 154, "Radical axes")


def _cut(p):
    # A=(1,3), B=(0,0), P=(2,0), C=(6,0). F is the altitude foot.
    s = 46

    def pt(x, y):
        return 88+x*s, 39+y*s

    a, b, f, cut, c = pt(1, 3), pt(0, 0), pt(1, 0), pt(2, 0), pt(6, 0)
    _path(p, [b, a, c], INK, 1.8)
    _dash(p, a, f)
    _path(p, [f, (f[0]+8, 39), (f[0]+8, 47), (f[0], 47)], INK, 1)
    p.line(a, cut, RUST, 1.9)
    for left, right, length, color in [(b, cut, "2", TEAL), (cut, c, "4", RUST)]:
        p.line(left, right, color, 2.4)
        left_x, right_x = left[0], right[0]
        mid = (left_x+right_x)/2
        for x in (left_x, right_x):
            p.line((x, 9), (x, 17), color, 1)
        p.line((left_x, 13), (mid-9, 13), color, 1)
        p.line((mid+9, 13), (right_x, 13), color, 1)
        _label(p, mid, 9, length, color)
    for pt0, name, offset in [(a, "A", 10), (b, "B", -14), (cut, "P", -14),
                              (c, "C", -14), (f, "F", -14)]:
        p.dot(pt0, RUST if pt0 == cut else INK, 2.5)
        _label(p, pt0[0], pt0[1]+offset, name)
    _label(p, 121, 93, "3", INK)
    _label(p, 301, 148, "Area of ABP = 3", TEAL)
    _label(p, 301, 127, "Area of APC = 6", RUST)


def _periods(p):
    x, y = 132, 105

    def vertex(k, r):
        angle = 2*pi*k / 17
        return x+r*cos(angle), y+r*sin(angle)

    _arc(p, (x, y), 76, 0, 2*pi, LIGHT)
    _path(p, [vertex(k, 76) for k in range(18)], INK, 1.1)
    indices = {k % 17 for a in (1, 2, 4, 8) for k in (a, -a)}
    for k in range(17):
        color = INK if k == 0 else TEAL if k in indices else RUST
        if k in indices:
            p.line((x, y), vertex(k, 76), "#95C7C2", 1.1)
        p.dot(vertex(k, 76), color, 3, k == 0 or k in indices)
        cx, cy = vertex(k, 92)
        p.label((cx, cy-3.5), str(k), color, 10)
    p.dot((x, y), INK, 1.8)
    _label(p, 348, 155, "Exponents modulo 17")
    p.label((348, 124), "±1, ±2, ±4, ±8", TEAL, 14)
    _label(p, 348, 104, "First period g", TEAL)
    p.label((348, 68), "±3, ±5, ±6, ±7", RUST, 14)
    _label(p, 348, 48, "Complementary sum −1 − g", RUST)


def _disk(p):
    x, y, s = 141, 105, 87
    _arc(p, (x, y), s, 0, 2*pi, "#678A9A", 1.1)
    p.line((x, y-s), (x, y+s), INK, 1.6)
    for t, color in [(0, TEAL), (1, RUST)]:
        # The tangent segments from the circle center to the unit circle
        # are radii of the supporting circle. Only the inner arc is a line.
        center = (x+1.25*s, y+t*s)
        r = s*sqrt(1.25**2+t*t-1)
        angle = atan2(-t, -1.25)
        half = asin(1/hypot(1.25, t))
        _arc(p, center, r, angle-half, angle+half, color, 2)
        for a in (angle-half, angle+half):
            p.dot((center[0]+r*cos(a), center[1]+r*sin(a)), color, 2.8, False)
    p.dot((x, y-s), INK, 2.8, False)
    p.dot((x+s/2, y), INK, 3)
    _label(p, x+s/2-14, y-5, "P")
    _label(p, x-22, y-5, "x = 0")
    _label(p, 338, 162, "Supporting centers")
    p.label((338, 133), "t = 0     (5/4, 0)", TEAL, 13)
    p.label((338, 108), "t = 1     (5/4, 1)", RUST, 13)
    p.dot((283, 58), INK, 3, False)
    _label(p, 356, 54, "Excluded endpoint")


def _cube(p):
    # Oblique projection. The back lower left vertex is hidden.
    front = [(65, 26), (184, 26), (184, 145), (65, 145)]
    back = [(x+59, y+38) for x, y in front]
    for v in (front[0], back[1], back[3]):
        _dash(p, back[0], v, "#647E8F", 1.3)
    _path(p, front+[front[0]], INK, 1.9)
    _path(p, back[1:], INK, 1.9)
    for i in (1, 2, 3):
        p.line(front[i], back[i], INK, 1.9)
    for v in (front[1], front[3], back[2]):
        p.line(front[2], v, TEAL, 2.7)
    for v in front+back:
        p.dot(v, TEAL if v == front[2] else INK, 2.6, v != back[0])
    _label(p, 366, 151, "Vertices, edges, faces")
    p.label((366, 118), "8     12     6", TEAL, 17)
    _label(p, 366, 76, "V − E + F")
    p.label((366, 52), "8 − 12 + 6 = 2", INK, 14)


def paint(plate, n):
    """Paint the requested chapter without writing files or resetting the canvas."""
    drawings = {1: _apices, 2: _pasch, 3: _diagonal, 4: _powers,
                5: _cut, 6: _periods, 7: _disk, 8: _cube}
    drawings[n](plate)
