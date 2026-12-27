"""One set of vector coordinates for print, Verso and the reflowable book."""
from html import escape
from math import atan2, cos, sin
import re

NOTES = {
    2: ("A quarter turn", "Follow the blue vector to the orange one. The two legs exchange roles and the old vertical coordinate changes sign."),
    5: ("Two tests for one slope", "The horizontal step stays fixed. The vertical step reverses. Compare each output step with its own input."),
    6: ("An intermediate vertex", "The first edge ends at B and the second starts there. The two copies of the primitive at B cancel."),
    10: ("A distance comparison", "Above the bisector, the distance to i is smaller. On the real axis the two lengths agree."),
    16: ("One angle, four copies", "Four equal turns of a right angle bring the starting direction back to 1. Read the points counterclockwise."),
    18: ("Two sides of the cut", "Approaching the negative ray from above gives angles near π. Below it the angles approach −π."),
    20: ("Where the powers shrink", "Inside the circle each power is shorter than the last for a nonzero ratio. The boundary has norm one."),
    21: ("The direction of travel", "At the rightmost point the radius points right and the velocity points up. A positive circuit uses this orientation."),
    22: ("The pole is off centre", "The circle has radius 2. The point w = 1 lies inside it. Evaluate the numerator at w, one unit from the centre."),
}
NAVY, BLUE, ORANGE, GRID = "#173543", "#3555AB", "#A23C14", "#8AA6AF"
BG = "#F2F7F9"


def geometry(n):
    strokes = []

    def segment(p, q, color=GRID, weight=1, arrow=False):
        strokes.append(("line", (*p, *q), color, weight))
        if arrow:
            a = atan2(q[1]-p[1], q[0]-p[0])
            for t in (a-.45, a+.45):
                segment(q, (q[0]-6*cos(t), q[1]-6*sin(t)), color, weight)

    def disc(x, y, r=3, color=BLUE, solid=True):
        strokes.append(("dot" if solid else "circle", (x, y, r), color, 1.5))

    def text(x, y, s, color=NAVY):
        strokes.append(("text", (x, y, s), color, 10.5))

    o = 115, 72
    if n == 6:
        a, b, d = (32, 99), (104, 35), (202, 88)
        segment(a, b, BLUE, 2, True)
        segment(b, d, ORANGE, 2, True)
        for (x, y), name, dy in [(a, "A", 16), (b, "B", -9), (d, "C", 16)]:
            disc(x, y, color=NAVY)
            text(x, y+dy, name)
        text(60, 53, "A to B", BLUE)
        text(171, 53, "B to C", ORANGE)
        return strokes
    if n == 20:
        disc(*o, 49, "#D7E7FA")
    segment((18, 72), (212, 72), GRID, 1, True)
    segment((115, 135), (115, 9), GRID, 1, True)
    text(219, 86, "Re")
    text(129, 14, "Im")
    if n == 2:
        segment(o, (165, 47), BLUE, 2, True)
        segment(o, (90, 22), ORANGE, 2, True)
        segment((165, 47), (165, 72))
        segment((90, 22), (115, 22))
        text(178, 42, "(x, y)", BLUE)
        text(62, 23, "(−y, x)", ORANGE)
        text(103, 87, "0")
    elif n == 5:
        for pt, label, xy, color in [
                ((175, 72), "t", (184, 67), BLUE), ((115, 26), "it", (101, 28), BLUE),
                ((115, 118), "−it", (99, 123), ORANGE)]:
            segment(o, pt, color, 2, True)
            text(*xy, label, color)
    elif n == 10:
        for h, s, col in [(34, "i", BLUE), (110, "−i", ORANGE)]:
            segment((115, h), (179, 38), col, 1.8)
            disc(115, h, color=col)
            text(101, h+4, s, col)
        disc(179, 38, color=NAVY)
        text(189, 33, "z")
    elif n == 18:
        segment((18, 72), o, ORANGE, 3)
        for y, t in [(59, "π"), (85, "−π")]:
            segment(o, (39, y), BLUE, 1.6, True)
            text(36, y-7 if y < 72 else y+14, t, BLUE)
        text(159, 102, "cut", ORANGE)
        segment((144, 99), (79, 73), ORANGE)
    else:
        disc(*o, 49, BLUE, False)
        if n == 16:
            for x, y, s, dx, dy in [(164, 72, "1", 10, -5), (115, 23, "i", -11, 3),
                                     (66, 72, "−1", -13, -5), (115, 121, "−i", -11, 7)]:
                disc(x, y, color=ORANGE)
                text(x+dx, y+dy, s)
            segment((151, 39), (145, 33), BLUE, 1.6, True)
        elif n == 20:
            disc(115, 47, color=ORANGE)
            text(137, 48, "i / 2", ORANGE)
            disc(164, 72, color=NAVY)
            text(174, 66, "1")
            disc(184, 106, color=ORANGE)
            text(185, 122, "outside", ORANGE)
        elif n == 21:
            segment(o, (164, 72), BLUE, 2, True)
            segment((164, 72), (164, 25), ORANGE, 2, True)
            text(139, 86, "R", BLUE)
            text(181, 32, "iR", ORANGE)
            text(105, 85, "c")
        elif n == 22:
            disc(*o, color=NAVY)
            disc(139.5, 72, color=ORANGE)
            text(105, 88, "0")
            text(142, 60, "w", ORANGE)
            text(177, 69, "2", BLUE)
    return strokes


def print_figure(c, top, n, paragraph, label):
    from reportlab.lib.colors import HexColor
    if c:
        c.saveState()
        c.translate(50, top)
        c.setFillColor(HexColor(BG))
        c.rect(0, -144, 500, 144, stroke=0, fill=1)
        for kind, args, color, size in geometry(n):
            x, y, *values = args
            c.setStrokeColor(HexColor(color))
            c.setFillColor(HexColor(color))
            if kind == "text":
                label(c, x, -y, values[0], "bold", size, color, "center")
            elif kind == "line":
                c.setLineWidth(size)
                c.line(x, -y, values[0], -values[1])
            else:
                c.setLineWidth(size)
                c.circle(x, -y, values[0], stroke=kind == "circle", fill=kind == "dot")
        title, note = NOTES[n]
        label(c, 246, -39, title, "bold", 13, BLUE)
        bottom = paragraph(c, 246, -51, note, "ui", 11.6, 236, 15, NAVY)
        if bottom < -136:
            raise ValueError(f"Figure {n} has a long caption")
        c.restoreState()
    return top - 157


def svg(n):
    parts = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 230 144">',
             f'<title>{escape(NOTES[n][0])}</title>',
             f'<rect width="230" height="144" fill="{BG}"/>']
    for kind, args, color, size in geometry(n):
        x, y, *values = args
        if kind == "text":
            parts.append(f'<text x="{x}" y="{y}" text-anchor="middle" fill="{color}" '
                         f'font-size="{size}" font-family="sans-serif">{escape(values[0])}</text>')
        elif kind == "line":
            parts.append(f'<line x1="{x}" y1="{y}" x2="{values[0]}" y2="{values[1]}" '
                         f'stroke="{color}" stroke-width="{size}"/>')
        else:
            fill = color if kind == "dot" else "none"
            parts.append(f'<circle cx="{x}" cy="{y}" r="{values[0]}" stroke="{color}" '
                         f'stroke-width="{size}" fill="{fill}"/>')
    return "".join(parts) + "</svg>"


def illustrate(out):
    """Add the figures before the reader and EPUB extract the Verso chapters."""
    path = out / "MathBooks/ComplexPlane/index.html"
    html = path.read_text(encoding="utf-8")
    html = re.sub(r'<figure class="plane-figure">.*?</figure>', '', html)
    for n, (heading, caption) in NOTES.items():
        name = f"books/ComplexPlane-{n}.svg"
        (out / name).write_text(svg(n), encoding="utf-8")
        figure = (f'<figure class="plane-figure"><img src="{name}" alt="{escape(heading)}" '
                  f'style="width: 22rem; max-width: 100%"><figcaption>{escape(caption)}</figcaption></figure>')
        pattern = rf'(<h2\b[^>]*>{n}\. [^<]+</h2>\s*<p><a [^>]+>Page \d+</a></p>)'
        html, count = re.subn(pattern, lambda m: m[1]+figure, html)
        if count != 1:
            raise ValueError(f"Expected a single illustration anchor for lesson {n}")
    path.write_text(html, encoding="utf-8")

