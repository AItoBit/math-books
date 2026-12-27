"""Chapter figures. Draw once in print coordinates and save matching SVGs."""
from figures import Plate, RUST, TEAL, INK, LIGHT, PAPER
from html import escape
from math import cos, sin, pi


class Diagram(Plate):
    def __init__(self, pdf, caption):
        self.c = pdf
        self.svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 472 210" role="img">',
                    f'<title>{escape(caption)}</title>']
        self.rect(0, 0, 472, 210, PAPER)

    def disc(self):
        self.dot((127, 105), TEAL, 85, False)
        self.dot((161, 105), RUST, 51, False)
        self.line((127, 105), (212, 105), RUST)
        for x, name, color in [(127, "0", TEAL), (161, "w", RUST), (212, "R", INK)]:
            self.dot((x, 105), color)
            self.label((x, 85), name, color)
        self.label((344, 138), "A circle about w", TEAL, 15)
        self.label((344, 105), "Outer radius     R", INK, 13)
        self.label((344, 82), "Inner radius     R − |w|", RUST, 13)
        self.label((344, 48), "The two circles touch on one ray.", INK, 11)

    def mean(self):
        self.dot((110, 108), TEAL, 77, False)
        self.line((110, 108), (187, 108), LIGHT)
        self.line((110, 108), (110+77*cos(pi/3), 108+77*sin(pi/3)), RUST)
        for k in range(12):
            t = k*pi/6
            self.dot((110+77*cos(t), 108+77*sin(t)), RUST if k == 2 else TEAL)
        self.dot((110, 108))
        self.label((110, 83), "centre")
        self.label((335, 145), "One test disc", TEAL, 15)
        self.label((335, 114), "Compare the centre value", INK, 13)
        self.label((335, 93), "with the angular average.", INK, 13)
        self.label((335, 51), "The dots show equal angular steps.", RUST, 11)

    def lattice(self):
        def point(x, y):
            return 82 + 77*x + 24*y, 74 + 51*y
        for k in range(-1, 3):
            self.line(point(k, -1), point(k, 2), LIGHT)
            self.line(point(-.7, k), point(2.4, k), LIGHT)
        for a,b in [((0,0),(1,0)), ((0,0),(0,1)), ((1,0),(1,1)), ((0,1),(1,1))]:
            self.line(point(*a), point(*b), TEAL, 2.4)
        self.line(point(.5,.5), point(1.5,1.5), RUST)
        for i in [0,1]:
            self.dot(point(.5+i,.5+i))
        self.label((121, 55), "period 1", TEAL)
        self.label((48, 96), "period 2", TEAL)
        self.label((367, 140), "Same value", RUST, 15)
        self.label((367, 109), "Translate by one copy", INK)
        self.label((367, 90), "of each period.", INK)
        self.label((367, 54), "Keep the closed cell for", TEAL, 11)
        self.label((367, 38), "the compactness argument.", TEAL, 11)

    def cut(self):
        self.dot((118, 105), LIGHT, 76, False)
        self.line((118, 13), (118, 197), LIGHT)
        self.line((118, 105), (216, 105), LIGHT)
        self.line((16, 105), (118, 105), RUST, 3)
        for side, color in [(1, TEAL), (-1, INK)]:
            end = (118-76*cos(.23), 105+side*76*sin(.23))
            self.line((118,105), end, color, 1.5)
            self.dot(end, color)
        self.dot((118,105), RUST, 3.5, False)
        self.label((343, 153), "Above the cut", TEAL, 14)
        self.label((343, 129), "The angle approaches π.", INK)
        self.label((343, 79), "Below the cut", INK, 14)
        self.label((343, 55), "The angle approaches −π.", INK)

    def boundary(self):
        self.dot((116, 105), TEAL, 80, False)
        self.line((116, 105), (196, 105), LIGHT)
        self.dot((116, 105), TEAL)
        self.dot((153, 105), RUST)
        self.line((153, 105), (196,105), RUST, 1.8)
        self.dot((196, 105), RUST)
        self.label((116, 86), "c", TEAL)
        self.label((153, 86), "w", RUST)
        self.label((174, 118), "d", RUST)
        self.label((340, 144), "Recovering a coefficient", TEAL, 14)
        self.label((340, 111), "d = R − |w − c|", RUST, 15)
        self.label((340, 77), "Every denominator on the circle", INK)
        self.label((340, 58), "has modulus at least d.", INK)


# The key is a unique text anchor in the literate chapter.
FIGURES = {
    4: ("Workshop. Suppose ‖f‖", "disc",
        "Centre the smaller disc at the evaluation point. Its radius is the distance to the outer boundary."),
    6: ("Workshop. Suppose functions", "mean",
        "The inequality compares the centre to an integral around the whole circle. A finite sample illustrates the parameter."),
    7: ("Exercise. An entire function", "lattice",
        "The two marked points differ by the sum of the periods. Reducing both coordinates modulo one brings them to the same representative."),
    9: ("Theorem. On the slit plane", "cut",
        "The two approaches to the negative real axis have different limiting arguments. The principal value on the axis uses the upper endpoint."),
    11: ("Theorem. Suppose f is holomorphic", "boundary",
         "The gap d controls the uniform geometric expansion of the Cauchy kernel for a moving evaluation point."),
}


def draw(book, path, item):
    _, method, caption = item
    book.c.saveState()
    book.c.translate(54, book.y - 200)
    plate = Diagram(book.c, caption)
    getattr(plate, method)()
    path.write_text("\n".join(plate.svg + ["</svg>"]) + "\n", encoding="utf-8")
    book.c.restoreState()
    book.y -= 216
