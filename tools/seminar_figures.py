"""Print and online diagrams for the proof seminar. Coordinates use a bottom-left origin."""

from math import atan2, cos, sin
from figures import Plate, CAPTIONS, RUST, TEAL, INK, LIGHT

NOTES = [
    "The section i goes out and the retraction r comes back. Read the composite from left to right.",
    "Cancel the same return class R on both sides. The outward paths need not be identical as maps.",
    "The arrow 02 goes against the boundary traversal. Subtracting three faces sets the first entry to zero.",
    "Both routes from B to C agree. Evaluating with the cochain at C gives the two pullbacks.",
    "Read each array twice. The unit e disappears. The first array identifies the products and the second reverses the order.",
]


class Diagram(Plate):
    def arrow(self, x, y, u, v, color=TEAL):
        self.line((x, y), (u, v), color, 1.8)
        angle = atan2(v-y, u-x)
        for t in (angle-.46, angle+.46):
            self.line((u, v), (u-8*cos(t), v-8*sin(t)), color, 1.8)

    def chapter1(self):
        for x, name, desc in [(56, "Y", "y"), (236, "X", "i(y)"), (416, "Y", "y")]:
            self.dot((x, 116), TEAL, 31, False)
            self.label((x, 110), name, INK, 18)
            self.label((x, 55), desc, RUST, 15)
        self.arrow(95, 116, 196, 116)
        self.arrow(276, 116, 377, 116)
        self.label((145, 130), "i", TEAL, 16)
        self.label((326, 130), "r", TEAL, 16)
        self.line((56, 44), (56, 30))
        self.line((56, 30), (416, 30))
        self.line((416, 30), (416, 44))
        self.label((236, 164), "A round trip with no displacement", INK, 14)

    def chapter2(self):
        for y, name in [(142, "P"), (62, "Q")]:
            self.label((48, y-5), "x", INK, 17)
            self.label((235, y-5), "y", INK, 17)
            self.label((424, y-5), "x", INK, 17)
            self.arrow(65, y, 217, y)
            self.label((140, y+10), name, TEAL, 15)
            self.arrow(254, y, 406, y, RUST)
            self.label((328, y+10), "R", RUST, 15)
        self.label((235, 21), "Same endpoints, same return class", INK, 12)

    def chapter3(self):
        self.arrow(35, 44, 192, 44)
        self.arrow(193, 50, 116, 172)
        self.arrow(32, 50, 108, 172, RUST)
        for x, y, name in [(21, 33, "0"), (206, 33, "1"), (112, 182, "2")]:
            self.label((x, y), name, INK, 14)
        self.label((112, 23), "+ 01", TEAL, 13)
        self.label((38, 118), "− 02", RUST, 13)
        self.label((183, 118), "+ 12", TEAL, 13)
        self.label((349, 156), "(3, −1, 4)", INK, 18)
        self.arrow(349, 143, 349, 114, RUST)
        self.label((349, 91), "subtract  (3, −3, 3)", RUST, 14)
        self.arrow(349, 79, 349, 53)
        self.label((349, 28), "(0, 2, 1)", TEAL, 18)

    def chapter4(self):
        for x, y, name in [(89, 160, "B"), (296, 160, "A"), (89, 47, "D"),
                           (296, 47, "C"), (423, 47, "G")]:
            self.label((x, y-5), name, INK, 18)
        for y, name in [(160, "dX"), (47, "dY")]:
            self.arrow(107, y, 279, y)
            self.label((193, y+11), name, TEAL, 14)
        for x, name in [(89, "f1"), (296, "f0")]:
            self.arrow(x, 142, x, 66, RUST)
            self.label((x+19, 99), name, RUST, 14)
        self.arrow(314, 47, 404, 47, INK)
        self.label((359, 60), "φ", INK, 15)

    def chapter5(self):
        self.TopologySeminar()


def diagram(canvas, chapter, path):
    key = f"chapter{chapter}"
    CAPTIONS[key] = NOTES[chapter-1]
    Diagram(canvas, key).draw(path)
