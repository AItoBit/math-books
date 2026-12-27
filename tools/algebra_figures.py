"""Shared geometries for the print, web and EPUB editions of Abstract Algebra."""
from pathlib import Path
from figures import Plate, CAPTIONS, RUST, TEAL, INK, LIGHT

ART = Path(__file__).resolve().parents[1] / "Year 2/Semester 1/algebra"
FIGURES = {
    2: "Changing the order of the swaps changes the destination of position 1.",
    5: "Read a row in reverse to find all four hours that give the same reading.",
    7: "Transport from position 1 to position 2, fix it, then return to position 1.",
    9: "Among the hours 0 to 14 only 14 satisfies both residue tests.",
    12: "Conjugation fixes the horizontal axis and exchanges the two marked points.",
    13: "Project along the line of slope −1. The residual is the vector from (5, 0) to (2, 3).",
    14: "At each middle space, the incoming image equals the outgoing kernel.",
    15: "The reflection x ↦ 6 − x interchanges 1 and 5 and fixes 3.",
    17: "The unit shear moves the top edge of the square while fixing the base.",
    18: "Two quarter turns send (1, 0) to (−1, 0). The middle point is (0, 1).",
}


def draw(canvas, chapter):
    key = f"AbstractAlgebra-{chapter}"
    CAPTIONS[key] = FIGURES[chapter]
    p = Plate(canvas, key)

    def arrow(x, y, end, color=TEAL):
        p.line((x, y), (end, y), color, 2)
        for t in (4, -4):
            p.line((end-8, y+t), (end, y), color, 2)

    def axes(x, y, left, bottom, right, top):
        p.line((left, y), (right, y), LIGHT, 1.6)
        p.line((x, bottom), (x, top), LIGHT, 1.6)

    if chapter == 2:
        for i, (moves, row) in enumerate([(("swap 2 and 3", "swap 1 and 2"), "112"),
                                         (("swap 1 and 2", "swap 2 and 3"), "123")]):
            y, color = 140-92*i, (TEAL, RUST)[i]
            for j, s in enumerate(row):
                p.label((56+180*j, y-6), s, color, 20)
            for j, m in enumerate(moves):
                arrow(78+180*j, y, 214+180*j, color)
                p.label((146+180*j, y+13), m)
    elif chapter == 5:
        p.label((151, 177), "Twelve-hour dial")
        p.label((385, 177), "Remainder")
        for i in range(3):
            y, color = 140-50*i, (INK, RUST, INK)[i]
            for j in range(4):
                p.label((61+60*j, y-5), str(3*j+i), color, 17)
            arrow(275, y, 350, color)
            p.label((385, y-5), str(i), color, 17)
    elif chapter == 7:
        for i, values in enumerate(["123", "213", "231", "132"]):
            x = 56+120*i
            for j, item in enumerate(values):
                p.label((x, 130-45*j), item, RUST if j == 0 else INK, 17)
            if i:
                p.label((x-60, 169), ("left", "outer", "left")[i-1])
                arrow(x-92, 136, x-28, RUST)
                for j in (1, 2):
                    arrow(x-92, 136-45*j, x-28, LIGHT)
    elif chapter == 9:
        for i in range(15):
            x = 95+24*i
            p.label((x, 159), str(i), RUST if i == 14 else INK, 13)
            for j, m in enumerate((3, 5)):
                chosen = i % m == m-1
                p.dot((x, 113-50*j), (TEAL, RUST)[j] if chosen else LIGHT, 5, chosen)
        for j, label in enumerate(("2 mod 3", "4 mod 5")):
            p.label((47, 109-50*j), label, (TEAL, RUST)[j])
    elif chapter == 12:
        axes(176, 105, 50, 16, 422, 194)
        p.line((210, 37), (210, 173), RUST, 1.6)
        for j in (-2, 0, 2):
            y = 105+34*j
            p.dot((210, y), TEAL if not j else RUST)
            p.label((257, y+7), f"(1, {j})")
        p.label((359, 85), "Fixed line", TEAL)
    elif chapter == 13:
        axes(113, 43, 62, 18, 409, 186)
        a, b, d = (113, 43), (323, 43), (197, 169)
        p.line(a, b, TEAL, 3)
        p.line(b, d, RUST, 3)
        p.line(a, d, INK, 2)
        for pt, label in [(a, "(0, 0)"), (b, "(5, 0)"), (d, "(2, 3)")]:
            p.dot(pt, INK)
            p.label((pt[0], pt[1]+13 if pt == d else pt[1]-20), label)
        p.label((305, 110), "(−3, 3)", RUST)
    elif chapter == 14:
        for i in range(4):
            x = 44+128*i
            p.label((x, 130), "Q²", INK, 16)
            if i < 3:
                arrow(x+19, 135, x+109, [TEAL, RUST, TEAL][i])
                p.label((x+64, 151), "PQP"[i], INK, 15)
        p.label((172, 80), "im P = ker Q", TEAL, 14)
        p.label((300, 80), "im Q = ker P", RUST, 14)
        p.label((236, 39), "Each space is the rational plane.")
    elif chapter == 15:
        p.line((44, 80), (428, 80), INK)
        for i in range(7):
            x = 44 + 64*i
            p.dot((x, 80), RUST if i == 3 else TEAL)
            p.label((x, 52), str(i))
        p.line((108, 87), (108, 134), TEAL)
        p.line((364, 87), (364, 134), TEAL)
        arrow(108, 134, 364)
        p.label((236, 153), "6 − 1 = 5")
        p.label((236, 24), "Fixed centre", RUST)
    elif chapter == 17:
        for k, color in [(0, TEAL), (1, RUST)]:
            v = [(114, 38), (238, 38), (238+124*k, 162), (114+124*k, 162), (114, 38)]
            for a, b in zip(v, v[1:]):
                p.line(a, b, color, 2.4)
        for x, t in zip((114, 238, 362), ("(0, 1)", "(1, 1)", "(2, 1)")):
            p.label((x, 176), t)
        p.label((176, 14), "Fixed edge")
    elif chapter == 18:
        axes(236, 63, 81, 23, 391, 186)
        for i, (x, y, label) in enumerate([(318, 63, "(1, 0)"), (236, 145, "(0, 1)"),
                                           (154, 63, "(−1, 0)")]):
            color = [TEAL, RUST, INK][i]
            p.line((236, 63), (x, y), color, 2.6)
            p.dot((x, y), color)
            p.label((x, y+16 if i == 1 else y-23), label, color, 14)
    else:
        raise ValueError(chapter)
    ART.mkdir(exist_ok=True)
    (ART / f"{key}.svg").write_text("\n".join(p.svg + ["</svg>"]) + "\n", encoding="utf-8")
