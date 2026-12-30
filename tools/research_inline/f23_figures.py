"""One description of each labelled diagram for paper, HTML and EPUB."""
from html import escape

# Each square lists its vertices in reading order, then top, left, right, bottom.
SQUARES = {
    7: ("f x", "f y", "g x", "g y", "ap f p", "H x", "H y", "ap g p"),
    16: ("p", "q", "f p", "f q", "h", "f", "f", "image of h"),
    24: ("(x, u)", "(y, v)", "x", "y", "lift of p", "project", "project", "p"),
    29: ("U", "U", "V", "V", "f", "e", "e", "g"),
    32: ("certified paths", "certified maps", "paths", "relabelings",
         "restrict", "forget", "forget", "compare"),
    52: ("fiber at i", "fiber at j", "a", "a · c(p)", "route p",
         "coordinate", "coordinate", "multiply by c(p)"),
}
# Coordinates are measured from the upper left of a 444 by 142 rectangle.
def drawing(text):
    if not text.startswith("**Figure "):
        return None
    chapter = int(text.split()[1])
    if chapter == 38:
        labels = [(x, 32, t) for x,t in zip((51,165,279,393), ("−1","0","1","2"))]
        labels += [(x, 121, "b") for x in (51,165,279,393)]
        labels += [(x, 63, "+1") for x in (108,222,336)]
        labels += [(x, 98, "loop") for x in (108,222,336)]
        arrows = [(x+19,y,x+95,y) for y in (32,121) for x in (51,165,279)]
        arrows += [(x,48,x,103) for x in (51,165,279,393)]
    else:
        labels = [(x, y, t) for (x,y),t in zip(
            [(109,23),(335,23),(109,119),(335,119),
             (222,49),(61,71),(383,71),(222,93)], SQUARES[chapter])]
        arrows = [(165,23,279,23),(109,40,109,102),
                  (335,40,335,102),(165,119,279,119)]
    return labels, arrows


def lines(arrows):
    for x,y,a,b in arrows:
        yield x,y,a,b
        for side in (-4,4):
            if x==a:
                yield a,b,a+side,b-7
            else:
                yield a,b,a-7,b+side


def svg(text):
    figure = drawing(text)
    if figure is None:
        return ""
    labels, arrows = figure
    paths = " ".join(f"M{x} {y}L{a} {b}" for x,y,a,b in lines(arrows))
    title = escape(text.replace("**",""))
    items = "".join(f'<text x="{x}" y="{y+5}">{escape(t)}</text>' for x,y,t in labels)
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 444 142" '
            f'width="100%" role="img"><title>{title}</title>'
            f'<rect width="444" height="142" fill="#eaf5f3"/>'
            f'<path d="{paths}" stroke="#00695f" stroke-width="1.6" fill="none"/>'
            f'<g font-family="sans-serif" font-size="14" fill="#132e41" '
            f'text-anchor="middle">{items}</g></svg>')
