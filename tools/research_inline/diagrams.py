"""Shared geometry for print and accessible inline SVG figures."""
from html import escape
from pathlib import Path
from math import hypot
import json

figures = json.loads(Path(__file__).with_name("f24_figures.json").read_text(encoding="utf-8"))

def drawing(text):
    if not text.startswith("**Figure "):
        return None
    chapter = text.split()[1]
    title, caption, shape, *words = figures[chapter]
    assert text == f"**Figure {chapter} · {title}.** {caption}"
    if shape == "square":
        points = [(109,23),(335,23),(109,119),(335,119),
                  (222,49),(59,71),(385,71),(222,93)]
        arrows = [(165,23,279,23),(109,40,109,102),
                  (335,40,335,102),(165,119,279,119)]
    elif shape == "diamond":
        points = [(63,71),(222,25),(222,117),(381,71)]
        arrows = [(113,62,164,32),(113,80,164,110),
                  (280,32,331,62),(280,110,331,80)]
    elif shape == "chain":
        points = [(51,78),(222,78),(393,78),(137,54),(307,54)]
        arrows = [(83,78,190,78),(254,78,361,78)]
    elif shape == "join":
        points = [(53,36),(53,106),(205,36),(205,106),(378,71)]
        arrows = [(100,36,157,36),(100,106,157,106),
                  (251,36,319,67),(251,106,319,75)]
    elif shape == "push":
        words = words[:3] + [words[-1]] + words[:3]
        points = [(64,24),(170,24),(276,24),(64,118),(170,118),
                  (276,118),(382,118)]
        arrows = [(x,41,x+84,101) for x in (76,182,288)]
    else:
        raise ValueError(shape)
    assert len(points) == len(words)
    return [(x,y,t) for (x,y),t in zip(points, words)], arrows

def lines(arrows):
    for x,y,a,b in arrows:
        yield x,y,a,b
        r = hypot(a-x, b-y)
        u,v = (a-x)/r, (b-y)/r
        for side in (-4,4):
            yield a,b,a-7*u-side*v,b-7*v+side*u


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
