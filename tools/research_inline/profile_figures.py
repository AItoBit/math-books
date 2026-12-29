"""Render a book's labelled line drawings on the print grid and in EPUB/HTML."""
from html import escape
from math import hypot
from config import profile


def drawing(text):
    if not text.startswith("**Figure "):
        return None
    fig = profile["figures"][text.split()[1]]
    assert text == fig["caption"], "Figure and Verso caption disagree"
    edges = []
    for points in fig.get("paths", []):
        edges.extend((*a, *b) for a, b in zip(points, points[1:]))
    for x, y, a, b in fig.get("arrows", []):
        edges.append((x, y, a, b))
        length = hypot(a-x, b-y)
        u, v = (a-x)/length, (b-y)/length
        for offset in (-4,4):
            edges.append((a, b, a-7*u-offset*v, b-7*v+offset*u))
    return fig["labels"], edges


def svg(text):
    figure = drawing(text)
    if not figure:
        return ""
    labels, edges = figure
    path = " ".join(f"M{x} {y}L{a} {b}" for x,y,a,b in edges)
    names = "".join(f'<text x="{x}" y="{y+5}">{escape(t)}</text>' for x,y,t in labels)
    alt = escape(text.replace("**", ""))
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 444 142" '
            f'width="100%" role="img"><title>{alt}</title>'
            f'<rect width="444" height="142" fill="#eaf5f3"/>'
            f'<path d="{path}" stroke="#00695f" stroke-width="1.6" fill="none"/>'
            f'<g font-family="sans-serif" font-size="14" fill="#132e41" '
            f'text-anchor="middle">{names}</g></svg>')
