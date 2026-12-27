"""Shared chapter illustrations and declaration links for Smooth Manifolds."""
from html import escape
import json
import re
from shutil import copyfile
from year4 import DECL, SEMESTER, chapters, source

MODULE = "SmoothManifolds"
CAPTIONS = {
    4: "The vector (3, 5) splits into its horizontal projection (3, 0) and the vertical remainder (0, 5). Projection kills precisely the vertical direction.",
    5: "Subtracting x² sends the graph to height zero. The point (2, 5) keeps its first coordinate and moves to (2, 1).",
    15: "The ordered pair of basis vectors bounds unit area. Exchanging the axes keeps the square and reverses the order of its two sides.",
    19: "Each parabola has a fixed label c = 2x − y². In coordinates (c, y), time changes only the height. The marked points show the same orbit at times zero and one.",
}


def diagram(book, flow):
    from figures import Plate, CAPTIONS as PLATES, INK, RUST, TEAL, LIGHT
    n = book.n
    caption = CAPTIONS[n]
    book.need(244)
    c = book.c
    c.saveState()
    c.translate(54, book.y - 189)
    c.scale(.9, .9)
    c.translate(26, 0)
    key = f"{MODULE}-{n}"
    PLATES[key] = caption
    d = Plate(c, key)
    def arrow(a, b, color=INK):
        import math
        x, y = b
        t = math.atan2(y-a[1], x-a[0])
        d.line(a,b,color,1.8)
        for u in (-.48,.48):
            d.line(b, (x-8*math.cos(t+u),y-8*math.sin(t+u)),color,1.8)
    def transform(name):
        d.label((236,123),name,INK,12)
        arrow((200,104),(271,104))
    if n == 4:
        d.line((67,34),(379,34),LIGHT)
        d.line((88,19),(88,190),LIGHT)
        arrow((88,34),(264,34),TEAL)
        arrow((264,34),(264,162),RUST)
        arrow((88,34),(264,162))
        d.label((176,15),"A(B(w)) = (3, 0)",TEAL)
        d.label((334,97),"k = (0, 5)",RUST)
        d.label((264,178),"w = (3, 5)")
        d.label((75,21),"0")
    elif n == 5:
        for x in (94,358):
            d.line((x-80,38),(x+91,38),LIGHT)
            d.line((x,19),(x,187),LIGHT)
        def f(t):
            return 94+32*t,38+25*t*t
        for i in range(-23,23):
            d.line(f(i/10),f((i+1)/10),TEAL,2)
        d.dot((158,163))
        d.label((159,180),"(2, 5)",RUST)
        d.line((158,138),(158,163),RUST)
        d.line((284,38),(432,38),TEAL,2)
        d.line((422,38),(422,63),RUST)
        d.dot((422,63))
        d.label((422,78),"(2, 1)",RUST)
        d.label((96,14),"graph",TEAL)
        d.label((357,14),"zero slice",TEAL)
        transform("subtract x²")
    elif n == 15:
        for i, x in enumerate((48,310)):
            d.rect(x,51,110,110,"#DCECE9")
            d.line((x,161),(x+110,161),LIGHT)
            d.line((x+110,51),(x+110,161),LIGHT)
            arrow((x,51),(x+110,51),RUST if i else TEAL)
            arrow((x,51),(x,161),TEAL if i else RUST)
            d.label((x+54,29),"second" if i else "first",RUST if i else TEAL)
            d.label((x,174),"first" if i else "second",TEAL if i else RUST)
            d.label((x+55,98),"−1" if i else "+1", INK,20)
        transform("swap")
    else:
        for j, color in zip((-1,0,1),(INK,TEAL,RUST)):
            def point(y):
                return 71+40*(j+y*y)/2,105+42*y
            for k in range(-20,20):
                d.line(point(k/10),point((k+1)/10),color,1.9)
            x = 363+51*j
            d.line((x,21),(x,189),color,1.9)
            d.label((x,6),str(j),color,11)
        for y in (0,1):
            d.dot((71+20*y*y,105+42*y),TEAL,4)
            d.dot((363,105+42*y),TEAL,4)
        transform("label")
    (SEMESTER / "figures" / f"{key}.svg").write_text(
        "\n".join(d.svg + ["</svg>"]) + "\n", encoding="utf-8")
    c.restoreState()
    book.y -= 207
    for line in flow(caption, 472, "Sans", 10.5):
        book.put(54, book.y, line, "Sans", 10.5, TEAL)
        book.y -= 14
    book.y -= 10


def annotate(out, origin):
    """Add the same images to native Verso, /read/ and EPUB without touching proofs."""
    for n in CAPTIONS:
        name = f"{MODULE}-{n}.svg"
        copyfile(SEMESTER / "figures" / name, out / "books" / name)
    doc = re.sub(r'<!-- smooth:start -->.*?<!-- smooth:end -->', '',
                 origin.read_text(encoding="utf-8"), flags=re.S)
    seen = []

    def insert(match):
        n = int(match[1])
        seen.append(n)
        nav = (f'<nav class="study-nav" aria-label="Study chapter {n}">'
               f'<a href="read/smooth-manifolds/{n}/">Read by chapter</a>'
               f'<a href="verification/{MODULE}/#chapter-{n}">Proof index</a></nav>')
        if n in CAPTIONS:
            caption = escape(CAPTIONS[n])
            nav += (f'<figure class="study-figure"><img src="books/{MODULE}-{n}.svg" '
                    f'alt="{caption}"/><figcaption>Figure {n}. {caption}</figcaption></figure>')
        return match[0] + '<!-- smooth:start -->' + nav + '<!-- smooth:end -->'

    doc = re.sub(r'<h2[^>]*>(\d+)\. [^<]+</h2><p><a href="books/SmoothManifolds\.pdf#page=\d+">'
                 r'Read chapter \d+</a></p>', insert, doc)
    if seen != list(range(1, 23)):
        raise ValueError(f"Missing Smooth Manifolds chapters in Verso: {seen}")
    origin.write_text(doc, encoding="utf-8")


def stage(out):
    """Build the index from the fresh transitive dependencies and the printed page map."""
    dest = out / "verification" / MODULE
    dest.mkdir(parents=True, exist_ok=True)
    file = source(MODULE)
    copyfile(file, dest / file.name)
    text = file.read_text(encoding="utf-8")
    edition = json.loads((SEMESTER / "edition.json").read_text(encoding="utf-8"))[MODULE]
    report = json.loads((out / "year4-axioms.json").read_text(encoding="utf-8"))[MODULE]
    pages = edition["declarations"]
    if set(report) != set(pages):
        raise ValueError("The declaration index and axiom report disagree")
    line = {m[2]: text.count("\n", 0, m.start()) + 1 for m in DECL.finditer(text)}
    items = ['<!doctype html><html lang="en"><meta charset="utf-8">',
             '<meta name="viewport" content="width=device-width, initial-scale=1">',
             '<title>Smooth Manifolds · Proof index</title>',
             '<link rel="stylesheet" href="../../books.css"><main class="proof-index">',
             '<nav><a href="../../read/smooth-manifolds/">Contents</a> · '
             '<a href="SmoothManifolds.lean" download>Download the complete Lean source</a> · '
             '<a href="../../year4-axioms.json">Axiom reports</a></nav>',
             '<h1>Smooth Manifolds</h1>',
             '<p>Each name links to its declaration. The page number opens the printed proof. '
             'Only theorems and lemmas count as proofs. The names after each entry are the '
             'foundational axioms reported by Lean for that declaration.</p>',
             '<p>Run <code>lake build MathBooks.SmoothManifolds</code> and '
             '<code>python tools/year4.py</code> from the project root to repeat the checks.</p>']
    seen = []
    for n, title, section in chapters(MODULE):
        items.append(f'<h2 id="chapter-{n}"><a href="../../read/smooth-manifolds/{n}/">'
                     f'{n}. {escape(title)}</a></h2><dl>')
        for kind, name in DECL.findall(section):
            seen.append(name)
            pg = pages[name]
            if not edition["chapters"][n-1] <= pg < (edition["chapters"]+[edition["verification"]])[n]:
                raise ValueError(f"Incorrect print chapter for {name}")
            url = f'https://github.com/AItoBit/math-books/blob/main/MathBooks/{file.name}#L{line[name]}'
            items.append(f'<dt>{kind} <a href="{url}"><code>{escape(name)}</code></a></dt>'
                         f'<dd><a href="../../books/{MODULE}.pdf#page={pg}">Page {pg}</a> · '
                         f'{", ".join(report[name]) or "No axioms"}</dd>')
        items.append('</dl>')
    if seen != list(pages):
        raise ValueError("Check declaration order and print destinations")
    (dest / "index.html").write_text("\n".join(items+["</main></html>"]), encoding="utf-8")


SUBJECTS = [
    ("Alternating form", [14, 22]), ("Atlas and chart overlap", [1]),
    ("Boundary and cycle", [17, 18]), ("Bracket of derivations", [8]),
    ("Chain rule", [3, 11]), ("Closed form and exact form", [16, 17]),
    ("Cohomology and comparison", [17, 18]), ("Covector", [10, 11]),
    ("Critical value", [6]), ("Differential", [3, 4]),
    ("Embedding", [4, 5]), ("Exponential of a matrix", [20]),
    ("Flow and first integral", [9, 19]), ("Foliation", [19]),
    ("Frame change", [10]), ("Gradient", [13]), ("Graph coordinates", [5, 19]),
    ("Hausdorff measure", [6]), ("Immersion and submersion", [4]),
    ("Integral curve", [9, 19]), ("Kernel", [4, 11, 13, 22]),
    ("Lie group", [7, 20, 21]), ("Metric", [13]), ("Orientation and signed area", [15, 22]),
    ("Period of a curve", [9]), ("Period of a form", [16, 18]),
    ("Pullback", [11, 13, 14]), ("Quotient", [17, 18, 21]), ("Smooth map", [2, 5]),
    ("Symplectic pairing", [22]), ("Tangent vector", [3, 8]), ("Tensor", [12, 13]),
]

def unicode_cmap(original):
    """ReportLab 4.4 emits five-digit UCS-4 values in a UTF-16BE CMap."""
    def fix(name, subset):
        cmap = original(name, subset)
        for i, cp in enumerate(subset):
            if cp > 0xFFFF:
                pair = chr(cp).encode("utf-16-be").hex().upper()
                cmap = cmap.replace(f"<{i:02X}> <{cp:04X}>", f"<{i:02X}> <{pair}>")
        return cmap
    return fix
