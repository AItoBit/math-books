"""Publish the reading routes, diagrams and per-chapter proof index for Linear Algebra."""
from html import escape
import re
import shutil

ROUTES = [
    ("First pass", "Arithmetic, coordinates and Chapter 0", "2 3 4 5 6 8 11 12 16 17 31 33"),
    ("Proof course", "Linear combinations and elementary elimination", "11 12 13 14 15 16 17 19 20 25 28 30 37"),
    ("Geometry and physics", "Linear maps, bases and eigenvectors", "31 32 33 36 37 38 39 45 58 74 79 109"),
    ("Abstract algebra", "Kernels, dimensions and polynomial arithmetic", "19 20 26 28 29 30 41 42 43 46 47 49 50 86"),
    ("Scientific computing", "Matrix products, inverses and the Euclidean norm", "9 10 34 35 39 51 61 62 65 66 67 69 70 96 113"),
    ("AI and GPU compilers", "Coordinates, differentiation and real arithmetic", "6 7 18 35 39 60 77 80 90 105 116 117 118 119"),
    ("Lean 4", "Read the notation and proof guide in Chapter 0", "1 2 4 8 11 16 17 19 25 28 37 46 85 90 120"),
]


def stage(out, report):
    from check_linear import AUDIT, DIR, EDITION, COUNT, MODULE, chapters
    dest = out / "verification" / MODULE
    dest.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(AUDIT, dest / "verification.json")
    results = report["declarations"]
    titles = {n: title for n, title, _ in chapters(MODULE, COUNT)}
    page = ['<!doctype html><html lang="en"><meta charset="utf-8">',
            '<meta name="viewport" content="width=device-width,initial-scale=1">',
            '<title>Proof index · Linear Algebra</title><link rel="stylesheet" href="../../books.css">',
            '<main class="proof-index"><a href="../../read/linear-algebra/">← Linear Algebra</a>',
            '<h1>Proof index</h1>',
            f'<p>Lean checked {len(results):,} named declarations. Each entry links to the exact '
            'statement in the Lean source and the page where the listing begins. The dependencies '
            'come from <code>#print axioms</code>. Scope notes in the book identify special cases '
            'and hypotheses. Lean checks the formal statements. The interpretation of a model '
            'and its relation to the prose require separate review.</p>',
            '<p><a href="verification.json">Download the report and checksums</a> · '
            '<a href="../../books/LinearAlgebra.pdf#page='+str(EDITION["verification"])+'">'
            'How to reproduce the checks</a></p>']
    source = "https://github.com/AItoBit/math-books/blob/main/MathBooks/LinearAlgebra.lean"
    figures = EDITION["figures"]
    for n, title in titles.items():
        page.append(f'<h2 id="chapter-{n}"><a href="../../read/linear-algebra/{n}/">'
                    f'{n}. {escape(title)}</a></h2><dl>')
        for name, row in results.items():
            if row["chapter"] == n:
                page.append(f'<dt><a href="{source}#L{row["line"]}"><code>{escape(name)}</code></a></dt>'
                            f'<dd><a href="../../books/LinearAlgebra.pdf#page={row["page"]}">'
                            f'p. {row["page"]}</a> · {", ".join(row["axioms"]) or "No axioms"}</dd>')
        page.append('</dl>')
    (dest / "index.html").write_text("\n".join(page + ["</main></html>"]), encoding="utf-8")
    verso = out / "MathBooks" / MODULE / "index.html"
    html = verso.read_text(encoding="utf-8")
    html = re.sub(r"<!-- linear:start -->.*?<!-- linear:end -->", "", html, flags=re.S)

    def wrap(body):
        return "<!-- linear:start -->" + body + "<!-- linear:end -->"

    routes = ['<h3>Seven study routes</h3>']
    for name, background, stops in ROUTES:
        links = ' · '.join(f'<a href="read/linear-algebra/{i}/" title="{escape(titles[int(i)])}">{i}</a>'
                           for i in stops.split())
        routes.append(f'<p><strong>{name}</strong> · {background}<br>{links}</p>')
    html = html.replace("</h1>", "</h1>" + wrap("".join(routes)), 1)

    def annotate(match):
        n = match[1]
        tools = (f'<nav class="study-nav" aria-label="Chapter {n}">'
                 f'<a href="verification/LinearAlgebra/#chapter-{n}">Proof index</a>'
                 f'<a href="read/linear-algebra/{n}/">Practice with hints</a></nav>')
        if n in figures:
            file = f"linear-{n}.svg"
            shutil.copyfile(DIR / f"figure-{n}.svg", out / "books" / file)
            caption = escape(figures[n])
            tools += (f'<figure class="study-figure"><img src="books/{file}" alt="{caption}">'
                      f'<figcaption>Figure {n}. {caption}</figcaption></figure>')
        return match[0] + wrap(tools)

    html, count = re.subn(r"<h2\b[^>]*>(\d+)\. [^<]+</h2>", annotate, html)
    if count != COUNT:
        raise ValueError(f"Only {count} Linear Algebra chapters staged")
    verso.write_text(html, encoding="utf-8")
