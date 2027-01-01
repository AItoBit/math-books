"""Build the English bookshelf and its standalone HTML and EPUB editions."""

from html import escape
import discrete_site
import complex_analysis_site
import first_site
from html.parser import HTMLParser
from pathlib import Path
import re
import shutil
from urllib.parse import urlsplit, unquote
from zipfile import ZipFile

from reader_art import cover
import curriculum
import research_reader
from csv import DictReader
from reader_catalog import PREVIEW_MODULES, catalogue, slug
from reader_epub import write_epub
from reader_text import sections
from linear_site import reader_sections
import operators

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/AItoBit/math-books"
SRC = REPO + "/blob/main/MathBooks/"
ICON = '''<svg viewBox="0 0 36 32" width="36" height="32" fill="none" stroke="currentColor"
 stroke-width="1.7" stroke-linejoin="round" aria-hidden="true">
<path d="M18 10Q11 4 2 5v21q9-1 16 4 7-5 16-4V5q-9-1-16 5v20"/>
<path d="M6 9q5 0 9 3m-9 2q5 0 9 3m-9 2q5 0 9 3M22 22l7-12m-7 0 7 12m-6-4h5"/>
</svg>'''
ARROW = '<span aria-hidden="true"> →</span>'


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text.rstrip() + "\n", encoding="utf-8", newline="\n")


def page(title, text, body, kind, trail="", depth=0, math=False):
    home = "../"*depth or "./"
    root = home + "../"
    assets = home + "assets/"
    viewer = ""
    if kind == "reading":
        viewer = f'<link rel="stylesheet" href="{root}books.css"><script defer src="{root}reader.js"></script>'
    equations = ""
    if math:
        equations = f'''<link rel="stylesheet" href="{root}katex/katex.css">
<script defer src="{root}katex/katex.js"></script><script defer src="{root}katex/math.js"></script>'''
    return f'''<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} · Math Books</title>
<meta name="description" content="{escape(text)}">
<link rel="icon" href="{assets}mark.svg" type="image/svg+xml">
<link rel="preload" href="{assets}source-serif-4-latin-wght-normal.woff2" as="font" type="font/woff2" crossorigin>
{viewer}
<link rel="stylesheet" href="{assets}library.css">
<script>try{{document.documentElement.dataset.theme=localStorage.getItem('math-books:theme')||''}}catch{{}}</script>
{equations}
<script defer src="{assets}library.js"></script>
</head>
<body class="{kind}" data-root="{root}">
<a class="skip" href="#content">Skip to content</a>
<header><div class="wrap head">
<a class="brand" href="{home}">{ICON}Math Books</a>
{trail}
<div class="tools"><a href="{root}">Verso</a><a href="{REPO}">GitHub<span aria-hidden="true"> ↗</span></a>
<button id="theme" type="button" aria-label="Dark mode" aria-pressed="false" hidden><span class="disc" aria-hidden="true"></span><span>Dark</span></button></div>
</div></header>
<main id="content" class="wrap" tabindex="-1">
{body}
</main>
<footer class="wrap"><a href="{home}">Math Books</a> <span>Mathematics · Lean 4</span>
<a href="#content">Back to top ↑</a></footer>
</body></html>'''


def breadcrumbs(book, chapter=None):
    if chapter is None:
        return '<nav class="crumbs" aria-label="Breadcrumb"><a href="../">Library</a><span>Contents</span></nav>'
    return (f'<nav class="crumbs" aria-label="Breadcrumb"><a href="../../">Library</a>'
            f'<a href="../">{escape(book["short"])}</a><span>Chapter {chapter}</span></nav>')


def metadata(b):
    return f'Year {b["year"]} <span>·</span> Semester {b["semester"]}'


def jacket(b, prefix=""):
    return (f'<span class="jacket"><img src="{prefix}cover.svg" width="480" height="672" '
            f'alt="{escape(b["short"])} cover"></span>')


def undergraduate_previews():
    """Link the drafts whose files are staged by the site build."""
    with (ROOT / "curriculum/04-undergraduate/volumes.csv").open(encoding="utf-8", newline="") as source:
        titles = {row["code"]: row["title"] for row in DictReader(source)}
    rows = []
    for module, edition in PREVIEW_MODULES.items():
        code = edition.split("/", 1)[0]
        label = escape(f"{code} · {titles[code]}")
        prefix = f"../previews/{edition}"
        rows.append(
            f'<li><strong>{label}</strong> · '
            f'<a href="../MathBooks/{module}/">Verso</a> · '
            f'<a href="{prefix}.pdf">PDF</a> · '
            f'<a href="{prefix}.epub" download>EPUB</a> · '
            f'<a href="{SRC}{module}.lean">Lean source</a></li>'
        )
    return (
        '<section aria-labelledby="undergraduate-previews">'
        '<h2 id="undergraduate-previews">Undergraduate drafts</h2>'
        f'<ul>{"".join(rows)}</ul>'
        f'<p><a href="{REPO}/tree/main/curriculum/04-undergraduate">'
        'Undergraduate catalogue and edition status</a></p></section>'
    )


def graduate_shelf(editions):
    articles = []
    for edition in editions:
        title = escape(edition["title"])
        links = edition["links"]
        downloads = "".join(
            f'<a href="{escape(href, quote=True)}">{label}</a>'
            for label, href in links.items()
        )
        draft = ""
        if edition["code"] == "F8":
            draft_links = curriculum.model_theory_draft_links("../")
            draft_downloads = "".join(
                f'<a href="{escape(href, quote=True)}" aria-label="Opening manuscript · {label}">{label}</a>'
                for label, href in draft_links.items()
            )
            draft = ('<h4>Opening manuscript (draft)</h4>'
                     f'<div class="links">{draft_downloads}</div>')
        articles.append(
            f'<article><h3><a href="{escape(links["Read"], quote=True)}">'
            f'{edition["code"]} · {title}</a></h3>'
            f'<p class="count">{escape(edition["status"])} · {edition["pages"]} target pages</p>'
            f'<div class="links">{downloads}</div>{draft}</article>'
        )
    if not articles:
        return ""
    return ('<section id="graduate" aria-labelledby="graduate-heading">'
            '<h2 id="graduate-heading">Graduate books</h2>'
            '<p><a href="curriculum/?level=graduate">Browse the graduate curriculum</a></p>'
            + "".join(articles) + '</section>')


def staged_graduate_editions(out):
    """Include a graduate card only once all its local editions are staged."""
    for edition in curriculum.graduate_editions(ROOT, base=""):
        targets = [out / url / "index.html" if url.endswith("/") else out / url
                   for url in edition["links"].values()]
        if all(path.is_file() for path in targets):
            yield dict(edition, links={label: "../" + url for label, url in edition["links"].items()})


def research_cards(research, base=""):
    cards = []
    for book in research:
        code = book["code"]
        urls = research_reader.editions(book, base)
        to = urls["Read"]
        title = escape(book["title"])
        kind = "Companion draft" if book.get("companion") else "Draft"
        pages = f"{book['length']} / {book['target']}" if book["target"] else str(book["length"])
        aliases = escape("companion " + book["subject"]) if book.get("companion") else ""
        results = "".join(f'<li><a href="{to}{i}/">{i}. {escape(name)}</a></li>'
                          for i, name in enumerate(book["chapters"], 1))
        cards.append(f'''<li class="volume" data-year="research" data-book="{book['module']}" data-code="{code}" data-aliases="{aliases}">
<a class="front" href="{to}" aria-hidden="true" tabindex="-1">{jacket(book, to)}</a>
<div class="byline">Research <span>·</span> {code} <span>·</span> {kind}</div>
<h2><a href="{to}">{title}</a></h2>
<p class="count">{pages} pages · {book['proofs']} checks</p>
<div class="links"><a class="read" href="{to}">Read{ARROW}</a>
<a href="{urls['PDF']}">PDF</a><a href="{urls['EPUB']}" download>EPUB</a>
<a href="{urls['Verso']}">Verso</a></div>
<details class="matches" hidden><summary></summary><ul>{results}</ul></details>
</li>''')
    return cards


def elementary_drafts(out):
    verso = "MathBooks/Elementary/S1/"
    folder = "books/S1/NumbersTo100"
    targets = (verso + "index.html", *(folder + ext for ext in (".pdf", ".epub", ".lean")))
    if not all((out / path).is_file() for path in targets):
        return ""
    return f'''<section id="elementary" aria-labelledby="elementary-heading">
<h2 id="elementary-heading">Elementary books</h2>
<article><h3>S1 · Numbers to 100</h3>
<p class="count">Working draft</p>
<div class="links"><a href="../{verso}">Read in Verso</a>
<a href="../{folder}.pdf">PDF</a><a href="../{folder}.epub">EPUB</a>
<a href="../{folder}.lean">Lean source</a></div></article></section>'''


def study_companions():
    """Expose the staged study editions from the main reading catalogue."""
    entries = [
        ("Calculus", "calculus-proof-companion/", "Calculus", "Studies/CalculusProofCompanion",
         "CalculusProofCompanion"),
        ("Multivariable Calculus", "multivariable-calculus-companion/", "MultivariableCalculus",
         "Studies/MultivariableCalculusCompanion",
         "MultivariableCalculusCompanion"),
        ("Measure and Integration", "measure-integration-companion/", "MeasureAndIntegration",
         "Studies/MeasureIntegrationCompanion",
         "MeasureIntegrationCompanion"),
        ("Linear Algebra", "../editions/linear-algebra-2026/", "LinearAlgebraStudy2026",
         "LinearAlgebraStudy2026", "LinearAlgebraStudy2026"),
        ("Groups", "../editions/groups-2026/", "GroupsStudy2026",
         "GroupsStudy2026", "GroupsStudy2026"),
    ]
    cards = []
    book = "finite-groups-2026/"
    cards.append(study_card("Finite Groups through Actions", book, book + "FiniteGroupsBook2026.pdf",
                            book + "FiniteGroupsBook2026.epub",
                            "../MathBooks/FiniteGroupsBook2026/",
                            f"{REPO}/blob/main/MathBooks/FiniteGroupsBook2026.lean"))
    for code, title in (
        ("A1", "Linear Algebra"), ("A2", "Advanced Linear Algebra"), ("A3", "Groups"),
        ("A4", "Rings"), ("A5", "Galois Theory"), ("A6", "Modules"),
        ("A7", "Commutative Algebra"), ("A8", "Representations of Finite Groups"),
        ("A9", "Lie Algebras"), ("A10", "Homological Algebra"),
    ):
        base = f"formal-algebra-2026/{code}/"
        cards.append(study_card(title + " · formal edition", base, base + code + "-formal.pdf",
                                base + code + "-formal.epub", f"../FormalAlgebra/{code}/",
                                f"{REPO}/blob/main/FormalAlgebra/{code}.lean"))
    for title, reader, file, verso, source in entries:
        cards.append(study_card(title, reader, reader + file + ".pdf", reader + file + ".epub",
                                f"../MathBooks/{verso}/", f"{REPO}/blob/main/MathBooks/{source}.lean"))
    for source, title in zip(
        ("ElementaryNumberStudy", "AlgebraicNumberStudy", "AnalyticNumberStudy",
         "EllipticCurvesStudy", "LocalFieldsStudy", "RationalApproximation",
         "ArithmeticTranscendence", "DiophantineMethods"),
        ("Elementary Number Theory", "Algebraic Number Theory", "Analytic Number Theory",
         "Elliptic Curves", "Local Fields", "Rational Approximation",
         "Arithmetic of Transcendence", "Diophantine Methods"),
    ):
        base = "diophantine-2026/" + source
        cards.append(study_card(title, base + ".html", base + ".pdf", base + ".epub",
                                f"../MathBooks/{source}/", f"{REPO}/blob/main/MathBooks/{source}.lean"))
    return ('<section id="study-companions" aria-labelledby="study-heading">'
            '<h2 id="study-heading">Study editions and proof companions</h2>'
            '<p>These editions contain selected results and exercises. Coverage varies by volume.</p>'
            + "".join(cards) + '</section>')


def study_card(title, reader, pdf, epub, verso, source):
    return (f'<article><h3><a href="{reader}">{escape(title)}</a></h3>'
            '<p class="count">Study edition</p>'
            f'<div class="links"><a href="{reader}">Read</a><a href="{pdf}">PDF</a>'
            f'<a href="{epub}" download>EPUB</a><a href="{verso}">Verso</a>'
            f'<a href="{source}">Lean source</a></div></article>')


def shelf(books, graduate, research=(), elementary=""):
    cards = []
    total = sum(len(b["chapters"]) for b in books)
    years = sorted({b['year'] for b in books})
    filters = ''.join(f'<button type="button" data-year="{y}" aria-pressed="false">Year {y}</button>'
                      for y in years)
    for book in books:
        m = book["module"]
        to = slug(m) + "/"
        title = escape(book["title"])
        n = len(book["chapters"])
        results = "".join(f'<li><a href="{to}{i}/">{i}. {escape(name)}</a></li>'
                          for i, name in enumerate(book["chapters"], 1))
        cards.append(f'''<li class="volume" data-year="{book['year']}" data-book="{m}">
<a class="front" href="{to}" aria-hidden="true" tabindex="-1">{jacket(book, to)}</a>
<div class="byline">{metadata(book)}</div>
<h2><a href="{to}">{title}</a></h2>
<p class="count">{n} chapters · {book['length']} pages</p>
<div class="links"><a class="read" href="{to}1/">Read{ARROW}</a>
<a href="../books/{m}.pdf">PDF</a><a href="{to}{m}.epub" download>EPUB</a>
<a href="../MathBooks/{m}/">Verso</a></div>
<details class="matches" hidden><summary></summary><ul>{results}</ul></details>
</li>''')
    if research:
        filters += '<button type="button" data-year="research" aria-pressed="false">Research</button>'
        cards.extend(research_cards(research))
    stats = f"{len(books)} degree books · {total} chapters · {len(years)} years"
    if research:
        stats += f" · {len(research)} research drafts"
    return page("Mathematics library", "Read mathematics books and research drafts in English with Lean 4 proofs.",
                f'''<div class="shelf-heading">
<div><h1>Mathematics library</h1>
<p id="stats" role="status">{stats}</p>
<nav class="catalogue-links" aria-label="Browse the collection">
<a href="curriculum/?level=undergraduate">Undergraduate by semester</a>
<a href="curriculum/?level=graduate">Graduate by specialty</a>
<a href="curriculum/?view=books">All editions</a>
<a href="#study-companions">Study editions and proof companions</a>
<a href="editions/">Historical works and study editions</a>
<a href="#undergraduate-previews">Undergraduate drafts</a>
{'<a href="#graduate">Graduate books</a>' if graduate else ''}
<a href="curriculum/">Subjects and reading paths</a>
<a href="research/">Research drafts</a>
{'<a href="?level=research&amp;q=companion">Research companions</a>' if any(b.get("companion") for b in research) else ''}
<a href="{REPO}/tree/main/library">Book folders ↗</a></nav></div>
<a id="resume" hidden>Continue reading</a></div>
<div class="filters" hidden>
<div class="tabs" role="group" aria-label="Filter by year or research">
<button type="button" data-year="" aria-pressed="true">All books</button>{filters}</div>
<label class="search"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8"
 width="20" height="20" aria-hidden="true"><circle cx="10" cy="10" r="6.8"/><path d="m15 15 6 6"/></svg>
<input type="search" aria-label="Search books or chapters" placeholder="Search books or chapters" autocomplete="off"></label>
</div>
<p class="empty" hidden>No matches in this selection. <button type="button">Show all books</button></p>
<ul class="shelf">{"".join(cards)}</ul>
{elementary}
{graduate_shelf(graduate)}
{study_companions()}
{undergraduate_previews()}''', "library")


def contents(b, current=0):
    prefix = "../" if current else ""
    rows = []
    for i, name in enumerate(b["chapters"], 1):
        active = ' aria-current="page"' if i == current else ""
        pg = b["pages"][i-1]
        editions = ""
        if not current:
            m = b["module"]
            editions = (
                f'<nav class="chapter-editions" aria-label="Chapter {i} editions">'
                f'<a href="../../MathBooks/{m}/?chapter={i}">Verso</a>'
                f'<a href="{SRC}{m}.lean#L{b["lines"][i-1]}">Lean</a>'
                f'<a href="../../books/{m}.pdf#page={pg}">PDF · {pg}</a></nav>')
        rows.append(f'<li><a href="{prefix}{i}/" data-page="{pg}"{active}>'
                    f'<span>{i:02}</span>{escape(name)}</a>{editions}</li>')
    return '<ol class="chapters">' + "".join(rows) + '</ol>'


def resources(b, chapter=0):
    m = b['module']
    root = "../../" if not chapter else "../../../"
    query = f'?chapter={chapter}' if chapter else ""
    source = f'#L{b["lines"][chapter-1]}' if chapter else ""
    links = [f'<a href="{root}MathBooks/{m}/{query}">Verso</a>',
             f'<a href="{SRC}{m}.lean{source}">Lean source</a>']
    if m in {"LinearAlgebra", "Physics"}:
        if chapter:
            links.append(f'<a href="Chapter.lean" download="{m}{chapter}.lean">Download chapter .lean</a>')
        anchor = f"#chapter-{chapter}" if chapter else ""
        links.append(f'<a href="{root}verification/{m}/{anchor}">Proof index</a>')
    elif m in {"Discrete", "Geometry", "Statistics", "Operators", "Calculus", "CalculusPractice", "Manifolds", "SmoothManifolds", "ComplexAnalysis"}:
        if m == "Manifolds":
            links.append(f'<a href="{root}verification/Manifolds/Manifolds.zip">Complete Lean project</a>')
        if m == "Discrete":
            if chapter:
                links.append(f'<a href="Chapter.lean" download="Discrete{chapter}.lean">Download chapter .lean</a>')
            links.append(f'<a href="{root}verification/Discrete/Discrete.zip">Complete Lean project</a>')
        anchor = f"#chapter-{chapter}" if chapter else ""
        links.append(f'<a href="{root}verification/{m}/{anchor}">Proof index</a>')
        links.append(f'<a href="{root}verification/{m}/{m}.lean" download>Download book .lean</a>')
    elif m == "LinearOptimization":
        anchor = f"#chapter-{chapter}" if chapter else ""
        if chapter:
            links.append(f'<a href="Chapter.lean" download="Optimization{chapter}.lean">Lean through this lesson</a>')
        links.append(f'<a href="{root}verification/{m}/{anchor}">Proof index</a>')
        links.append(f'<a href="{root}verification/{m}/{m}.zip">Standalone project</a>')
    elif m == "AbstractAlgebra":
        anchor = f"#chapter-{chapter}" if chapter else ""
        links.append(f'<a href="{root}verification/{m}/{anchor}">Proof index</a>')
        links.append(f'<a href="{root}verification/{m}/{m}.zip">Lean project</a>')
        links.append(f'<a href="{root}verification/{m}/{m}.lean" download>Download book .lean</a>')
    elif m == "FiniteProbability":
        anchor = f"#chapter-{chapter}" if chapter else ""
        links.append(f'<a href="{root}verification/{m}/{anchor}">Proof index</a>')
        if chapter:
            links.append(f'<a href="Chapter.lean" download="Lesson{chapter}.lean">Lean through lesson {chapter}</a>')
        links.append(f'<a href="{root}verification/{m}/{m}.zip">Lean project</a>')
    elif m in {"ComplexPlane", "MeasureIntegration", "TopologySeminar", "StochasticProcesses"}:
        anchor = f"#chapter-{chapter}" if chapter else ""
        links.append(f'<a href="{root}verification/{m}/{anchor}">Proof index</a>')
        links.append(f'<a href="{root}verification/{m}/{m}.lean" download>Download book .lean</a>')
    elif b["year"] == 2:
        links.append(f'<a href="{root}MathBooks/Verification/">Verification</a>')
    elif b["year"] == 3:
        if m == "Curves":
            links.extend([f'<a href="{root}study/Year3/MathBooks/Curves.lean" download>Download Lean source</a>',
                          f'<a href="{root}study/Year3/Year3_Study_Project.zip">Offline project</a>'])
        anchor = f"{m}-{chapter}" if chapter else m
        links.extend([f'<a href="{root}study/Year3/#{m}/{chapter}">Study mode</a>',
                      f'<a href="{root}verification/#{anchor}">Proof index</a>'])
        if m == "Equations":
            links.extend([
                f'<a href="{root}study/Year3/MathBooks/Equations.lean" download>Download book .lean</a>',
                f'<a href="{root}study/Year3/Year3_Study_Project.zip">Offline project</a>',
                '<a href="https://github.com/AItoBit/math-books/blob/main/Year%203/Semester%201/'
                'Equations.md">Statements and proofs</a>',
            ])
    elif m == "FunctionalAnalysis":
        pg = b["pages"][chapter - 1] if chapter else b["pages"][0]
        anchor = f"#chapter-{chapter}" if chapter else ""
        links.extend([f'<a href="{root}study/{m}/?page={pg}">Study mode</a>',
                      f'<a href="{root}verification/{m}/{anchor}">Proof index</a>',
                      f'<a href="{root}verification/{m}/{m}.zip">Complete Lean project</a>',
                      f'<a href="{root}verification/{m}/{m}.lean" download>Download book .lean</a>'])
    elif m == "AlgebraicTopology":
        pg = b['pages'][chapter-1] if chapter else b['pages'][0]
        anchor = f"#chapter-{chapter}" if chapter else ""
        links.extend([f'<a href="{root}study/{m}/?page={pg}">Study mode</a>',
                      f'<a href="{root}verification/{m}/{anchor}">Proof index</a>',
                      f'<a href="{root}verification/{m}/{m}_Project.zip">Complete Lean project</a>'])
    elif m in {"NonlinearDynamics", "SamplingTechniques"}:
        pg = b['pages'][chapter-1] if chapter else b['pages'][0]
        links.append(f'<a href="{root}study/{m}/?page={pg}">Study mode</a>')
    if m == "SamplingTechniques":
        anchor = f"#chapter-{chapter}" if chapter else ""
        links.append(f'<a href="{root}verification/{m}/{anchor}">Proof index</a>')
        links.append(f'<a href="{root}verification/{m}/{m}.zip">Lean project</a>')
    if m == "NonlinearDynamics":
        anchor = f"#chapter-{chapter}" if chapter else ""
        links.extend([f'<a href="{root}verification/{m}/{anchor}">Proof index</a>',
                      f'<a href="{root}verification/{m}/Reading.lean" download>Native Verso file</a>',
                      f'<a href="{root}verification/{m}/{m}_Project.zip" download>Full project</a>'])
    return "\n".join(links)


def relative(body, prefix):
    def link(match):
        typ, url = match.groups()
        if url.startswith(("#", "/")) or urlsplit(url).scheme:
            return match[0]
        return f'{typ}="{prefix}{url}"'
    return re.sub(r'(href|src)="([^"]+)"', link, body)


def guide(b, intro):
    m = b["module"]
    title = escape(b["title"])
    text = escape(b["description"])
    notes = ""
    if intro.strip():
        notes = (f'<details class="preface"><summary>Reading guide</summary>'
                 f'<div class="prose">{relative(intro, "../../")}</div></details>')
    if m == "ComplexAnalysis":
        notes += complex_analysis_site.routes(b["chapters"])
    if m == "Curves":
        from curves_figures import ROUTES
        notes += '<section class="study-paths"><h2>Reading routes</h2>'
        for label, goal, stops in ROUTES:
            links = "".join(f'<li><a href="{n}/">{n}. {escape(b["chapters"][n-1])}</a></li>'
                            for n in stops)
            notes += (f'<details><summary>{escape(label)}</summary><p>{escape(goal)}</p>'
                      f'<ol>{links}</ol></details>')
        notes += '</section>'
    if m == "FunctionalAnalysis":
        from functional_analysis import study_routes
        notes += study_routes(b["chapters"])
    if m == "LinearAlgebra":
        from linear_site import ROUTES
        routes = []
        for label, background, stops in ROUTES:
            links = []
            for n in map(int, stops.split()):
                href = f"{n}/" if n else "#foundations"
                caption = escape(b["chapters"][n-1]) if n else "Logic, sets and notation"
                links.append(f'<li><a href="{href}">{n}. {caption}</a></li>')
            routes.append(f'<details><summary>{escape(label)}</summary>'
                          f'<p>Preparation · {escape(background)}</p><ol>{"".join(links)}</ol></details>')
        notes += ('<section class="study-paths"><h2>Seven study routes</h2>'
                  '<p>Chapters 1–40 form a first course. Chapters 41–120 introduce individual topics.</p>'
                  + "".join(routes) + "</section>")
    body = f'''<div class="book-info" data-book="{m}">
<div class="large">{jacket(b)}</div>
<div class="book-main">
<div class="byline">{metadata(b)}</div>
<h1>{title}</h1>
<p class="blurb">{text}</p>
<p class="count">{len(b['chapters'])} chapters · {b['length']} pages</p>
<div class="links actions"><a class="primary" href="1/">Start reading{ARROW}</a>
<a href="../../books/{m}.pdf">PDF</a><a href="{m}.epub" download>EPUB</a></div>
<nav class="links references" aria-label="Other editions">{resources(b)}</nav>
{notes}
<h2 id="chapters">Contents</h2>{contents(b)}
</div></div>'''
    return page(b["title"], b["description"], body, "book", breadcrumbs(b), 1,
                'class="math ' in intro)


def read_chapter(b, i, fragment):
    m = b["module"]
    title = escape(b["chapters"][i-1])
    number = len(b["chapters"])
    pg = b["pages"][i-1]
    target = f"../../../books/{m}.pdf#page={pg}"
    link = f'<a class="pdf-link" href="{target}">PDF · p. {pg}</a>'
    earlier = (f'<a rel="prev" href="../{i-1}/">← {escape(b["chapters"][i-2])}</a>' if i > 1
               else '<a href="../">← Contents</a>')
    later = (f'<a rel="next" href="../{i+1}/">{escape(b["chapters"][i])} →</a>' if i < number
             else '<a href="../../">Return to library →</a>')
    prose = relative(fragment, "../../../")
    # Keep one page control in the toolbar. Preserve topic and study links in the text.
    prose = re.sub(r'^<p><a href="\.\./\.\./\.\./books/'+re.escape(m)+
                   r'\.pdf#page=\d+">[^<]+</a>(?:\s*·\s*|</p>)',
                   lambda ma: "" if ma[0].endswith("</p>") else "<p>", prose, count=1)
    if m == "Geometry":
        prose = prose.replace(f'<p><a href="{target}">Read chapter {i}</a></p>', "", 1)
    if b["year"] == 4:
        prose = prose.removeprefix(
            f'<p><a href="../../../study/{m}/?page={pg}">Study this chapter</a></p>')

    def page_list(match):
        links = match[0].count(".pdf#page=")
        if not links:
            return match[0]
        return (f'<details class="page-list"><summary>PDF contents · {links} '
                f'{"entry" if links == 1 else "entries"}</summary>{match[0]}</details>')

    prose = re.sub(r"<ul>.*?</ul>", page_list, prose, flags=re.S)
    if b["year"] == 1 and m not in {"LinearAlgebra", "Physics", "Discrete", "Geometry", "Statistics", "Operators", "Calculus", "CalculusPractice"}:
        prose = (f'<p class="companion">This web companion covers selected arguments. '
                 f'<a href="{target}">Read the full chapter in the PDF{ARROW}</a></p>' + prose)
    if b["year"] == 4 and m in {
                                 "SmoothManifolds", "StochasticProcesses"} and i == 1:
        prose = f'<figure><img src="../../../books/{m}.svg" alt="{escape(b["short"])} diagram"></figure>'+prose
    if m == "StochasticProcesses":
        from stochastic_site import illustrate
        prose = illustrate(prose, i)
    if m == "LinearAlgebra":
        from linear_site import reading_links
        prose = reading_links(prose, i)
    body = f'''<div class="chapter-layout">
<aside><a class="book-name" href="../">{escape(b["title"])}</a>
<details class="toc" open><summary>Contents</summary>
<nav aria-label="Chapters">{contents(b, i)}</nav></details></aside>
<article data-book="{m}" data-number="{i}">
<div class="byline">Chapter {i} of {number}</div>
<h1>{title}</h1>
<nav class="links chapter-tools" aria-label="Chapter resources">{link}{resources(b, i)}</nav>
<div class="prose">{prose}</div>
<nav class="pager" aria-label="Reading order">{earlier}{later}</nav>
</article></div>'''
    return page(b["chapters"][i-1]+" · "+b["short"], b["description"], body, "reading",
                breadcrumbs(b, i), 2, 'class="math ' in fragment)


def edition_link(path, href, text):
    html = path.read_text(encoding="utf-8")
    html = re.sub(r'<p class="library-link">.*?</p>', '', html)
    item = f'<p class="library-link"><a href="{href}">{text} →</a></p>'
    html, count = re.subn('</h1>', lambda _: '</h1>'+item, html, count=1)
    if count != 1:
        raise ValueError(f"No rendered title in {path}")
    write(path, html)


class LinkCheck(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.path = path
        self.feed(path.read_text(encoding="utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        if tag not in ("a", "img", "link", "script"):
            return
        dest = dict(attrs).get("href") or dict(attrs).get("src")
        if not dest:
            return
        url = urlsplit(dest)
        if url.scheme or not url.path:
            return
        target = self.path.parent / unquote(url.path)
        if url.path.endswith("/"):
            target = target / "index.html"
        if not target.is_file():
            raise ValueError(f"Broken reference {dest} from {self.path}")


def stage_shelf(out, volumes):
    """Publish both landing pages before checking the research readers' return links."""
    shelf_dir = out / "read"
    plan = shelf_dir / "curriculum" / "index.html"
    write(plan, curriculum.render(ROOT, volumes, slug))
    research = research_reader.catalogue(ROOT)
    graduate = list(staged_graduate_editions(out))
    write(shelf_dir / "index.html", shelf(volumes, graduate, research, elementary_drafts(out)))
    research_reader.stage(ROOT, out, research)
    LinkCheck(plan)


def build(out: Path, books: dict):
    """Use only the staged Verso outputs, so the two editions stay in sync."""
    volumes = catalogue(ROOT)
    shelf_dir = out / "read"
    if {b["module"] for b in volumes} != books.keys():
        raise ValueError("Book catalogue and build disagree")
    assets = shelf_dir / "assets"
    shutil.copytree(ROOT / "web/library", assets, dirs_exist_ok=True)
    write(assets / "mark.svg", ICON.replace('<svg ', '<svg xmlns="http://www.w3.org/2000/svg" color="#a34c31" '))
    pages = []
    for pos, b in enumerate(volumes, 1):
        module = b["module"]
        _, b["length"], count = books[module]
        here = shelf_dir / slug(module)
        origin = out / "MathBooks" / module / "index.html"
        if module == "SmoothManifolds":
            import smooth
            smooth.annotate(out, origin)
            smooth.stage(out)
        if module == "Discrete":
            intro, *chapters = discrete_site.reader_sections(here)
        else:
            intro, *chapters = sections(origin)
        if module == "ComplexAnalysis":
            chapters = complex_analysis_site.illustrate(out, chapters)
        if module == "SamplingTechniques":
            from sampling_site import illustrate
            chapters = illustrate(out, chapters)
        if module == "ComplexPlane":
            import complex_site
            complex_site.check(chapters)
        if module == "Physics":
            from physics import check_reader
            check_reader(chapters)
        if module == "LinearAlgebra":
            intro, chapters = reader_sections(here, intro, chapters)
        elif module == "FunctionalAnalysis":
            from functional_analysis import illustrate
            chapters = illustrate(out, chapters)
        elif module == "LinearOptimization":
            import optimization_site
            optimization_site.check_reader(chapters)
        elif module == "Operators":
            operators.check_reader(chapters)
        elif module == "AbstractAlgebra":
            from algebra_site import check_reader
            check_reader(chapters)
        elif module == "Geometry":
            first_site.check_reader(module, chapters)
        if len(chapters) != count or len(b["chapters"]) != count or b["pages"][-1] > b["length"]:
            raise ValueError(f"Check chapter counts in {module}")
        if module == "TopologySeminar":
            import seminar_site
            chapters = seminar_site.stage(out, chapters)
        if module == "NonlinearDynamics":
            import dynamics
            chapters = dynamics.stage(out, chapters)
        image = cover(b, pos)
        if module == "MeasureIntegration":
            import measure_reader
            measure_reader.annotate(out, chapters)
            measure_reader.publish(out)
        write(here / "cover.svg", image)
        write(here / "index.html", guide(b, intro))
        pages.append(here / "index.html")
        for i, section in enumerate(chapters, 1):
            if not section.strip():
                raise ValueError(f"Empty chapter {module} {i}")
            target = here / str(i) / "index.html"
            write(target, read_chapter(b, i, section))
            pages.append(target)
        if module == "StochasticProcesses":
            from stochastic_site import stage
            LinkCheck(stage(out, b))
        dest = here / (module + ".epub")
        write_epub(dest, out, module, b["title"], intro, list(zip(b["chapters"], chapters)), image)
        with ZipFile(dest) as z:
            if z.testzip() or z.read("mimetype") != b"application/epub+zip":
                raise ValueError(f"Unreadable EPUB for {module}")
        edition_link(origin, f"read/{slug(module)}/", "Read by chapter")
    stage_shelf(out, volumes)
    edition_link(out / "index.html", "read/", "Browse the illustrated library")
    for path in [shelf_dir / "index.html", *pages]:
        LinkCheck(path)
    print(f"Checked HTML, covers and EPUBs for {len(volumes)} books and {len(pages)-len(volumes)} chapters.")
