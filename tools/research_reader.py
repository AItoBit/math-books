"""Publish the checked research manuscripts without counting them as degree courses."""
from contextlib import contextmanager
import csv
import hashlib
from html import escape
import json
from pathlib import Path
import re
import shutil
from zipfile import ZipFile

from reader_text import _listing

SOURCE = "https://github.com/AItoBit/math-books/blob/main/curriculum/06-research/"
FOLDER = Path("curriculum/06-research")
CHAPTER = re.compile(r"^#{1,2} (\d+)\. (.+)$", re.M)
FORMULA = re.compile(r"(\${1,2})\x60([^\x60]+)\x60")


MATHML_BOOKS = {"X4", "A28", "P15", "C26Sketches", "X13LearningTheory"}
# Native Verso module → source folder, original file stem, shelf title.
COMPANIONS = {
    "ATG": ("ATG", "ATG", "Arithmetic Tensor Geometry"),
    "C26Sketches": ("C26-sketches", "C26", "Sketches, Solvers and Spectral Estimates"),
    "X13LearningTheory": ("X13-learning-theory", "X13", "Learning Theory and Graph Expressivity"),
}

QUESTIONS = {
    "ATG": "How much does it cost to share an index across a tensor network? Start with three lamps and compare the costs on a line and a triangle.",
    "C26Sketches": "A simulation is about to overwrite its data. Which regression and spectral estimates can we preserve in a single pass?",
    "X13LearningTheory": "Can a graph network distinguish a six-cycle from two triangles? Find out what a learning rule can guarantee from the information it sees.",
    "X4": "What does a change at one point tell us about a whole bundle? Follow a simple pole through the Hecke correspondence to multiplicity one.",
    "P15": "What happens to a confidence interval when we choose the most extreme result first? Explore sparse estimation, signal detection and valid inference after selection.",
    "A28": "How many pure products does a tensor need? Compare flattenings, slice rank and polynomial degenerations on finite examples with checked proofs.",
    "F17": "If changing one binary digit must change the color of a sequence, can we choose two Borel color classes?",
    "F18": "Why does a parabola defeat a counting bound? Follow the determinant method from rational gaps to modular lifts.",
    "F19": "How much order can a single formula encode? Test it on a finite sample, then exchange the roles of the variables.",
    "F20": "A machine reads one bit at a time and eventually flashes on every input. Must there be a common deadline?",
    "F21": "Can the bits of a halting probability be random? Compare tests, betting and the shortest descriptions of a single sequence.",
    "F22": "An instrument reports a sequence of natural numbers that never increases. When can we safely stop recording?",
    "F23": "If we swap two boxes and carry their labels along, what information must an identification preserve?",
    "F24": "After a definition changes, which proofs can we reuse? Trace the dependencies and test the conditions on a certificate.",
    "F25": "Why can we erase parentheses in a product of four factors? Follow both routes around the pentagon.",
    "A12": "Which scores on pairs of points survive every simultaneous relabeling? Start with three points and two swaps.",
    "N21": "How can prices certify that a shipment is optimal? Follow the cost of a plan through a change of prices.",
    "P16": "Two groups have different pass rates. Which missing outcomes would tell us whether a training program helped?",
    "P18": "How much can a rank tell us when scores tie or the observations lose their symmetry?",
    "P17": "When does splitting a species into two classes change the chance of a new discovery?",
    "C30": "Can one shifted edge change the history of a cluster? Track connected components across scales.",
    "C27": "How does an error in a numerical solver affect a prediction or a posterior distribution?",
    "C35": "Two models match a short history. What can their longer memories tell us about the price of a claim?",
    "N35": "When every player responds to the crowd, how can we check that the resulting flow is an equilibrium?",
    "C34": "Which prices make truthful reporting optimal? Test a menu one row at a time, then look for profitable cycles.",
}


def catalogue(root):
    """Keep numbered subjects in CSV order, then list the independent manuscripts."""
    directory = root / FOLDER
    index = (directory / "README.md").read_text(encoding="utf-8")
    records = {}
    for line in index.splitlines():
        if line.startswith("| "):
            cells = [v.strip() for v in line.strip("|").split("|")]
            if len(cells) == 8 and cells[3].isdigit():
                records[cells[0]] = int(cells[3])
    result = []
    with (directory / "volumes.csv").open(encoding="utf-8") as stream:
        topics = {row["code"]: row for row in csv.DictReader(stream)}
    for code, row in topics.items():
        if code not in records:
            continue
        if not re.fullmatch(r"[A-Z][1-9][0-9]*", code):
            raise ValueError(f"Invalid research code {code}")
        result.append(read_edition(directory / code, code, code, row["title"],
                                   records[code], int(row["pages"])))
    for module, (folder, code, title) in COMPANIONS.items():
        topic = topics.get(code)
        target = int(topic["pages"]) if topic else None
        book = read_edition(directory / folder, module, code, title, None, target)
        book["companion"] = True
        book["subject"] = topic["title"] if topic else ""
        result.append(book)
    return result


def read_edition(folder, module, code, title, pages, target):
    """A companion shares the file stem of its topic, but has its own Verso module."""
    manifest = folder / "edition.json"
    info = json.loads(manifest.read_text(encoding="utf-8")) if manifest.is_file() else None
    if pages is None:
        if not info:
            raise ValueError(f"Missing research metadata for {module}")
        pages = info["pdf_pages"]
    source = (folder / f"{code}.lean").read_bytes()
    audit = (folder / "axioms.txt").read_text(encoding="utf-8")
    count = re.search(r"Checked declarations: (\d+)", audit)
    if (not count or not int(count[1]) or hashlib.sha256(source).hexdigest() not in audit
            or not (folder / "proofs.md").is_file()):
        raise ValueError(f"Missing or stale research proof record for {code}")
    with (folder / f"{code}.pdf").open("rb") as pdf:
        if pdf.read(5) != b"%PDF-" or pages < 1:
            raise ValueError(f"Invalid PDF for {code}")
    with ZipFile(folder / f"{code}.epub") as epub:
        if epub.testzip() or epub.read("mimetype") != b"application/epub+zip":
            raise ValueError(f"Invalid EPUB for {code}")
    if info is not None:
        if (info["code"] != code or info["status"] != "draft" or info["pdf_pages"] != pages
                or info["target_pdf_pages"] != target):
            raise ValueError(f"Stale research metadata for {code}")
        for suffix in ("html", "lean", "epub", "pdf"):
            name = f"{code}.{suffix}"
            if hashlib.sha256((folder / name).read_bytes()).hexdigest() != info["sha256"][name]:
                raise ValueError(f"Stale research edition: {name}")
        if code in {"F18", "F21"}:
            extra = ("reading.md", "studies.md") if code == "F18" else ("seminar.md", "scope.tsv", "EXERCISES.md")
            for name in (*extra, "guide.tsv", "glossary.tsv", "layout.tex",
                         "figures.py", "publish.py", "check.py", "examples.py",
                         "registry.json", "axioms.txt"):
                if hashlib.sha256((folder/name).read_bytes()).hexdigest() != info["sha256"][name]:
                    raise ValueError(f"Stale {code} dependency: {name}")
    headings = CHAPTER.findall(source.decode("utf-8"))
    if not headings or [int(n) for n, _ in headings] != list(range(1, len(headings)+1)):
        raise ValueError(f"Check the chapter sequence in {code}")
    if module in COMPANIONS and (info["chapters"] != len(headings)
            or info.get("checked_declarations", info.get("lean_theorems")) != int(count[1])):
        raise ValueError(f"Stale companion totals for {module}")
    return dict(module=module, code=code, folder=folder.name, title=title, short=title,
                length=pages, target=target, proofs=int(count[1]),
                chapters=[name for _, name in headings])


def editions(book, base):
    code = book["code"]
    guide = f"{base}research/{book['folder'].lower()}/"
    root = base.removesuffix("read/") if base.endswith("/read/") else base + "../"
    return {"Read": guide, "PDF": f"{guide}{code}.pdf",
            "EPUB": f"{guide}{code}.epub", "Verso": f"{root}MathBooks/Research/{book['module']}/"}


@contextmanager
def verso_sources(root):
    """Extend the Lake build with the current working editions, then restore its inputs."""
    books = catalogue(root)
    index, config = root / "MathBooks.lean", root / "literate.toml"
    original = {path: path.read_bytes() for path in (index, config)}
    lean, toml = (original[p].decode("utf-8") for p in (index, config))
    generated = {}
    imports, entries, titles = [], [], []
    modules = [(f"MathBooks.Research.{b['module']}", b["title"]+" · Draft",
                root / FOLDER / b["folder"] / (b["code"]+".lean")) for b in books]
    import school_editions
    modules.extend(school_editions.modules(root))
    # Keep the canonical historical text beside its witnesses and print edition.
    modules.append(("MathBooks.CantorDiagonal", "Georg Cantor · The missing row",
                    root / "editorial/historical/cantor1891/Diagonal.lean"))
    for module, title, manuscript in modules:
        data = manuscript.read_bytes()
        target = root.joinpath(*module.split(".")).with_suffix(".lean")
        if target.exists():
            if target.read_bytes() != data:
                raise ValueError(f"Conflicting sources for {module}")
        else:
            generated[target] = data
        if f"import {module}\n" not in lean:
            imports.append(f"import {module}\n")
        if f'[modules."{module}"]' not in toml:
            titles.append(f'[modules."{module}"]\ntitle = '+json.dumps(title, ensure_ascii=False))
            entries.append(f'  "{module}",\n')
    anchor = '"MathBooks" = [\n'
    if toml.count(anchor) != 1:
        raise ValueError("Cannot locate the Verso book order")
    first = '  "MathBooks.Research.F15",\n'
    anchor = anchor+first if anchor+first in toml else anchor
    toml = toml.replace(anchor, anchor+"".join(entries))+"\n"+"\n\n".join(titles)+"\n"
    changes = {index: ("".join(imports)+lean).encode(), config: toml.encode(), **generated}
    try:
        for path, data in changes.items():
            if path in generated:
                with path.open("xb") as handle:
                    handle.write(data)
            else:
                path.write_bytes(data)
        yield
    finally:
        for path, data in changes.items():
            if path.exists() and path.read_bytes() == data:
                if path in original:
                    path.write_bytes(original[path])
                else:
                    path.unlink()


def paragraphs(source):
    """Split only at numbered Verso headings. Keep the Lean commands in place."""
    parts = [[]]

    def equation(match):
        kind = "display" if match[1] == "$$" else "inline"
        return f'<code class="math {kind}">{escape(match[2].strip())}</code>'

    def prose(text):
        # Keep TeX separate so that multiplication and brackets cannot be
        # interpreted as emphasis or links. Escape both prose and equations.
        fragments = []
        start = 0
        for match in FORMULA.finditer(text):
            fragments.append(escape(text[start:match.start()]))
            fragments.append(equation(match))
            start = match.end()
        fragments.append(escape(text[start:]))
        for i in range(0, len(fragments), 2):
            body = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", fragments[i])
            fragments[i] = re.sub(r"\[([^]]+)\]\((https://[^)]+)\)", r'<a href="\2">\1</a>', body)
        return "".join(fragments)

    for i, block in enumerate(re.split(r"/-!(.*?)-/", source, flags=re.S)):
        if not block.strip():
            continue
        if i % 2 == 0:
            parts[-1].append(_listing(block.strip("\n")))
            continue
        for para in re.split(r"\n\s*\n", block.strip()):
            text = " ".join(para.split())
            if CHAPTER.fullmatch(text):
                parts.append([])
            elif text.startswith("# ") and len(parts) == 1:
                continue
            elif text.startswith("#"):
                parts[-1].append(f'<h2>{escape(text.lstrip("# "))}</h2>')
            else:
                parts[-1].append(f"<p>{prose(text)}</p>")
    return ["\n".join(part) for part in parts]


def mathml_chapters(standalone, manuscript):
    """Preserve native MathML and embedded figures while splitting a research edition."""
    html = standalone.read_text(encoding="utf-8")
    body = html[html.index('<h1 id="preface">'):html.index('</body>')]
    blocks = [s.strip("\n") for s in re.split(r"/-!.*?-/", manuscript, flags=re.S) if s.strip()]
    # The standalone book starts after the module import and options.
    code = iter(blocks[1:])
    body, count = re.subn(r'<pre class="lean"><code>.*?</code></pre>',
                          lambda m: _listing(next(code)), body, flags=re.S)
    if count + 1 != len(blocks):
        raise ValueError(f"Stale Lean listings in {standalone}")
    body = re.sub(r'href="#s(\d+)-(\d+)"', r'href="../\1/#s\1-\2"', body)
    intro, *pages = re.split(r'<h1 id="r\d+">.*?</h1>', body, flags=re.S)
    return [_listing(blocks[0]) + intro, *pages]


def proof_directory(source, book):
    """Show the detailed proof map produced by research_finite on book pages."""
    code = book["code"]
    index = source / "proofs.md"
    if not index.is_file():
        return ""
    text = index.read_text(encoding="utf-8")
    if "| Chapter | Declaration | Kind | PDF |" not in text:
        return ""
    html = (source / f"{code}.html").read_text(encoding="utf-8")
    lines = (source / f"{code}.lean").read_text(encoding="utf-8").splitlines()
    rows = re.findall(
        rf"^\| \d+ \| \[([\w'.]+)\]\({code}\.lean#L(\d+)\) \| (\w+) \| "
        rf"\[p\. (\d+)\]\({code}\.pdf#page=\4\) \|$", text, re.M)
    ids = re.findall(r'<pre id="d(\d+)">', html)
    if ids != [str(i) for i in range(len(rows))]:
        raise ValueError(f"Standalone edition and proof index disagree in {code}")
    items = []
    for i, (name, line, kind, page) in enumerate(rows):
        if kind not in ("theorem", "lemma"):
            continue
        if (lines[int(line)-1].split()[:2] != [kind, name]
                or not 1 <= int(page) <= book["length"]):
            raise ValueError(f"Stale proof link for {code}.{name}")
        items.append((name, f'<li><a href="{code}.html#d{i}"><code>{escape(name)}</code></a>'
                      f'<a href="{code}.pdf#page={page}">PDF p. {page}</a>'
                      f'<a href="{SOURCE}{book["folder"]}/{code}.lean#L{line}">Lean ↗</a></li>'))
    if len(items) != book["proofs"]:
        raise ValueError(f"Missing proofs in {code}")
    rows = "".join(row for _, row in sorted(items, key=lambda x: x[0].casefold()))
    return (f'<details class="preface proof-directory"><summary>Browse {len(items)} proofs by name</summary>'
            f'<ul>{rows}</ul></details>')


def c26_support_indexes(out):
    """Provide the parent directories linked by Verso's module breadcrumbs."""
    from library import LinkCheck, write

    modules = out / "MathBooks/Research/C26Support"
    if not modules.is_dir():
        return
    created = []
    # Some segments are namespaces only. A complete module already has a page.
    for folder in [modules, *sorted(p for p in modules.rglob("*") if p.is_dir())]:
        page_path = folder / "index.html"
        if page_path.exists():
            continue
        children = sorted(p for p in folder.iterdir() if p.is_dir())
        if not children:
            raise FileNotFoundError(f"Missing support module in {folder}")
        title = escape(".".join(folder.relative_to(modules.parent).parts))
        links = "".join(f'<li><a href="{escape(p.name)}/">{escape(p.name)}</a></li>'
                        for p in children)
        home = "../" * len(folder.relative_to(out).parts)
        write(page_path, f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} · C26</title>
<style>body{{margin:7vh auto;padding:1.25rem;max-width:48rem;font:18px/1.6 system-ui;
color:#142e40;overflow-wrap:anywhere}}a{{color:#006e62}}h1{{font-size:1.6rem}}
li{{margin:1rem 0}}nav{{display:flex;flex-wrap:wrap;gap:1.2rem}}</style></head>
<body><main><nav><a href="{home}read/research/c26/">Read C26</a>
<a href="{home}MathBooks/Research/C26/">Open Verso</a></nav>
<h1>{title}</h1><p>Supporting modules for the Golden–Thompson inequality in Chapter 20.</p>
<ul>{links}</ul></main></body></html>''')
        created.append(page_path)
    for result in created:
        LinkCheck(result)


def stage(root, out, books):
    from library import LinkCheck, edition_link, jacket, page, research_cards, write
    from reader_art import cover
    guides = []
    for i, book in enumerate(books):
        module, code = book["module"], book["code"]
        source = root / FOLDER / book["folder"]
        guide = editions(book, "")["Read"]
        dest = out / "read" / guide
        guides.append(dest / "index.html")
        title = escape(book["title"])
        origin = out / "MathBooks/Research" / module / "index.html"
        if not origin.is_file():
            raise FileNotFoundError(f"Missing native Verso edition for {module}")
        edition_link(origin, "read/" + guide, "Read the working edition by chapter")
        write(dest / "cover.svg", cover(book, i+1))
        for suffix in ("epub", "lean", "pdf"):
            name = f"{code}.{suffix}"
            shutil.copyfile(source / name, dest / name)
        # Retain previously published single-file editions and their URLs.
        standalone = source / f"{code}.html"
        if standalone.is_file():
            shutil.copyfile(standalone, dest / standalone.name)
            LinkCheck(dest / standalone.name)
        manuscript = (source / (code+".lean")).read_text(encoding="utf-8")
        intro, *chapters = (mathml_chapters(standalone, manuscript) if module in MATHML_BOOKS
                            else paragraphs(manuscript))
        if module == "ATG":
            # The illustrated edition numbers each figure by its chapter.
            art = standalone.read_text(encoding="utf-8")
            for svg, number in re.findall(r'(<svg\b.*?</svg>)<p><strong>Figure (\d+) ·', art, re.S):
                marker = f"<p><strong>Figure {number} ·"
                j = int(number) - 1
                if chapters[j].count(marker) != 1:
                    raise ValueError(f"Missing ATG caption for figure {number}")
                chapters[j] = chapters[j].replace(marker, svg + marker)
        related = ""
        for other in books:
            if other["code"] == code and other["module"] != module:
                label = "Companion" if other.get("companion") else "Main volume"
                href = editions(other, "../../")["Read"]
                related += f'<p class="links">{label} · <a href="{href}">{escape(other["title"])}</a></p>'
        names = book["chapters"]
        if len(chapters) != len(names) or not all(chapters):
            raise ValueError(f"Missing chapter body in {code}")
        note = escape(QUESTIONS.get(module, "Open the introduction for the starting problem and notation."))
        if code == "F15":
            note = "Read all 33 Lean laboratories here. The PDF and EPUB also include the historical readings and essays."
        if code == "F16":
            note = ('Can the least measurable cardinal move? Some arguments about classes, forcing and ordinals are only partly formalized. '
                    '<a href="https://github.com/AItoBit/math-books/blob/main/library/06-research/foundations/'
                    'F16/draft/proof-index.md">Review proof coverage</a>.')

        def toc(current=0):
            rows = []
            for j, name in enumerate(names, 1):
                prefix = "../" if current else ""
                active = ' aria-current="page"' if j == current else ""
                rows.append(f'<li><a href="{prefix}{j}/" data-page="{j}"{active}>'
                            f'<span>{j:02}</span>{escape(name)}</a></li>')
            return '<ol class="chapters">'+"".join(rows)+'</ol>'

        def formats(prefix, chapter=None):
            targets = editions(book, prefix)
            section = f"#r{chapter}" if chapter else ""
            study = (f'<a href="{targets["Read"]}{code}.html{section}">Illustrated reader</a>'
                     if code in {"F18", "F21"} and standalone.is_file() else "")
            if code == "F22" and standalone.is_file():
                anchor = f"#ch{chapter}" if chapter else ""
                study = f'<a href="{targets["Read"]}F22.html{anchor}">Illustrated reader</a>'
            if book.get("companion"):
                anchor = f"#part{chapter}" if code == "ATG" and chapter else section
                study = f'<a href="{targets["Read"]}{code}.html{anchor}">Illustrated reader</a>'
            return (f'<a href="{targets["PDF"]}">PDF</a>'
                    f'<a href="{targets["EPUB"]}" download>EPUB</a>'
                    f'<a href="{targets["Verso"]}">Verso</a>'
                    f'<a href="{targets["Read"]}{code}.lean" download>Lean 4 source</a>'
                    f'<a href="{SOURCE}{book["folder"]}/proofs.md">Proof index ↗</a>{study}')

        def trail(prefix):
            return (f'<nav class="crumbs research-trail" aria-label="Breadcrumb">'
                    f'<a href="{prefix}?level=research">Research</a>'
                    f'<a href="{prefix}{guide}">{code}</a></nav>')

        heading = "Laboratories" if code == "F15" else "Chapters"
        pages = f'{book["length"]} of {book["target"]}' if book["target"] else str(book["length"])
        stats = f'{len(names)} {heading.lower()} · {pages} pages · {book["proofs"]} checked declarations'
        kind = "Companion draft" if book.get("companion") else "Working draft"
        body = f'''<div class="book-info" data-book="{module}">
<div class="large">{jacket(book)}</div><div class="book-main">
<div class="byline">Research · {code} · {kind}</div>
<h1>{title}</h1><p class="count">{stats}</p><p class="blurb">{note}</p>
<div class="links actions"><a class="primary" href="1/">Start reading →</a></div>
<nav class="links references" aria-label="Editions">{formats("../../")}</nav>
{related}
<details class="preface"><summary>Introduction and notation</summary><div class="prose">{intro}</div></details>
{proof_directory(source, book)}
<h2>{heading}</h2>{toc()}</div></div>'''
        write(dest / "index.html", page(book["title"], stats, body, "guide", trail("../../"), 2,
                                        math='class="math ' in intro))
        for j, (name, fragment) in enumerate(zip(names, chapters), 1):
            prev = f'<a rel="prev" href="../{j-1}/">← Previous</a>' if j > 1 else '<a href="../">← Contents</a>'
            nxt = (f'<a rel="next" href="../{j+1}/">Next →</a>' if j < len(names)
                   else '<a href="../../../?level=research">Research library →</a>')
            heading = "Laboratory" if code == "F15" else "Chapter"
            body = f'''<div class="chapter-layout"><aside><a class="book-name" href="../">{title}</a>
<details class="toc" open><summary>Contents</summary><nav aria-label="Chapters">{toc(j)}</nav></details></aside>
<article data-book="{module}" data-number="{j}">
<div class="byline">Research draft · {heading} {j} of {len(names)}</div>
<h1>{escape(name)}</h1><nav class="links chapter-tools" aria-label="Editions">{formats("../../../", j)}</nav>
<div class="prose">{fragment}</div><nav class="pager">{prev}{nxt}</nav></article></div>'''
            write(dest / str(j) / "index.html", page(name, stats, body, "reading", trail("../../../"), 3,
                                                     math='class="math ' in fragment))
        for j in range(1, len(names)+1):
            LinkCheck(dest / str(j) / "index.html")

    # A primary volume can link to a companion staged later in the build.
    for path in guides:
        LinkCheck(path)
    index = out / "read/research/index.html"
    body = f'''<div class="shelf-heading"><div>
<h1>Research drafts</h1>
<p>{len(books)} working editions · Page counts show current length and target where applicable.</p>
<nav class="catalogue-links" aria-label="Research navigation">
<a href="../?level=research">Search books and chapters</a>
<a href="../?level=research&amp;q=companion">Research companions</a>
<a href="../curriculum/?level=research">All research topics</a></nav></div></div>
<ul class="shelf">{"".join(research_cards(books, "../"))}</ul>'''
    write(index, page("Research drafts", "Working editions from the research mathematics catalogue.",
                      body, "library", depth=1))
    LinkCheck(index)
    c26_support_indexes(out)
