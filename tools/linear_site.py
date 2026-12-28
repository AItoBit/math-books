"""Publish the reading routes, diagrams and per-chapter proof index for Linear Algebra."""
from html import escape
import re
import shutil

ROUTES = [
    ("First pass", "Arithmetic and coordinates", "0 1 2 3 4 5 6 8 11 12 13 14 16 17 31 33"),
    ("Proof course", "Linear combinations and elementary elimination", "11 12 13 14 15 16 17 19 20 25 28 30 37"),
    ("Geometry and physics", "Linear maps, bases and eigenvectors", "31 32 33 36 37 38 39 45 58 74 79 109"),
    ("Abstract algebra", "Kernels, dimensions and polynomial arithmetic", "19 20 26 28 29 30 41 42 43 46 47 49 50 86"),
    ("Scientific computing", "Matrix products, inverses and the Euclidean norm", "9 10 34 35 39 51 61 62 65 66 67 69 70 96 113"),
    ("AI and GPU compilers", "Coordinates, differentiation and real arithmetic", "6 7 18 35 39 60 77 80 90 105 116 117 118 119"),
    ("Lean 4", "Familiarity with algebraic notation", "0 1 2 4 8 11 16 17 19 25 28 37 46 85 90 120"),
]


def stage(out, report):
    from check_linear import AUDIT, DIR, EDITION, COUNT, MODULE, chapters
    dest = out / "verification" / MODULE
    dest.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(AUDIT, dest / "verification.json")
    results = report["declarations"]
    titles = {n: title for n, title, _ in chapters(MODULE, COUNT)}
    counts = report["items"]
    page = ['<!doctype html><html lang="en"><meta charset="utf-8">',
            '<meta name="viewport" content="width=device-width,initial-scale=1">',
            '<title>Proof index · Linear Algebra</title><link rel="stylesheet" href="../../books.css">',
            '<main class="proof-index"><a href="../../read/linear-algebra/">← Linear Algebra</a>',
            '<h1>Proof index</h1>',
            f'<p>Lean checked {len(results):,} named declarations for {counts["Theorem"]} theorems, '
            f'{counts["Lemma"]} lemmas, {counts["Example"]} examples and {counts["Exercise"]} exercises. '
            'Each entry links to the exact '
            'statement in the Lean source and the page where the listing begins. The dependencies '
            'come from <code>#print axioms</code>. Scope notes in the book identify special cases '
            'and hypotheses. Lean checks the formal statements. The interpretation of a model '
            'and its relation to the prose require separate review.</p>',
            '<p><a href="verification.json">Download the report and checksums</a> · '
            '<a href="../../books/LinearAlgebra.pdf#page='+str(EDITION["verification"])+'">'
            'How to reproduce the checks</a></p>']
    page.extend([
        '<p><a href="workshop.html">Further problems on rank and linear maps</a> · '
        '17 supplementary declarations, listed separately.</p>',
        '<h2>Reproduce the check</h2>',
        f'<p>{escape(report["toolchain"])} · Mathlib <code>{report["revisions"]["mathlib"]}</code>. '
        'Verso renders the source. Lean checks the declarations in that source.</p>',
        '<pre>git clone https://github.com/AItoBit/math-books.git\ncd math-books\n'
        'lake exe cache get\nlake build MathBooks.LinearAlgebra\npython3 tools/check_linear.py</pre>',
        '<table><thead><tr><th>Kind</th><th>Numbered items</th><th>Lean declarations</th>'
        '<th>Supporting proofs</th></tr></thead><tbody>',
    ])
    for role, count in counts.items():
        proofs = [v for v in results.values() if v["role"] == role]
        page.append(f'<tr><th>{role}</th><td>{count}</td><td>{len(proofs)}</td>'
                    f'<td>{sum(v["auxiliary"] for v in proofs)}</td></tr>')
    page.append('</tbody></table><p>Supporting proofs are included in the declaration count. '
                'Parts 5–12 introduce selected results. The audit covers the exact formal statements '
                'listed below. A mention of a broader result does not certify it.</p>')
    source = "https://github.com/AItoBit/math-books/blob/main/MathBooks/LinearAlgebra.lean"
    figures = EDITION["figures"]
    for n, title in titles.items():
        page.append(f'<h2 id="chapter-{n}"><a href="../../read/linear-algebra/{n}/">'
                    f'{n}. {escape(title)}</a></h2><dl>')
        for name, row in results.items():
            if row["chapter"] == n:
                role, item = row["role"], row["item"]
                anchor = f"{role.lower()}-{item}"
                where = EDITION["statements"][f"{role} {item}"]
                answer = ""
                if role == "Exercise":
                    solution = EDITION["problems"][item]["solution"]
                    answer = f'<a href="../../books/LinearAlgebra.pdf#page={solution}">Solution p. {solution}</a> · '
                page.append(f'<dt id="decl-{name}"><a href="{source}#L{row["line"]}"><code>{escape(name)}</code></a></dt>'
                            f'<dd><a href="../../read/linear-algebra/{n}/#{anchor}">{role} {item}</a> · {row["group"]} · '
                            f'<a href="../../books/LinearAlgebra.pdf#page={where}">Statement p. {where}</a> · {answer}'
                            f'{"Supporting proof · " if row["auxiliary"] else ""}<a href="../../books/LinearAlgebra.pdf#page={row["page"]}">'
                            f'Lean p. {row["page"]}</a> · {", ".join(row["axioms"]) or "No axioms"}</dd>')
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
                           if i != "0" else '<a href="read/linear-algebra/#foundations" title="Logic and notation">0</a>'
                           for i in stops.split())
        routes.append(f'<p><strong>{name}</strong> · {background}<br>{links}</p>')
    html = html.replace("</h1>", "</h1>" + wrap("".join(routes)), 1)

    def annotate(match):
        n = match[1]
        tools = (f'<nav class="study-nav" aria-label="Chapter {n}">'
                 f'<a href="verification/LinearAlgebra/#chapter-{n}">Proof index</a>'
                 f'<a href="read/linear-algebra/{n}/">Practice with hints</a></nav>')
        parts = {"13": 1, "17": 2, "18": 7, "84": 10, "92": 11, "93": 12, "116": 13}
        if n in parts:
            tools += (f'<p><a href="verification/LinearAlgebra/workshop.html#part-{parts[n]}">'
                      'Further problems on rank and linear maps · English solutions and Lean proofs</a></p>')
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


def reader_sections(folder, intro, parts):
    """Keep local hypotheses with each proof, and make each chapter a Lean file."""
    from check_linear import SOURCE, EDITION
    from html import unescape
    from reader_text import _listing

    manuscript = SOURCE.read_text(encoding="utf-8")
    front, *blocks = re.split(r"(?m)(?=^/-!\n## \d+\. )", manuscript)
    header = front.split("/-!", 1)[0]
    if len(blocks) != len(parts):
        raise ValueError("Check Linear Algebra chapter boundaries")
    # The Verso renderer emits section openers and individual variable commands
    # but omits section closers. Restore the exact local context from the source.
    pattern = re.compile(r'<details class="lean"><summary>[^<]+</summary>'
                         r'<pre><code>(.*?)</code></pre></details>', re.S)
    intro = pattern.sub("", intro).strip()
    intro = re.sub(r'<h3[^>]*>Chapter 0 · ', '<h3 id="foundations">Chapter 0 · ', intro)
    bindings = {}
    for scoped in re.findall(r"^section\n(.*?)\nend$", manuscript, re.M | re.S):
        context = "\n".join(re.findall(r"^variable .+$", scoped, re.M))
        for name in re.findall(r"^theorem (\w+)", scoped, re.M):
            bindings[name] = context

    def with_context(name, code):
        if context := bindings.get(name):
            return f"section\n{context}\n\n{code}\nend"
        return code

    # These workshops use earlier results. Carry their original proofs into
    # the file so that students need only the pinned Mathlib environment.
    earlier = {
        17: ["dimensionOfPair", "coordinateDimension"],
        30: ["eigMembership", "opEigenvalueExists"],
        35: ["expandNormSum", "projectionRange"],
        39: ["orthogonalCoordinates", "realSpectralBasis"],
    }
    enriched = []
    for n, (part, block) in enumerate(zip(parts, blocks), 1):
        block = block.split("end MathBooks.LinearAlgebra", 1)[0].strip()
        chapter = f"MathBooks.LinearAlgebra.Chapter{n}"
        target = folder / str(n) / "Chapter.lean"
        target.parent.mkdir(parents=True, exist_ok=True)
        text = header.replace("namespace MathBooks.LinearAlgebra", "namespace " + chapter)
        if n in earlier:
            text += "-- Results from earlier chapters\n"
            for name in earlier[n]:
                found = re.search(r"^theorem " + name + r"\b.*?(?=\n\n)", manuscript, re.S | re.M)
                if not found:
                    raise ValueError(f"Missing prerequisite {name}")
                text += with_context(name, found[0]) + "\n\n"
        # Standalone downloads need their own root heading for doc.verso.
        text += f"/-!\n# Linear Algebra · Chapter {n}\n-/\n\n"
        text += block.replace("](books/", "](https://aitobit.github.io/math-books/books/")
        target.write_text(text + f"\n\nend {chapter}\nend\n", encoding="utf-8")
        seen = []

        def listing(match):
            code = unescape(match[1])
            if code == "section" or code.startswith("variable "):
                return ""
            name = code.split()[1]
            if not code.startswith("theorem ") or code not in block:
                raise ValueError(f"Unexpected listing in chapter {n}")
            seen.append(name)
            return _listing(with_context(name, code))

        part = pattern.sub(listing, part)
        if seen != re.findall(r"^theorem (\w+)", block, re.M):
            raise ValueError(f"Check proof listings in chapter {n}")
        count = part.count('class="exercise"')
        if re.findall(r"<strong>Exercise (\d+\.\d+)\.</strong>", part) != [
                f"{n}.{i}" for i in range(1, count+1)]:
            raise ValueError(f"Check printed and online exercise numbers in chapter {n}")
        if not count or any(part.count(f'class="{role}"') != count for role in ("hint", "solution")):
            raise ValueError(f"Check hints and solutions in chapter {n}")
        enriched.append(part)
    if sum(p.count('class="lean"') for p in enriched) != len(EDITION["declarations"]):
        raise ValueError("Check the number of online proofs")
    return intro, enriched

def reading_links(prose, chapter):
    """Keep the paperback, checked declaration and reader on the same numbered item."""
    from check_linear import EDITION
    seen = set()

    def annotate(match):
        role, number = match.groups()
        key = f"{role} {number}"
        if key in seen or key not in EDITION["statements"]:
            raise ValueError(f"Unknown or repeated statement {key}")
        seen.add(key)
        page = EDITION["statements"][key]
        link = f'<a href="../../../books/LinearAlgebra.pdf#page={page}">p. {page}</a>'
        if role == "Exercise":
            answer = EDITION["problems"][number]["solution"]
            link += f' · <a href="../../../books/LinearAlgebra.pdf#page={answer}">Solution p. {answer}</a>'
        slug = f"{role.lower()}-{number}"
        head = match[0].replace("<p ", f'<p id="{slug}" ', 1)
        return head + f'<span class="print-links">{link}</span>'

    prose = re.sub(r'<p class="[a-z]+"><strong>(Theorem|Lemma|Example|Exercise) (\d+\.\d+)\.</strong>',
                   annotate, prose)
    expected = {key for key in EDITION["statements"] if key.split()[1].startswith(f"{chapter}.")}
    if seen != expected:
        raise ValueError(f"Missing reader anchors in chapter {chapter}: {expected ^ seen}")
    # Keep question numbers stable across the reader, print edition and proof records.
    numbers = sorted((key.split()[1] for key in seen if key.startswith("Exercise ")),
                     key=lambda number: int(number.split(".")[1]))
    links = []
    for pos, number in enumerate(numbers):
        label = number
        if chapter in {3, 4, 5, 10, 23, 32, 40} or chapter >= 41:
            if pos == 0:
                label += " · Diagnostic"
            elif pos == len(numbers)-1:
                label += " · Transfer"
        links.append(f'<a href="#exercise-{number}">{label}</a>')
    prose = ('<details class="page-list"><summary>Jump to an exercise · '
             f'{len(links)} problems</summary><nav class="links" aria-label="Exercises">'
             + " ".join(links) + "</nav></details>" + prose)
    return re.sub(r'<summary>Lean 4 · (\w+)</summary>',
                  r'<summary>Lean 4 · \1</summary><a class="proof-record" '
                  r'href="../../../verification/LinearAlgebra/#decl-\1">View proof record</a>', prose)
