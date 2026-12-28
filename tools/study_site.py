"""Add print navigation and the checked declaration index to Verso's own pages."""
from hashlib import sha256
from html import escape
import json
import re
import shutil
from zipfile import ZipFile

from third_year_figures import plates, svg
from year3_download import package as build_download
from third_year import ROOT


def declaration_lines(source):
    """Match third_year.inventory, keeping physical line numbers for GitHub links."""
    code = re.sub(r"/-.*?-/", lambda h: "\n" * h[0].count("\n"), source, flags=re.S)
    code = re.sub(r"--.*", "", code)
    return {h[1]: i for i, line in enumerate(code.splitlines(), 1)
            if (h := re.match(r"^(?:theorem|lemma)\s+([^\s(:{]+)", line))}


def stage_courses(out, data):
    books = data["books"]
    study = out / "study/Year3"
    (study / "MathBooks").mkdir(parents=True, exist_ok=True)
    package = study / "Year3_Study_Project.zip"
    build_download(package,data)
    with ZipFile(package) as archive:
        (study / "index.html").write_bytes(archive.read("Year3/Year3_Study.html"))
        recorded = json.loads(archive.read("Year3/axioms.json"))
        expected = {"MathBooks." + n: a for n, a in recorded.items()}
        if expected != data["axioms"]:
            different = {k: data["axioms"].get(k) for k in sorted(expected.keys() | data["axioms"].keys())
                         if expected.get(k) != data["axioms"].get(k)}
            raise ValueError(f"The study reader has stale axiom reports. Lean returned {different}")
        if json.loads(archive.read("Year3/Loops-constructions.json")) != data["constructions"]:
            raise ValueError("Refresh the Loops constructions in the study project")
        for m in books:
            file = "MathBooks/" + m + ".lean"
            raw = archive.read("Year3/" + file)
            if raw.decode().splitlines() != (ROOT / file).read_text(encoding="utf-8").splitlines():
                raise ValueError("The study reader has stale code for " + m)
            (study / file).write_bytes(raw)
    proof_dir = out / "verification"
    proof_dir.mkdir(exist_ok=True)
    (out / "books").mkdir(exist_ok=True)
    shutil.copyfile(ROOT / ".lake/build/third-year.json", proof_dir / "results.json")
    page = ['<!doctype html><html lang="en"><meta charset="utf-8">',
            '<meta name="viewport" content="width=device-width,initial-scale=1">',
            '<title>Proof index · Year 3</title><link rel="stylesheet" href="../books.css">',
            '<main class="proof-index"><a href="../">← Math Books</a>',
            '<h1>Proof index</h1>',
            f'<p>Lean checked {len(data["axioms"])} named results in {len(books)} volumes. '
            'The list for each result shows the foundational axioms reported by Lean. '
            'Prose, figures and definitions are outside this count.</p>',
            f'<p><code>{escape(data["toolchain"])}</code> · '
            f'<a href="https://github.com/leanprover-community/mathlib4/tree/{data["mathlib"]}">Mathlib revision</a> · '
            '<a href="results.json">Download the report</a></p>',
            '<p>To reproduce the checks, run <code>lake build</code> and then '
            '<code>python tools/third_year.py</code> in the repository root.</p>']
    page.append('<nav>' + ' · '.join(f'<a href="#{m}">{escape(b["title"])}</a>'
                                    for m,b in books.items()) + '</nav>')
    for m, book in books.items():
        dest = out / "MathBooks" / m / "index.html"
        html = dest.read_text(encoding="utf-8")
        # Verso can reuse cached HTML on a second build. Replace only our own markup.
        html = re.sub(r'<!-- year3:start -->.*?<!-- year3:end -->', '', html, flags=re.S)
        chapters = book["chapters"]
        route = json.loads((ROOT / "tools/print-map" / (m + ".json")).read_text())
        pdf = ROOT / f'Year 3/Semester {book["semester"]}' / (m + ".pdf")
        source = (ROOT / "MathBooks" / (m + ".lean")).read_text(encoding="utf-8")
        if (sha256(pdf.read_bytes()).hexdigest() != route["pdf"] or
                sha256(source.encode()).hexdigest() != route["source"] or
                len(route["chapters"]) != len(chapters)):
            raise ValueError(f"Regenerate {m} with tools/print_courses.py")
        if m == "Loops":
            for key, group in (("theorems", "names"), ("constructions", "constructions")):
                listed = [n for c in chapters for n in c[group]]
                if list(route[key]) != listed or not all(1 < p < route["index"] for p in route[key].values()):
                    raise ValueError("Refresh the Loops declaration map")
        shutil.copyfile(pdf, out / "books" / pdf.name)
        diagrams = plates(m)
        for key, _, _ in diagrams.values():
            (out / "books" / (key + ".svg")).write_text(svg(key), encoding="utf-8")
        lines = declaration_lines(source)
        if "declarations" in route and set(route["declarations"]) != set(lines):
            raise ValueError(f"Refresh the print index for {m}")
        page.append(f'<h2 id="{m}">{escape(book["title"])}</h2>')

        def link(n, text):
            return f'<a href="books/{m}.pdf#page={n}">{text}</a>'

        def section(n):
            return f'MathBooks/{m}/?chapter={n}'

        controls = ('<nav class="study-nav" aria-label="Study tools">' +
                    link(1,"Read the PDF") + f'<a href="study/Year3/#{m}/0">Study mode</a>' +
                    f'<a href="verification/#{m}">Proof index</a>' +
                    link(route["index"],"Printed index") + link(route["pages"],"Verification") +
                    '</nav>')
        # Insert only into headings generated by Verso. Keep its IDs and proof-state DOM.
        html, count = re.subn(r"</h1>", lambda h: h[0] + "<!-- year3:start -->" + controls + "<!-- year3:end -->", html, count=1)
        if count != 1:
            raise ValueError(f"Missing book heading in {m}")
        current = iter(enumerate(chapters,1))

        def annotate(match):
            i, ch = next(current)
            pg = route["chapters"][i-1]
            page.append(f'<h3 id="{m}-{i}"><a href="../{section(i)}">{i}. '
                        f'{escape(ch["heading"])}</a></h3><dl>')
            for n in ch["names"]:
                deps = data["axioms"]["MathBooks."+m+"."+n]
                lookup = ""
                if "declarations" in route or m == "Loops":
                    print_page = route["theorems" if m == "Loops" else "declarations"][n]
                    lookup = (f' · <a href="../books/{m}.pdf#page={print_page}">p. {print_page}</a>'
                              f' · <a href="https://github.com/AItoBit/math-books/blob/main/MathBooks/{m}.lean#L{lines[n]}">Lean L{lines[n]}</a>')
                page.append(f'<dt id="{m}-{escape(n)}"><code>{escape(n)}</code>{lookup}</dt>'
                            f'<dd>{", ".join(deps) or "None"}</dd>')
            page.append("</dl>")
            if "notes" in route:
                end = route["chapters"][i] if i < len(chapters) else route["index"]
                page.append('<details><summary>Scope by printed page</summary><ul>')
                for pos in range(pg,end):
                    note = escape(route["notes"][str(pos)])
                    page.append(f'<li><a href="../books/{m}.pdf#page={pos}">p. {pos}</a> · {note}</li>')
                page.append('</ul></details>')
            resources = (f'<nav class="study-nav" aria-label="Chapter {i}">' +
                         link(pg,f"Page {pg}") + f'<a href="verification/#{m}-{i}">'
                         f'{len(ch["names"])} results</a></nav>')
            if i in diagrams:
                key, title, desc = diagrams[i]
                resources += (f'<figure class="study-figure"><img src="books/{key}.svg" '
                              f'alt="{escape(title)}"><figcaption>{escape(desc)}</figcaption></figure>')
            if ch.get("constructions"):
                page.append("<h4>Constructions checked separately</h4><dl>")
                for name in ch["constructions"]:
                    deps = data["constructions"]["MathBooks.Loops." + name]
                    page.append(f'<dt><code>{escape(name)}</code></dt><dd>{", ".join(deps) or "None"}</dd>')
                page.append("</dl>")
            return match[0] + "<!-- year3:start -->" + resources + "<!-- year3:end -->"

        html,count = re.subn(r"</h2>", annotate, html)
        if count != len(chapters):
            raise ValueError(f"Missing chapters in {m}")
        dest.write_text(html,encoding="utf-8")
    (proof_dir / "index.html").write_text("\n".join(page+['</main></html>']),encoding="utf-8")
