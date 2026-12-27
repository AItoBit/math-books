"""Add print navigation and the checked declaration index to Verso's own pages."""
from hashlib import sha256
from html import escape
import json
import re
import shutil
from zipfile import ZipFile

from third_year_figures import EXTRA, FIGURES, svg
from third_year import ROOT
from fourier_figures import PANELS
from loops_figures import PANELS as LOOPS_PANELS


def stage_courses(out, data):
    books = data["books"]
    study = out / "study/Year3"
    (study / "MathBooks").mkdir(parents=True, exist_ok=True)
    package = ROOT / "Year 3/Year3_Study_Project.zip"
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
    shutil.copyfile(package, study / package.name)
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
        (out / "books" / (m + ".svg")).write_text(svg(m),encoding="utf-8")
        figure, caption, desc = FIGURES[m]
        if m in EXTRA:
            (out / "books" / (m + "Panel.svg")).write_text(svg(m+"Panel"),encoding="utf-8")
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
                page.append(f'<dt><code>{escape(n)}</code></dt><dd>{", ".join(deps) or "None"}</dd>')
            page.append("</dl>")
            if ch.get("constructions"):
                page.append("<h4>Constructions checked separately</h4><dl>")
                for name in ch["constructions"]:
                    deps = data["constructions"]["MathBooks.Loops." + name]
                    page.append(f'<dt><code>{escape(name)}</code></dt><dd>{", ".join(deps) or "None"}</dd>')
                page.append("</dl>")
            resources = (f'<nav class="study-nav" aria-label="Chapter {i}">' +
                         link(pg,f"Page {pg}") + f'<a href="verification/#{m}-{i}">'
                         f'{len(ch["names"])} results</a></nav>')
            if m == "Fourier" and i in PANELS:
                label, description = PANELS[i]
                filename = f"FourierCh{i}.svg"
                (out / "books" / filename).write_text(svg(f"FourierCh{i}"), encoding="utf-8")
                resources += (f'<figure class="study-figure"><img src="books/{filename}" '
                              f'alt="{escape(label)}"><figcaption>{escape(description)}</figcaption></figure>')
            if m == "Loops" and i in LOOPS_PANELS:
                title, description = LOOPS_PANELS[i]
                filename = f"LoopsCh{i}.svg"
                (out / "books" / filename).write_text(svg(filename[:-4]), encoding="utf-8")
                resources += (f'<figure class="study-figure"><img src="books/{filename}" '
                              f'alt="{escape(title)}"><figcaption>{escape(description)}</figcaption></figure>')
            if i == figure:
                resources += (f'<figure class="study-figure"><img src="books/{m}.svg" '
                              f'alt="{escape(caption)}"><figcaption>{escape(desc)}</figcaption></figure>')
            if m in EXTRA and i == EXTRA[m][0]:
                resources += (f'<figure class="study-figure"><img src="books/{m}Panel.svg" '
                              f'alt="{escape(EXTRA[m][1])}"><figcaption>{escape(EXTRA[m][2])}</figcaption></figure>')
            return match[0] + "<!-- year3:start -->" + resources + "<!-- year3:end -->"

        html,count = re.subn(r"</h2>", annotate, html)
        if count != len(chapters):
            raise ValueError(f"Missing chapters in {m}")
        dest.write_text(html,encoding="utf-8")
    (proof_dir / "index.html").write_text("\n".join(page+['</main></html>']),encoding="utf-8")
