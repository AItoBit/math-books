"""Link the verified second-year algebra manuscript to print, Verso and EPUB."""
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from year2 import ROOT, HEADING, inspect, read

MODULE = "AbstractAlgebra"
BASE = ROOT / "Year 2/Semester 1"
EDITION = json.loads((BASE / "algebra/edition.json").read_text(encoding="utf-8"))
PROJECT = """name = "abstract-algebra"
version = "2.0.0"
defaultTargets = ["AbstractAlgebra"]

[[lean_lib]]
name = "AbstractAlgebra"
leanOptions = {doc.verso = true}
"""
README = """# Abstract Algebra

Use the Lean version in lean-toolchain. The manuscript imports only Std.
Run the following commands from this directory.

    lake build
    lake env lean Audit.lean
    lake env leanchecker -v AbstractAlgebra

The first command checks the complete text. The second prints each statement
and its transitive axiom dependencies. The last replays the compiled module.
The online book is at https://aitobit.github.io/math-books/read/abstract-algebra/ .
See verification.json for printed pages, theorem names and source lines.
"""


def verify(deps):
    source = read(MODULE)
    entries = inspect(MODULE, source)
    pdf = (BASE / f"{MODULE}.pdf").read_bytes()
    if sha256(source.encode()).hexdigest() != EDITION["sourceHash"] or \
            sha256(pdf).hexdigest() != EDITION["pdfHash"]:
        raise ValueError("Regenerate the algebra PDF, page map and Verso links together")
    links = list(map(int, re.findall(r"books/AbstractAlgebra\.pdf#page=(\d+)", source)))
    if links != [1, 2, *EDITION["chapters"], EDITION["verification"]]:
        raise ValueError("Inconsistent algebra page links")
    if len(EDITION["proofs"]) != len(entries) or set(EDITION["proofs"]) != {e.name for e in entries}:
        raise ValueError("Unmapped algebra statements")
    bounds = EDITION["chapters"] + [EDITION["verification"]]
    data = {}
    for entry in entries:
        pg = EDITION["proofs"][entry.name]
        if not bounds[entry.lesson - 1] <= pg < bounds[entry.lesson]:
            raise ValueError(f"{entry.name} outside lesson {entry.lesson}")
        data[entry.name] = dict(lesson=entry.lesson, kind=entry.kind, line=entry.line,
                                page=pg, axioms=deps[f"MathBooks.{MODULE}.{entry.name}"])
    titles = dict(HEADING.findall(source))
    if len(titles) != len(EDITION["chapters"]):
        raise ValueError("Missing chapter or chapter link")
    for n in range(1, len(titles)+1):
        if sum(d["lesson"] == n and d["kind"] in {"Exercise", "Workshop"}
               for d in data.values()) < 2:
            raise ValueError(f"Too few solved problems in lesson {n}")
    return titles, data


def package(folder, data):
    """Provide an independent Lean project that needs no Mathlib checkout."""
    prefix = "MathBooks.AbstractAlgebra."
    audit = "import AbstractAlgebra\n\n" + "".join(
        f"#check {prefix}{n}\n#print axioms {prefix}{n}\n" for n in data)
    version = (ROOT / "lean-toolchain").read_text().strip()
    report = dict(toolchain=version, sourceHash=EDITION["sourceHash"], pdfHash=EDITION["pdfHash"],
                  pages=EDITION["pages"], declarations=data)
    raw = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    (folder / "verification.json").write_text(raw, encoding="utf-8")
    (folder / "AbstractAlgebra.lean").write_text(read(MODULE), encoding="utf-8")
    files = {"AbstractAlgebra.lean": read(MODULE), "lean-toolchain": version + "\n",
             "lakefile.toml": PROJECT, "Audit.lean": audit, "README.md": README,
             "verification.json": raw}
    with ZipFile(folder / "AbstractAlgebra.zip", "w") as archive:
        for name, body in files.items():
            archive.writestr(ZipInfo(f"AbstractAlgebra/{name}"), body.encode(), compress_type=ZIP_DEFLATED)


def check_download(folder: Path):
    """Build and replay the actual download without the parent project or Mathlib."""
    with TemporaryDirectory() as work:
        with ZipFile(folder / "AbstractAlgebra.zip") as archive:
            archive.extractall(work)
        cwd = Path(work) / MODULE
        subprocess.run(["lake", "build"], cwd=cwd, check=True)
        checks = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=cwd,
                                encoding="utf-8", stdout=subprocess.PIPE, check=True)
        names = re.findall(r"^'MathBooks\.AbstractAlgebra\.(\w+)' ", checks.stdout, re.M)
        if sorted(names) != sorted(EDITION["proofs"]):
            raise ValueError("Missing or repeated proof in the standalone audit")
        subprocess.run(["lake", "env", "leanchecker", "-v", MODULE], cwd=cwd, check=True)
        print(f"Abstract Algebra · {len(names)} standalone declarations checked and replayed")


def stage(out: Path, deps):
    titles, data = verify(deps)
    folder = out / "verification" / MODULE
    folder.mkdir(exist_ok=True, parents=True)
    package(folder, data)
    check_download(folder)
    reader = "../../read/abstract-algebra/"
    page = ['<!doctype html><html lang="en"><meta charset="utf-8">',
            '<meta name="viewport" content="width=device-width, initial-scale=1">',
            '<title>Proof index · Abstract Algebra</title><link rel="stylesheet" href="../../books.css">',
            '<main class="proof-index"><a href="../../read/abstract-algebra/">← Abstract Algebra</a>',
            '<h1>Proof index</h1>',
            f'<p>{len(data)} statements in Lean 4 and Std. Each row links to the exact declaration '
            'and its printed proof. The final column lists the transitive axioms Lean reports. '
            'A calculation on clock representatives has that domain. The first cohomology '
            'argument concerns a quotient set. Neither illustrations nor English prose are '
            'certified by the compiler.</p>',
            '<p><a href="AbstractAlgebra.zip">Download standalone project</a> · '
            '<a href="AbstractAlgebra.lean" download>Lean source</a> · '
            '<a href="verification.json">Verification data</a></p>']
    for i, title in titles.items():
        page += [f'<h2 id="chapter-{i}"><a href="{reader}{i}/">{i}. {escape(title)}</a></h2>',
                 '<table><thead><tr><th>Kind</th><th>Lean statement</th><th>PDF page</th>'
                 '<th>Axioms</th></tr></thead><tbody>']
        for name, d in data.items():
            if d["lesson"] != int(i):
                continue
            url = f'https://github.com/AItoBit/math-books/blob/main/MathBooks/{MODULE}.lean#L{d["line"]}'
            pg = d["page"]
            ax = ", ".join(d["axioms"]) or "None"
            page.append(f'<tr id="{name}"><td>{d["kind"]}</td><td><a href="{url}"><code>{name}</code>'
                        f'</a></td><td><a href="../../books/{MODULE}.pdf#page={pg}">{pg}</a></td>'
                        f'<td>{ax}</td></tr>')
        page.append('</tbody></table>')
    page.append('</main></html>')
    (folder / "index.html").write_text("\n".join(page), encoding="utf-8")
    path = out / "MathBooks" / MODULE / "index.html"
    html = re.sub('<!-- algebra:start -->.*?<!-- algebra:end -->', '',
                  path.read_text(encoding="utf-8"), flags=re.S)

    def prepend(match):
        i = match[1]
        nav = (f'<nav class="study-nav"><a href="verification/{MODULE}/#chapter-{i}">Proof index</a>'
               f'<a href="read/abstract-algebra/{i}/">Practice with hints</a></nav>')
        if i in EDITION["figures"]:
            name = f"AbstractAlgebra-{i}.svg"
            shutil.copyfile(BASE / "algebra" / name, out / "books" / name)
            caption = escape(EDITION["figures"][i])
            nav += (f'<figure class="study-figure"><img src="books/{name}" alt="{caption}">'
                    f'<figcaption>Figure {i}. {caption}</figcaption></figure>')
        return match[0] + '<!-- algebra:start -->' + nav + '<!-- algebra:end -->'

    html, count = re.subn(r'<h2\b[^>]*>(\d+)\. [^<]+</h2>', prepend, html)
    if count != len(titles):
        raise ValueError(f"Incomplete Verso chapter navigation ({count})")
    path.write_text(html, encoding="utf-8")


def check_reader(chapters):
    entries = inspect(MODULE, read(MODULE))
    for n, section in enumerate(chapters, 1):
        items = [e for e in entries if e.lesson == n]
        problems = sum(e.kind in {"Exercise", "Workshop"} for e in items)
        if any(section.count(f'class="{role}"') != problems for role in ["hint", "solution"]):
            raise ValueError(f"Missing algebra hint or solution in {n}")
        if any(f"theorem {e.name} " not in section and f"theorem {e.name}\n" not in section
               for e in items):
            raise ValueError(f"Missing algebra declaration in {n}")
        if str(n) in EDITION["figures"] and f"AbstractAlgebra-{n}.svg" not in section:
            raise ValueError(f"Missing algebra figure in {n}")
