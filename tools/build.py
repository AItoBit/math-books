"""Build the Verso edition and stage the course PDFs and study readers for offline reading."""

from base64 import b64decode
from hashlib import sha256, sha512
from zipfile import ZipFile
from html.parser import HTMLParser
from io import BytesIO
from pathlib import Path
import re
import os
import shutil
import subprocess
import tarfile
from urllib.request import urlopen
from urllib.parse import urlsplit
import year4
import sampling_site
import algebraic_topology
import functional_analysis
import check_linear
import first_courses
import first_site
import first_year
import statistics_site
import operators
import check_discrete
import discrete_site
import physics
import linear_site
import catalog
import library
import research_reader

import year2
import manifolds_site
import algebra_site
import finite_site
import complex_site
import third_year
from reader_catalog import PREVIEW_MODULES
from study_site import stage_courses
import json

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake/build/literate-html"
PDFJS = "5.6.205"
INTEGRITY = ("tlUj+2IDa7G1SbvBNN74UHRLJybZDWYom+k6p5KIZl7huBvsA4APi6mKL+zCxd3t"
             "LjN5hOOEE9Tv7VdzO88pfg==")

# Module, original repository file, number of pages, number of main sections.
BOOKS = {
    "Discrete": ("Discrete_Mathematics_with_Lean_4.pdf", json.loads(check_discrete.MAP.read_text(encoding="utf-8"))["pages"], 15),
    "LinearAlgebra": ("Linear_Algebra.pdf", check_linear.EDITION["pages"], check_linear.COUNT),
    "RealAnalysis": ("One_Variable_Real_Analysis.pdf", 273, 16),
    "Statistics": ("Statistics_with_Lean_4.pdf", 256, 17),
    "StatisticsPractice": ("Statistics_Practice.pdf", 42, 17),
    "Calculus": ("Calculus_II_Lean4.pdf", 216, 15),
    "CalculusPractice": ("Calculus_II_Practice.pdf", 18, 15),
    "Geometry": ("Geometry_in_Lean_4.pdf", first_courses.info("Geometry")["pages"], 8),
    "Operators": ("Linear_Algebra_with_Lean4.pdf", 260, 9),
    "Physics": ("Physics_in_Lean.pdf", physics.PAGES, 48),
    "Manifolds": ("Manifolds.pdf", json.loads(manifolds_site.MAP.read_text(encoding="utf-8"))["pages"], 26),
    "AbstractAlgebra": ("AbstractAlgebra.pdf", algebra_site.EDITION["pages"], 18),
    "FiniteProbability": ("FiniteProbability.pdf", finite_site.EDITION["pages"], len(finite_site.EDITION["chapters"])),
    "ComplexPlane": ("ComplexPlane.pdf", 42, 24),
    "NumericalLinearAlgebra": ("NumericalLinearAlgebra.pdf", 20, 15),
    "LinearOptimization": ("LinearOptimization.pdf", 55, 25),
    "AlgebraicTopology": ("AlgebraicTopology_Lean4.pdf", 231, 24),
    "FunctionalAnalysis": ("FunctionalAnalysis_Lean4.pdf", functional_analysis.PAGES, functional_analysis.CHAPTERS),
    "NonlinearDynamics": ("NonlinearDynamics_Lean4.pdf", 161, 15),
    "SamplingTechniques": ("SamplingTechniques_Lean4.pdf", 128, 13),
}

# Only stage the reviewed reader and its matching source from each pinned archive.
STUDY = {
    "AlgebraicTopology": "62fde9b2a8afa777c638af856d847c8de86bf6154b6a62eeb37b37fc1c2d50f2",
    "FunctionalAnalysis": "87bdfaa6ee756248612836418b10e335316e91855c76c188750730b1516698c5",
    "NonlinearDynamics": "72f19d703a738c2088919e23f13b92ee4034bd549a9db7dc5d0a171818e2b1ad",
    "SamplingTechniques": "5789283c4227e066636b786256ca39864343d09c6bb5d8b8de5e4863bfc67d44",
}



def stage_reader():
    """Cache a pinned Mozilla PDF.js distribution. Never run npm install scripts."""
    cache = ROOT / ".lake" / f"pdfjs-{PDFJS}.tgz"
    url = f"https://registry.npmjs.org/pdfjs-dist/-/pdfjs-dist-{PDFJS}.tgz"
    if cache.exists():
        data = cache.read_bytes()
    else:
        with urlopen(url, timeout=90) as response:
            data = response.read()
    if sha512(data).digest() != b64decode(INTEGRITY):
        raise ValueError(f"Unexpected PDF.js package digest. Check {cache}")
    if not cache.exists():
        cache.write_bytes(data)
    with tarfile.open(fileobj=BytesIO(data), mode="r:gz") as archive:
        for entry in archive:
            name = entry.name.removeprefix("package/")
            if not entry.isfile() or not re.fullmatch(
                r"LICENSE|build/pdf(?:\.worker)?\.min\.mjs|(?:wasm|standard_fonts)/[\w.-]+", name
            ):
                continue
            target = OUT / "pdfjs" / name
            target.parent.mkdir(exist_ok=True, parents=True)
            target.write_bytes(archive.extractfile(entry).read())


def stage_sources():
    books = OUT / "books"
    books.mkdir(parents=True, exist_ok=True)
    history = ROOT / "library/06-research/foundations/F15/draft"
    shutil.copyfile(history / "print/F15.pdf", books / "F15.pdf")
    shutil.copyfile(history / "F15.epub", books / "F15.epub")
    shutil.copyfile(ROOT / "MathBooks/Research/F15.lean", books / "F15.lean")
    for module, (filename, _, _) in BOOKS.items():
        year = 2 if module in year2.SEMESTERS else (4 if module in STUDY or module in year4.COURSES else 1)
        source, = ROOT.glob(f"Year {year}/Semester */{filename}")
        shutil.copyfile(source, books / f"{module}.pdf")
        if module in STUDY:
            archive = source.with_name(f"{module}_Project.zip")
            if sha256(archive.read_bytes()).hexdigest() != STUDY[module]:
                raise ValueError(f"Check the updated course package for {module}")
            target = OUT / "study" / module
            target.mkdir(parents=True, exist_ok=True)
            with ZipFile(archive) as project:
                lean = project.read(f"{module}/Reading.lean" if module == "NonlinearDynamics" else f"{module}/{module}.lean")
                html = project.read(f"{module}/{module}_Study.html").decode("utf-8")
            # A chapter or exercise can open at its corresponding PDF page.
            start = "present(8,false);"
            if html.count(start) != 1:
                raise ValueError(f"Unexpected study entry point for {module}")
            html = html.replace(start, (
                "const requestedPage=Number(new URLSearchParams(location.search).get('page'));"
                "present(byPage(requestedPage)?requestedPage:8,false);"
            ))
            (target / "index.html").write_text(html, encoding="utf-8")
            (target / f"{module}.lean").write_bytes(lean)
        if module in year4.COURSES:
            shutil.copyfile(year4.SEMESTER / "figures" / f"{module}.svg", books / f"{module}.svg")
    shutil.copyfile(ROOT / ".lake/build/year4-axioms.json", OUT / "year4-axioms.json")
    # Refresh the theme even on versions of Lake that cache extra static files.
    for name in ("books.css", "reader.js"):
        shutil.copyfile(ROOT / "web" / name, OUT / name)


class Links(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.links = []
        self.feed(path.read_text(encoding="utf-8"))

    def handle_starttag(self, tag, attrs):
        if tag == "a":
            self.links.append(dict(attrs).get("href", ""))


def check_loop_listings(out, chapters):
    """Require the checked declarations in the code of each published chapter."""
    import reader_text

    root = out / "read/loops"
    # Parse the actual Verso commands, excluding hover text and tactic states.
    _, *verso = reader_text.sections(out / "MathBooks/Loops/index.html")
    with ZipFile(root / "Loops.epub") as epub:
        for i, (chapter, fragment) in enumerate(zip(chapters, verso, strict=True), 1):
            expected = set(chapter["names"] + chapter["constructions"])
            html = (root / str(i) / "index.html").read_text(encoding="utf-8")
            xhtml = epub.read(f"EPUB/part-{i}.xhtml").decode("utf-8")
            for label, body in (("Verso", fragment), ("reader", html), ("EPUB", xhtml)):
                code = re.findall(r"<pre><code>(.*?)</code></pre>", body, re.S)
                found = {m[1] for block in code if (m := reader_text._DECLARATION.search(block))}
                if expected - found:
                    raise ValueError(f"Loops chapter {i} missing from {label}: {sorted(expected - found)}")


def verify_first_semester_listings(out):
    """Compare statements and proof bodies, including repeated local names."""
    from collections import Counter
    from html import unescape

    def listings(page):
        code = re.findall(r"<pre><code>(.*?)</code></pre>", page, re.S)
        return unescape("\n".join(code))

    def compact(text):
        return "".join(text.split())

    def proof(lines, first, name):
        start = first - 1
        if not re.match(r"^theorem\s+" + re.escape(name) + r"(?=\s|:|$)", lines[start]):
            raise ValueError(f"Stale source location for {name} on line {first}")
        # The three literate sources keep their commands at column zero.
        end = first
        while end < len(lines):
            line = lines[end]
            if line.strip() and not line.startswith((" ", "\t", "|", "--")):
                break
            end += 1
        return compact("\n".join(lines[start:end]))

    for module, slug in (("LinearAlgebra", "linear-algebra"), ("Discrete", "discrete"),
                         ("Statistics", "statistics")):
        report = out / "verification" / module / "verification.json"
        records = json.loads(report.read_text(encoding="utf-8"))["declarations"]
        source = (ROOT / "MathBooks" / f"{module}.lean").read_text(encoding="utf-8").splitlines()
        directory = out / "read" / slug
        with ZipFile(directory / f"{module}.epub") as epub:
            for number in range(1, BOOKS[module][2] + 1):
                items = {name: row for name, row in records.items() if row["chapter"] == number}
                expected = Counter(name.split(".")[-1] for name in items)
                bodies = {name: proof(source, row["line"], name.split(".")[-1])
                          for name, row in items.items()}
                reader = (directory / str(number) / "index.html").read_text(encoding="utf-8")
                ebook = epub.read(f"EPUB/part-{number}.xhtml").decode("utf-8")
                for format_name, page in (("HTML", reader), ("EPUB", ebook)):
                    text = listings(page)
                    found = Counter(re.findall(r"^theorem\s+([\w']+)", text, re.M))
                    if found != expected:
                        raise ValueError(f"{module} {number} {format_name} listings: "
                                         f"missing {expected - found}, extra {found - expected}")
                    rendered = compact(text)
                    for name, body in bodies.items():
                        if body not in rendered:
                            raise ValueError(f"{module} {number} {format_name}: changed proof {name}")
        print(f"{module}: {len(records)} listings matched in both HTML and EPUB")


def verify():
    home = Links(OUT / "index.html")
    if ("MathBooks/LinearSystems/" not in home.links or
            not (OUT / "MathBooks/LinearSystems/index.html").is_file()):
        raise ValueError("Missing Linear Systems Verso page or home link")
    reader = Links(OUT / "read/linear-systems/index.html")
    if "../../MathBooks/LinearSystems/" not in reader.links:
        raise ValueError("Missing Linear Systems reader link to Verso")
    downloads = OUT / "read/linear-systems"
    for name in ("LinearSystems.pdf", "LinearSystems.epub", "LinearSystems.lean",
                 "targets.csv", "pages.csv"):
        if name not in reader.links or not (downloads / name).is_file():
            raise ValueError(f"Missing Linear Systems download or link: {name}")
    if not (downloads / "LinearSystems.pdf").read_bytes().startswith(b"%PDF-"):
        raise ValueError("Invalid Linear Systems PDF")
    with ZipFile(downloads / "LinearSystems.epub") as epub:
        if epub.testzip() or epub.read("mimetype") != b"application/epub+zip":
            raise ValueError("Invalid Linear Systems EPUB")
    if "MathBooks/Verification/" not in home.links or not (OUT / "MathBooks/Verification/index.html").is_file():
        raise ValueError("Missing second-year verification page")
    catalog = (ROOT / "README.md").read_text(encoding="utf-8")
    for module, (_, pages, count) in BOOKS.items():
        url = f"MathBooks/{module}/"
        if f"](https://aitobit.github.io/math-books/{url})" not in catalog:
            raise ValueError(f"Missing published link to {module}")
        if url not in home.links:
            raise ValueError(f"Missing home link to {module}")
        doc = Links(OUT / url / "index.html")
        page_links = []
        for href in doc.links:
            if href.startswith("books/"):
                path, anchor = href.split("#")
                if module == "CalculusPractice" and path == "books/Calculus.pdf":
                    if not re.fullmatch(r"page=[0-9]+", anchor) or not 1 <= int(anchor[5:]) <= BOOKS["Calculus"][1]:
                        raise ValueError(href)
                    continue
                if path != f"books/{module}.pdf" or not re.fullmatch(r"page=[0-9]+", anchor):
                    raise ValueError(href)
                page_links.append(int(anchor[5:]))
            if href.startswith("study/"):
                ref = urlsplit(href)
                resource = OUT / ref.path
                if ref.path.endswith("/"):
                    resource = resource / "index.html"
                if not resource.is_file():
                    raise FileNotFoundError(resource)
                if ref.query and not 1 <= int(ref.query.split("=")[1]) <= pages:
                    raise ValueError(href)
            if "?chapter=" in href:
                ref = urlsplit(href)
                destination = ref.path.split("/")[1]
                if not 1 <= int(ref.query.split("=")[1]) <= BOOKS[destination][2]:
                    raise ValueError(href)
        if len(page_links) <= count or min(page_links) != 1 or max(page_links) > pages:
            raise ValueError(f"Missing or invalid book links in {module}")
        if module in third_year.VOLUMES:
            route = json.loads((ROOT / "tools/print-map" / f"{module}.json").read_text())
            if sorted(page_links) != [1, *route["chapters"], route["index"], pages]:
                raise ValueError(f"Incomplete chapter links in {module}")
            if f"study/Year3/#{module}/0" not in doc.links or f"verification/#{module}" not in doc.links:
                raise ValueError(f"Missing study or verification link in {module}")
        verification_page = algebra_site.EDITION["verification"] if module == "AbstractAlgebra" else pages
        if module in year2.SEMESTERS and (len(page_links) != count + 3 or
                                          sorted(set(page_links)) != page_links or page_links[-1] != verification_page):
            raise ValueError(f"Incomplete lesson links in {module}")
        print(f"{module}: {len(page_links)} page links")
    for name in ["build/pdf.min.mjs", "build/pdf.worker.min.mjs", "LICENSE"]:
        if not (OUT / "pdfjs" / name).is_file():
            raise FileNotFoundError(name)


if __name__ == "__main__":
    import sys
    subprocess.run([sys.executable, str(ROOT / "curriculum/06-research/F18/check.py")], cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "curriculum/06-research/F18/examples.py")], cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "curriculum/06-research/F20/check.py")], cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "curriculum/06-research/F21/check.py")], cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "curriculum/06-research/F21/examples.py")], cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "curriculum/06-research/F22/check.py")], cwd=ROOT, check=True)
    import optimization_site
    optimization_site.check_source()
    if catalog.catalog() != (ROOT / "CHAPTERS.md").read_text(encoding="utf-8"):
        raise ValueError("Refresh the chapter index with python tools/catalog.py")
    finite_checks = finite_site.preflight()
    BOOKS.update(year4.books())
    sampling_imports = re.findall(r"^(?:public )?import (Mathlib[\w.]*)",
                                  year4.source("SamplingTechniques").read_text(encoding="utf-8"), re.M)
    modules = sorted({"Mathlib.LinearAlgebra.Matrix.ToLin", "Mathlib.LinearAlgebra.Matrix.Determinant.Basic", "Mathlib.LinearAlgebra.Eigenspace.Basic", "Mathlib.Analysis.InnerProductSpace.Projection.Basic", "Mathlib.Analysis.InnerProductSpace.Spectrum", "Mathlib.Analysis.InnerProductSpace.SingularValues", "Mathlib.GroupTheory.Sylow", "Mathlib.GroupTheory.Solvable", "Mathlib.GroupTheory.SemidirectProduct", "Mathlib.GroupTheory.FreeGroup.Basic", "Mathlib.GroupTheory.Perm.Sign", "Mathlib.Tactic.Group", "Mathlib.Order.Ideal", "Mathlib.Data.W.Basic", "Mathlib.SetTheory.ZFC.Basic"} | set(sampling_imports) | set(year4.dependencies()) | set(third_year.dependencies())
                     | set(algebraic_topology.dependencies())
                     | set(year2.dependencies()) | set(functional_analysis.dependencies())
                     | set(check_linear.dependencies()) | set(first_year.dependencies()) | set(first_courses.dependencies())
                     | set(statistics_site.dependencies()) | set(physics.dependencies()))
    preview_imports = {
        module
        for preview in PREVIEW_MODULES
        for module in re.findall(
            r"^import (Mathlib[\w.]*)",
            (ROOT / "MathBooks" / f"{preview}.lean").read_text(encoding="utf-8"), re.M)
    }
    study_imports = {
        module
        for book in ["ElementaryNumberStudy","AlgebraicNumberStudy","AnalyticNumberStudy","EllipticCurvesStudy","LocalFieldsStudy","RationalApproximation","ArithmeticTranscendence","DiophantineMethods"]
        for module in re.findall(r"^import (Mathlib[\w.]*)",
                                 (ROOT / "MathBooks" / (book + ".lean")).read_text(encoding="utf-8"), re.M)
    }
    study_imports.update(re.findall(
        r"^import (Mathlib[\w.]*)",
        (ROOT / "MathBooks/LinearSystems.lean").read_text(encoding="utf-8"), re.M))
    from algebra_study import BOOKS as ALGEBRA_BOOKS
    study_imports.update(
        module for _, book, _ in ALGEBRA_BOOKS
        for module in re.findall(r"^import (Mathlib[\w.]*)",
            (ROOT / "MathBooks" / (book + ".lean")).read_text(encoding="utf-8"), re.M)
    )
    import formal_algebra
    subprocess.run(["lake", "env", "lean", "--version"], cwd=ROOT, check=True)
    formal_imports = set(formal_algebra.dependencies(ROOT))
    subprocess.run(["lake", "exe", "cache", "get", *sorted(set(modules) | preview_imports | study_imports | formal_imports)],
                   cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "editorial/test_editorial.py")], cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "editorial/check_proofs.py")], cwd=ROOT, check=True)
    with research_reader.verso_sources(ROOT):
        subprocess.run(["lake", "build"], cwd=ROOT, check=True)
        subprocess.run([sys.executable, str(ROOT / "curriculum/06-research/D24/check.py")], cwd=ROOT, check=True)
        subprocess.run([sys.executable, str(ROOT / "editions/diophantine-2026/audit.py")],
                       cwd=ROOT, check=True)
        sampling = sampling_site.audit(BOOKS["SamplingTechniques"][2])
        first_courses.audit("Geometry")
        operator_report = operators.audit()
        year_one = first_year.audit()
        workshops = first_year.check_workshops()
        linear_report = check_linear.check()
        physics_report = physics.check()
        second_year = year2.check()
        report = third_year.audit()
        fourth_year = year4.audit()
        topology_report = year4.check("AlgebraicTopology", 24)
        functional_analysis.audit()
        if os.name == "nt":
            # At this pinned MD4Lean revision the C wrapper's LEAN_EXPORT macro
            # needs LEAN_EXPORTING for its two functions to appear in the DLL.
            # Apply the flag only to that object, using Lean's bundled clang.
            subprocess.run(["lake", "build", "MD4Lean/wrapperObj"], cwd=ROOT, check=True,
                           env={**os.environ, "CCC_OVERRIDE_OPTIONS": "#+-DLEAN_EXPORTING"})
        subprocess.run(["lake", "build", ":literateHtml"], cwd=ROOT, check=True)
    stage_sources()
    import algebra_study
    algebra_study.stage(ROOT, OUT)
    import finite_groups_book
    finite_groups_book.stage(ROOT, OUT)
    import linear_systems
    linear_systems.stage(ROOT, OUT)
    formal_algebra.stage(ROOT, OUT)
    import formal_algebra_index
    formal_algebra_index.stage(ROOT, OUT)
    shutil.copytree(ROOT / 'editions/linear-algebra-2026', OUT / 'editions/linear-algebra-2026', dirs_exist_ok=True)
    shutil.copytree(ROOT / 'editions/groups-2026', OUT / 'editions/groups-2026', dirs_exist_ok=True)
    numbers = ROOT / "curriculum/01-elementary/S1"
    verso_source = ROOT / "MathBooks/Elementary/S1.lean"
    if (numbers / "NumbersTo100.lean").read_bytes() != verso_source.read_bytes():
        raise ValueError("S1 manuscript and Verso source differ")
    numbers_out = OUT / "books" / "S1"
    numbers_out.mkdir(parents=True, exist_ok=True)
    for name in ("NumbersTo100.lean", "NumbersTo100.pdf", "NumbersTo100.epub"):
        shutil.copyfile(numbers / name, numbers_out / name)
    preview = ROOT / "curriculum/05-graduate/F8-model-theory"
    for extension in ("pdf", "epub"):
        name = f"ModelTheory.{extension}"
        shutil.copyfile(preview / name, OUT / "books" / name)
    study = OUT / "books" / "ModelTheory"
    study.mkdir(parents=True, exist_ok=True)
    for name in ("index.html", "ModelTheory.pdf", "ModelTheory.epub", "ModelTheory.lean", "audit.json"):
        shutil.copyfile(preview / "edition" / name, study / name)
    import graduate
    graduate.stage(ROOT, OUT)
    algebraic_topology.publish(OUT, topology_report)
    manifolds_site.stage(OUT, second_year)
    import complex_analysis_site
    complex_analysis_site.stage(OUT, fourth_year["ComplexAnalysis"])
    algebra_site.stage(OUT, second_year)
    complex_site.stage(OUT, second_year)
    functional_analysis.stage(OUT)
    optimization_site.stage(OUT)
    stage_courses(OUT, report)
    sampling_site.stage(OUT, sampling, BOOKS["SamplingTechniques"])
    linear_site.stage(OUT, linear_report)
    first_site.stage(OUT, "Geometry")
    first_year.stage(OUT, year_one, workshops)
    statistics_site.publish(OUT)
    operators.stage(OUT, operator_report)
    discrete_site.stage(OUT, check_discrete.verify())
    physics.stage(OUT, physics_report)
    for module, volume in report["books"].items():
        route = json.loads((ROOT / "tools/print-map" / f"{module}.json").read_text())
        BOOKS[module] = (f"{module}.pdf", route["pages"], len(volume["chapters"]))
    stage_reader()
    finite_site.stage(OUT, finite_checks)
    for edition in PREVIEW_MODULES.values():
        destination = OUT / "previews" / edition
        destination.parent.mkdir(parents=True, exist_ok=True)
        for extension in (".epub", ".pdf"):
            source = ROOT / "curriculum" / "04-undergraduate" / edition
            shutil.copyfile(source.with_suffix(extension), destination.with_suffix(extension))
    if not (OUT / "MathBooks/CantorDiagonal/index.html").is_file():
        raise ValueError("Missing historical Verso companion")
    subprocess.run([sys.executable, str(ROOT / "editorial/pipeline.py"), "--site",
                    "--out", str(OUT / "read/editions")], cwd=ROOT, check=True)
    import school_editions
    school_editions.stage(ROOT, OUT)
    # Curriculum link validation requires companion readers to exist first.
    import measure_companion_site
    measure_companion_site.stage(ROOT, OUT)
    measure_companion_site.stage_calculus(ROOT, OUT)
    measure_companion_site.stage_multivariable(ROOT, OUT)
    editions = ROOT / "editions/diophantine-2026"
    destination = OUT / "read/diophantine-2026"
    shutil.copytree(editions, destination, dirs_exist_ok=True)
    for book in ["ElementaryNumberStudy","AlgebraicNumberStudy","AnalyticNumberStudy","EllipticCurvesStudy","LocalFieldsStudy","RationalApproximation","ArithmeticTranscendence","DiophantineMethods"]:
        shutil.copyfile(ROOT / "MathBooks" / (book + ".lean"), destination / (book + ".lean"))
    library.build(OUT, BOOKS)
    check_loop_listings(OUT, report["books"]["Loops"]["chapters"])
    verify_first_semester_listings(OUT)
    check_linear.check_downloads(OUT)
    verify()
    print(f"Serve {OUT} over HTTP to read the books.")


