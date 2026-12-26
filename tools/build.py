"""Build the Verso edition, audit the fourth-year modules and stage the PDFs."""

from base64 import b64decode
from hashlib import sha512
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
import archives
import catalog

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".lake/build/literate-html"
PDFJS = "5.6.205"
INTEGRITY = ("tlUj+2IDa7G1SbvBNN74UHRLJybZDWYom+k6p5KIZl7huBvsA4APi6mKL+zCxd3t"
             "LjN5hOOEE9Tv7VdzO88pfg==")

# Module, original repository file, number of pages, number of main sections.
BOOKS = {
    "Discrete": ("Discrete_Mathematics_with_Lean_4.pdf", 212, 13),
    "LinearAlgebra": ("Linear_Algebra(1).pdf", 150, 12),
    "RealAnalysis": ("One_Variable_Real_Analysis.pdf", 273, 16),
    "Statistics": ("Statistics_with_Lean_4.pdf", 200, 17),
    "StatisticsPractice": ("Statistics_Practice.pdf", 42, 17),
    "Calculus": ("Calculus_II_Lean4.pdf", 216, 15),
    "CalculusPractice": ("Calculus_II_Practice.pdf", 18, 15),
    "Geometry": ("Geometry_in_Lean_4.pdf", 117, 8),
    "Operators": ("Linear_Algebra_with_Lean4.pdf", 247, 9),
    "Physics": ("Physics_in_Lean.pdf", 110, 8),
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
    for module, (filename, _, _) in BOOKS.items():
        source, = ROOT.glob(f"Year */Semester */{filename}")
        shutil.copyfile(source, books / f"{module}.pdf")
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


def verify():
    home = Links(OUT / "index.html")
    for module, (_, pages, count) in BOOKS.items():
        url = f"MathBooks/{module}/"
        if url not in home.links:
            raise ValueError(f"Missing home link to {module}")
        doc = Links(OUT / url / "index.html")
        page_links = []
        for href in doc.links:
            if href.startswith("books/"):
                path, anchor = href.split("#")
                if path != f"books/{module}.pdf" or not re.fullmatch(r"page=[0-9]+", anchor):
                    raise ValueError(href)
                page_links.append(int(anchor[5:]))
            if "?chapter=" in href:
                ref = urlsplit(href)
                destination = ref.path.split("/")[1]
                if not 1 <= int(ref.query.split("=")[1]) <= BOOKS[destination][2]:
                    raise ValueError(href)
        if len(page_links) <= count or min(page_links) != 1 or max(page_links) > pages:
            raise ValueError(f"Missing or invalid book links in {module}")
        print(f"{module}: {len(page_links)} page links")
    for name in ["build/pdf.min.mjs", "build/pdf.worker.min.mjs", "LICENSE"]:
        if not (OUT / "pdfjs" / name).is_file():
            raise FileNotFoundError(name)


if __name__ == "__main__":
    if catalog.catalog() != (ROOT / "CHAPTERS.md").read_text(encoding="utf-8"):
        raise ValueError("Refresh the chapter index with python tools/catalog.py")
    BOOKS.update(year4.books())
    subprocess.run(["lake", "exe", "cache", "get", *year4.dependencies()], cwd=ROOT, check=True)
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    year4.audit()
    if os.name == "nt":
        # At this pinned MD4Lean revision the C wrapper's LEAN_EXPORT macro
        # needs LEAN_EXPORTING for its two functions to appear in the DLL.
        # Apply the flag only to that object, using Lean's bundled clang.
        subprocess.run(["lake", "build", "MD4Lean/wrapperObj"], cwd=ROOT, check=True,
                       env={**os.environ, "CCC_OVERRIDE_OPTIONS": "#+-DLEAN_EXPORTING"})
    subprocess.run(["lake", "build", ":literateHtml"], cwd=ROOT, check=True)
    stage_sources()
    archives.stage(OUT)
    stage_reader()
    verify()
    print(f"Serve {OUT} over HTTP to read the books.")
