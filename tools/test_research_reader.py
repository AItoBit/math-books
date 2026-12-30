"""Offline checks for the research shelf, source fidelity and temporary Lake inputs."""
import html
from pathlib import Path
import re
import shutil
import tempfile
import tomllib
import unittest
from xml.etree import ElementTree

import library
import research_reader as research

ROOT = library.ROOT


def render_fixture(out, books):
    """Stub only the native Verso outputs. CI builds and checks the real pages."""
    library.write(out / "index.html", "<h1>Math Books</h1>")
    for book in books:
        library.write(out / "MathBooks/Research" / book["module"] / "index.html", "<h1>Test</h1>")
    shutil.copytree(ROOT / "web/library", out / "read/assets", dirs_exist_ok=True)
    library.write(out / "read/assets/mark.svg", library.ICON)
    for name in ("books.css", "reader.js"):
        shutil.copyfile(ROOT / "web" / name, out / name)
    # Verso places the shared math renderer at the root of the built site.
    for name in ("katex.css", "katex.js", "math.js"):
        library.write(out / "katex" / name, "/* Test fixture */")
    courses = library.catalogue(ROOT)
    for book in courses:
        book["length"] = book["pages"][-1]
    library.stage_shelf(out, courses)


class ResearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.books = research.catalogue(ROOT)

    def test_x4_mathml_and_index(self):
        folder = ROOT / research.FOLDER / "X4"
        source = (folder / "X4.lean").read_text(encoding="utf-8")
        intro, *chapters = research.mathml_chapters(folder / "X4.html", source)
        self.assertEqual(len(chapters), 39)
        body = intro + "".join(chapters)
        self.assertEqual(body.count("<math "), source.count("$" + chr(96)))
        self.assertEqual(body.count("data:image/png;base64,"), 14)
        links = re.findall(r'href="\.\./(\d+)/#(s\d+-\d+)"', chapters[-1])
        self.assertTrue(links)
        for chapter, anchor in links:
            self.assertIn(f'id="{anchor}"', chapters[int(chapter)-1])

    def test_c26_mathml_and_index(self):
        folder = ROOT / research.FOLDER / "C26-sketches"
        source = (folder / "C26.lean").read_text(encoding="utf-8")
        intro, *chapters = research.mathml_chapters(folder / "C26.html", source)
        self.assertEqual(len(chapters), 29)
        body = intro + "".join(chapters)
        self.assertEqual(body.count("<math "), source.count("$" + chr(96)))
        self.assertEqual(body.count("data:image/png;base64,"), 14)
        links = re.findall(r'href="\.\./(\d+)/#(s\d+-\d+)"', chapters[-1])
        self.assertTrue(links)
        for chapter, anchor in links:
            self.assertIn(f'id="{anchor}"', chapters[int(chapter)-1])

    def test_p15_mathml_and_index(self):
        folder = ROOT / research.FOLDER / "P15"
        source = (folder / "P15.lean").read_text(encoding="utf-8")
        intro, *chapters = research.mathml_chapters(folder / "P15.html", source)
        self.assertEqual(len(chapters), 39)
        body = intro + "".join(chapters)
        self.assertEqual(body.count("<math "), source.count("$" + chr(96)))
        self.assertEqual(body.count("data:image/png;base64,"), 19)
        links = re.findall(r'href="\.\./(\d+)/#(s\d+-\d+)"', chapters[-1])
        self.assertTrue(links)
        for chapter, anchor in links:
            self.assertIn(f'id="{anchor}"', chapters[int(chapter)-1])

    def test_x13_mathml_and_index(self):
        folder = ROOT / research.FOLDER / "X13-learning-theory"
        source = (folder / "X13.lean").read_text(encoding="utf-8")
        intro, *chapters = research.mathml_chapters(folder / "X13.html", source)
        self.assertEqual(len(chapters), 38)
        body = intro + "".join(chapters)
        self.assertEqual(body.count("<math "), source.count("$" + chr(96)))
        self.assertEqual(body.count("data:image/png;base64,"), 25)
        links = re.findall(r'href="\.\./(\d+)/#(s\d+-\d+)"', chapters[-1])
        self.assertTrue(links)
        for chapter, anchor in links:
            self.assertIn(f'id="{anchor}"', chapters[int(chapter)-1])

    def test_a28_mathml_and_index(self):
        folder = ROOT / research.FOLDER / "A28"
        source = (folder / "A28.lean").read_text(encoding="utf-8")
        intro, *chapters = research.mathml_chapters(folder / "A28.html", source)
        self.assertEqual(len(chapters), 35)
        body = intro + "".join(chapters)
        self.assertEqual(body.count("<math "), source.count("$" + chr(96)))
        self.assertEqual(body.count("data:image/png;base64,"), 26)
        links = re.findall(r'href="\.\./(\d+)/#(s\d+-\d+)"', chapters[-1])
        self.assertTrue(links)
        for chapter, anchor in links:
            self.assertIn(f'id="{anchor}"', chapters[int(chapter)-1])

    def test_c26_support_breadcrumbs(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            root = out / "MathBooks/Research/C26Support"
            research.c26_support_indexes(out)
            self.assertFalse(root.exists())
            for path in ["read/research/c26", "MathBooks/Research/C26"]:
                library.write(out / path / "index.html", "C26")
            leaves = ["GoldenThompsonInequality", "LinearAlgebra/Matrix/GoldenThompson",
                      "LinearAlgebra/Matrix/Factorizations/Schur",
                      "Analysis/Normed/Algebra/TrotterProductFormula"]
            for name in leaves:
                library.write(root / name / "index.html", "native " + name)
            for _ in range(2):
                research.c26_support_indexes(out)
                self.assertEqual(len(list(root.rglob("index.html"))), 11)
                for name in leaves:
                    leaf = root / name / "index.html"
                    self.assertEqual(leaf.read_text(), "native " + name + "\n")
                    segment = leaf.parent
                    while segment != root:
                        parent = segment.parent / "index.html"
                        self.assertIn(f'href="{segment.name}/"', parent.read_text())
                        library.LinkCheck(parent)
                        segment = segment.parent

    def test_shelf_and_chapters(self):
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder)
            render_fixture(out, self.books)
            codes = [b["module"] for b in self.books]
            self.assertEqual(codes[:12], [f"F{i}" for i in range(15, 26)] + ["A12"])
            self.assertEqual(len(codes), len(set(codes)))
            home = (out / "read/index.html").read_text()
            self.assertEqual(re.findall(r'data-year="research" data-book="([^"]+)"', home), codes)
            self.assertIn('href="research/"', home)
            shelf = (out / "read/research/index.html").read_text()
            self.assertEqual(re.findall(r'data-book="([^"]+)"', shelf), codes)
            self.assertIn('href="?level=research&amp;q=companion"', home)
            self.assertNotIn("None pages", home + shelf)
            for primary, companion in (("c26", "c26-sketches"), ("x13", "x13-learning-theory")):
                for src, dst in ((primary, companion), (companion, primary)):
                    guide = (out / "read/research" / src / "index.html").read_text()
                    self.assertIn(f'href="../../research/{dst}/"', guide)
            for book in self.books:
                code = book["code"]
                guide = out / "read/research" / book["folder"].lower()
                ElementTree.parse(guide / "cover.svg")
                for ext in ("pdf", "epub", "lean"):
                    name = f"{code}.{ext}"
                    self.assertEqual((guide / name).read_bytes(), (ROOT / research.FOLDER / book["folder"] / name).read_bytes())
                full = (guide / f"{code}.lean").read_text()
                if code in "N21 P16 P18 P17 C30 C27 C35 N35 C34".split():
                    guide_html = (guide / "index.html").read_text(encoding="utf-8")
                    proof_links = re.findall(rf'href="{code}\.html#d(\d+)"><code>(.*?)</code>', guide_html)
                    self.assertEqual(len(proof_links), book["proofs"], code)
                    standalone = (guide / f"{code}.html").read_text(encoding="utf-8")
                    blocks = dict(re.findall(r'<pre id="d(\d+)"><code>(.*?)</code></pre>', standalone, re.S))
                    names = []
                    for identifier, name in proof_links:
                        self.assertIn(" " + name, blocks[identifier])
                        names.append(html.unescape(name))
                    self.assertEqual(names, sorted(re.findall(r"^(?:theorem|lemma) ([\w'.]+)", full, re.M),
                                                   key=str.casefold))
                expected = [s.strip("\n") for s in re.split(r"/-!.*?-/", full, flags=re.S) if s.strip()]
                pages = [guide] + [guide / str(i+1) for i in range(len(book["chapters"]))]
                if book.get("companion"):
                    standalone = (guide / f"{code}.html").read_text(encoding="utf-8")
                    for j, page in enumerate(pages):
                        rendered = (page / "index.html").read_text(encoding="utf-8")
                        self.assertIn(f'data-book="{book["module"]}"', rendered)
                        self.assertIn(f'/{book["folder"]}/proofs.md"', rendered)
                        if j:
                            anchor = ("part" if code == "ATG" else "r") + str(j)
                            self.assertIn(f'/{code}.html#{anchor}"', rendered)
                            self.assertIn(f'id="{anchor}"', standalone)
                    if code == "ATG":
                        self.assertEqual(sum((page / "index.html").read_text().count('<svg xmlns=')
                                             for page in pages), 19)
                listings = [html.unescape(raw) for page in pages
                            for raw in re.findall(r'<pre><code>(.*?)</code></pre>', (page / "index.html").read_text(), re.S)]
                self.assertEqual(expected, listings, code)
                prose = "\n".join(re.findall(r"/-!(.*?)-/", full, re.S))
                expected_math = [("display" if mode == "$$" else "inline", " ".join(tex.split()))
                                 for mode, tex in research.FORMULA.findall(prose)]
                found = []
                for page in pages:
                    rendered = (page / "index.html").read_text(encoding="utf-8")
                    equations = re.findall(r'<code class="math (inline|display)">(.*?)</code>', rendered, re.S)
                    if equations:
                        self.assertIn("katex/math.js", rendered)
                    found.extend((mode, html.unescape(tex)) for mode, tex in equations)
                if book["module"] in research.MATHML_BOOKS:
                    math_count = sum(page.joinpath("index.html").read_text(encoding="utf-8").count("<math ")
                                     for page in pages)
                    self.assertEqual(math_count, len(expected_math), code)
                else:
                    self.assertEqual(found, expected_math, code)

    def test_distinct_companion_editions(self):
        editions = [research.editions(b, "") for b in self.books]
        for label in ("Read", "PDF", "EPUB", "Verso"):
            self.assertEqual(len({entry[label] for entry in editions}), len(self.books), label)
        companions = {b["folder"]: b for b in self.books if b.get("companion")}
        self.assertTrue({"ATG", "C26-sketches", "X13-learning-theory"} <= companions.keys())
        self.assertIsNone(companions["ATG"]["target"])
        for folder in ("C26-sketches", "X13-learning-theory"):
            book = companions[folder]
            self.assertEqual(book["code"], folder.split("-")[0])
            self.assertNotEqual(book["module"], book["code"])

    def test_math_stays_separate_from_prose_and_lean(self):
        source = "/-!\n# 1. Test\n\n**Bound.** $\x60x < y\x60\n\n$$\x60a**b**c\x60\n-/"
        chapter = research.paragraphs(source)[1]
        self.assertIn('<strong>Bound.</strong> <code class="math inline">x &lt; y</code>', chapter)
        self.assertIn('<code class="math display">a**b**c</code>', chapter)

    def test_clean_tree_after_build_failure(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for source in ("literate.toml", "MathBooks.lean"):
                shutil.copyfile(ROOT / source, root / source)
            shutil.copytree(ROOT / "MathBooks/Research", root / "MathBooks/Research")
            (root / "curriculum").mkdir()
            try:
                (root / research.FOLDER).symlink_to(ROOT / research.FOLDER, target_is_directory=True)
            except OSError as exc:
                if getattr(exc, "winerror", None) != 1314:
                    raise
                shutil.copytree(ROOT / research.FOLDER, root / research.FOLDER)
            history = Path("editorial/historical/cantor1891/Diagonal.lean")
            (root / history).parent.mkdir(parents=True)
            shutil.copyfile(ROOT / history, root / history)

            def snapshot():
                return {p: p.read_bytes() for p in root.rglob("*") if p.is_file()}

            before = snapshot()
            with self.assertRaisesRegex(RuntimeError, "interrupted"):
                with research.verso_sources(root):
                    config = tomllib.loads((root / "literate.toml").read_text())
                    imports = (root / "MathBooks.lean").read_text().splitlines()
                    for book in self.books:
                        code = book["module"]
                        module = f"MathBooks.Research.{code}"
                        self.assertEqual(imports.count("import "+module), 1)
                        self.assertIn(module, config["modules"])
                        self.assertEqual(config["order_children"]["MathBooks"].count(module), 1)
                        self.assertEqual((root / "MathBooks/Research" / f"{code}.lean").read_bytes(),
                                         (root / research.FOLDER / book["folder"] / (book["code"]+".lean")).read_bytes())
                    raise RuntimeError("interrupted")
            self.assertEqual(before, snapshot())


if __name__ == "__main__":
    unittest.main()
