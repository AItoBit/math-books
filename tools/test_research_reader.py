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
    courses = library.catalogue(ROOT)
    for book in courses:
        book["length"] = book["pages"][-1]
    library.stage_shelf(out, courses)


class ResearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.books = research.catalogue(ROOT)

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
            for book in self.books:
                code = book["module"]
                guide = out / "read/research" / code.lower()
                ElementTree.parse(guide / "cover.svg")
                for ext in ("pdf", "epub", "lean"):
                    name = f"{code}.{ext}"
                    self.assertEqual((guide / name).read_bytes(), (ROOT / research.FOLDER / code / name).read_bytes())
                full = (guide / f"{code}.lean").read_text()
                expected = [s.strip("\n") for s in re.split(r"/-!.*?-/", full, flags=re.S) if s.strip()]
                pages = [guide] + [guide / str(i+1) for i in range(len(book["chapters"]))]
                listings = [html.unescape(raw) for page in pages
                            for raw in re.findall(r'<pre><code>(.*?)</code></pre>', (page / "index.html").read_text(), re.S)]
                self.assertEqual(expected, listings, code)

    def test_clean_tree_after_build_failure(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for source in ("literate.toml", "MathBooks.lean"):
                shutil.copyfile(ROOT / source, root / source)
            shutil.copytree(ROOT / "MathBooks/Research", root / "MathBooks/Research")
            # verso_sources also stages the historical manuscript.
            cantor = Path("editorial/historical/cantor1891/Diagonal.lean")
            (root / cantor).parent.mkdir(parents=True)
            shutil.copyfile(ROOT / cantor, root / cantor)
            (root / "curriculum").mkdir()
            try:
                (root / research.FOLDER).symlink_to(ROOT / research.FOLDER, target_is_directory=True)
            except OSError as exc:
                if getattr(exc, "winerror", None) != 1314:
                    raise
                shutil.copytree(ROOT / research.FOLDER, root / research.FOLDER)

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
                                         (root / research.FOLDER / code / f"{code}.lean").read_bytes())
                    raise RuntimeError("interrupted")
            self.assertEqual(before, snapshot())


if __name__ == "__main__":
    unittest.main()
