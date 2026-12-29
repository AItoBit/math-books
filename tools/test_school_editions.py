"""Exercise school edition registration without touching existing Lake inputs."""
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
import zipfile

from curriculum import ROOT, render
from reader_catalog import catalogue, slug
import school_editions
import research_reader


class SchoolTests(unittest.TestCase):
    def test_curriculum(self):
        page = render(ROOT, catalogue(ROOT), slug)
        for url in ("../../read/school/s2/", "../../read/school/s2/S2.pdf", "../../read/school/s2/S2.epub",
                    "../../MathBooks/S2/"):
            self.assertIn(url, page)
        self.assertIn('"school-S2"', page)

    def test_stage(self):
        with TemporaryDirectory() as temp:
            out = Path(temp)
            for code, _, _ in school_editions.books(ROOT):
                native = out / "MathBooks" / code
                native.mkdir(parents=True)
                (native / "index.html").write_text("test", encoding="utf-8")
            school_editions.stage(ROOT, out)
            source = ROOT / "curriculum/01-elementary/S2"
            dest = out / "read/school/s2"
            manifest = json.loads((source / "edition.json").read_text(encoding="utf-8"))
            html = (dest / "index.html").read_text(encoding="utf-8")
            self.assertEqual(html.count('id="proof-'), manifest["chapters"])
            self.assertEqual(html.count('data:image/png;base64,'), manifest["figures"])
            self.assertEqual(html.count("<math "), manifest["epub_mathml"])
            for name in ("S2.pdf", "S2.lean", "S2.epub"):
                self.assertEqual((source / name).read_bytes(), (dest / name).read_bytes())
            with zipfile.ZipFile(dest / "S2.epub") as z:
                self.assertIsNone(z.testzip())

    def test_native_verso(self):
        modules = dict((m, file) for m, _, file in school_editions.modules(ROOT))
        self.assertEqual(modules["MathBooks.S2"], ROOT / "curriculum/01-elementary/S2/S2.lean")
        with TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "MathBooks/Research").mkdir(parents=True)
            for name in ("MathBooks.lean", "literate.toml", "editorial/historical/cantor1891/Diagonal.lean"):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / name, root / name)
            for level in school_editions.LEVELS:
                path = Path("curriculum") / level
                shutil.copytree(ROOT / path, root / path)
            from unittest.mock import patch
            with patch.object(research_reader, "catalogue", return_value=[]):
                with research_reader.verso_sources(root):
                    self.assertEqual((root / "MathBooks/S2.lean").read_bytes(),
                                     modules["MathBooks.S2"].read_bytes())
                    self.assertIn("import MathBooks.S2", (root / "MathBooks.lean").read_text(encoding="utf-8"))
                    self.assertIn('[modules."MathBooks.S2"]', (root / "literate.toml").read_text(encoding="utf-8"))
            self.assertFalse((root / "MathBooks/S2.lean").exists())
            for name in ("MathBooks.lean", "literate.toml"):
                self.assertEqual((root / name).read_bytes(), (ROOT / name).read_bytes())


if __name__ == "__main__":
    unittest.main()
