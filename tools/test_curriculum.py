"""Run with python tools/test_curriculum.py from the repository root."""

import json
import unittest

from curriculum import ROOT, load, render, validate
from reader_catalog import catalogue, slug


class CurriculumTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.books = catalogue(ROOT)
        cls.data = load(ROOT, cls.books)

    def test_snapshot(self):
        self.assertEqual(len(self.data["volumes"]), 302)
        self.assertEqual(len(self.data["paths"]), 14)
        self.assertEqual(sum(row["pages"] for row in self.data["volumes"].values()), 123439)
        self.assertIn("LinearAlgebra", self.data["volumes"]["A1"]["books"])
        self.assertIn("E05", self.data["volumes"]["C3"]["projects"])

    def test_reader_links(self):
        page = render(ROOT, self.books, slug)
        payload = page.split('id="data">', 1)[1].split("</script>", 1)[0]
        links = json.loads(payload)["books"]
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertEqual(links.keys(), {book["module"] for book in self.books})
        for record in links.values():
            self.assertTrue(record["href"].startswith("../"))
            self.assertIn("/read/" + record["href"][3:] + ")", readme)

    def test_detects_cycle_without_relying_on_path_membership(self):
        graph = {"A1": dict(level="undergraduate", year=1, requires=["A2"]),
                 "A2": dict(level="undergraduate", year=1, requires=["A1"])}
        with self.assertRaisesRegex(ValueError, "cycle"):
            validate(graph, [])

    def test_omitted_set_theory(self):
        path = next(p for p in self.data["paths"] if p["id"] == "5")
        bad = dict(path, sequence=[c for c in path["sequence"] if c != "F3"])
        with self.assertRaisesRegex(ValueError, "F3 must precede G1"):
            validate(self.data["volumes"], [bad])

    def test_wrong_level(self):
        graph = {"A1": dict(level="undergraduate", year=1, requires=["G8"]),
                 "G8": dict(level="graduate", year=0, requires=[])}
        with self.assertRaisesRegex(ValueError, "comes later"):
            validate(graph, [])


if __name__ == "__main__":
    unittest.main()
