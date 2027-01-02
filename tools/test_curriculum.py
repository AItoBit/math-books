"""Run with python tools/test_curriculum.py from the repository root."""

import json
from pathlib import Path
import re
import unittest

from curriculum import ROOT, assign_terms, graduate_editions, load, model_theory_draft_links, render, rows, validate
from reader_catalog import PREVIEW_MODULES, catalogue, slug


class CurriculumTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.books = catalogue(ROOT)
        cls.data = load(ROOT, cls.books)

    def test_snapshot(self):
        self.assertEqual(len(self.data["volumes"]), 303)
        self.assertEqual(len(self.data["paths"]), 14)
        self.assertEqual(sum(row["pages"] for row in self.data["volumes"].values()), 123889)
        self.assertIn("LinearAlgebra", self.data["volumes"]["A1"]["books"])
        self.assertIn("E05", self.data["volumes"]["C3"]["projects"])

    def test_degree_and_graduate_placements(self):
        from collections import Counter
        from book_folders import study_pages, sync

        topics = self.data["volumes"]
        degree = [v for v in topics.values() if v["level"] == "undergraduate"]
        graduate = [v for v in topics.values() if v["level"] == "graduate"]
        self.assertEqual(Counter((v["year"], v["semester"]) for v in degree),
                         {(1, 1): 4, (1, 2): 4, (2, 1): 9, (2, 2): 8,
                          (3, 1): 9, (3, 2): 8, (4, 1): 6, (4, 2): 11})
        self.assertEqual(Counter(v["code"][0] for v in graduate),
                         dict(F=7, A=11, N=17, G=17, T=8, D=8, C=14))
        for v in degree + graduate:
            for dep in v["requires"]:
                if topics[dep]["level"] == v["level"]:
                    key = "order" if v["level"] == "undergraduate" else "step"
                    self.assertLess(topics[dep][key], v[key], v["code"])
        files = study_pages(self.data)
        sync(files, root=ROOT / "curriculum")
        listed = []
        for path, body in files.items():
            listed.extend(re.findall(r"^\| \[([A-Z]\d+) · ", body, re.M))
            for dest in re.findall(r"\]\(([^)]+)\)", body):
                if not dest.startswith("https://"):
                    target = ROOT / "curriculum" / path.parent / dest
                    if target.is_dir():
                        target /= "README.md"
                    self.assertTrue(target.is_file(), (path, dest))
        self.assertCountEqual(listed, [v["code"] for v in degree + graduate])

    def test_invalid_semester_plans(self):
        plan = list(rows(ROOT / "curriculum/04-undergraduate/semesters.csv", "year semester sequence"))
        for sequence in ["N1 F1 A1 D1", "F1 A1 A1 N1 D1", "F1 A1 N1 D1 F2", "F1 A1 N1", ""]:
            with self.subTest(sequence=sequence), self.assertRaises(ValueError):
                topics = {code: v.copy() for code, v in self.data["volumes"].items()}
                assign_terms(topics, [dict(plan[0], sequence=sequence), *plan[1:]])

    def test_degree_cards_require_staged_files(self):
        import tempfile
        from library import elementary_drafts, staged_graduate_editions

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.assertEqual(list(staged_graduate_editions(root)), [])
            self.assertEqual(elementary_drafts(root), "")
            for edition in graduate_editions(ROOT, base=""):
                for url in edition["links"].values():
                    target = root / url / "index.html" if url.endswith("/") else root / url
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.touch()
            self.assertEqual(list(staged_graduate_editions(root)), graduate_editions(ROOT))
            (root / "books/ModelTheory/ModelTheory.epub").unlink()
            self.assertNotIn("F8", [v["code"] for v in staged_graduate_editions(root)])

    def test_all_editions_and_folders(self):
        from urllib.parse import urljoin
        from book_folders import LIB, pages, sync
        from curriculum import directory, editions

        files = pages(self.books, self.data)
        sync(files)
        for f, body in files.items():
            for dest in re.findall(r'\]\(([^)]+)\)', body):
                if not dest.startswith('https://'):
                    target = LIB / f.parent / dest
                    if target.is_dir():
                        target /= "README.md"
                    self.assertTrue(target.is_file(), (f, dest))
        html = render(ROOT, self.books, slug)
        dataset = json.loads(html.split('id="data">', 1)[1].split("</script>", 1)[0])
        for key in ("volumes", "projects"):
            for record in dataset[key].values():
                self.assertEqual(record["folder"], directory(record))
                self.assertIn(Path(record["folder"]) / "README.md", files)
        index = files[Path("README.md")]
        for record in self.books:
            module = record["module"]
            book = dataset["books"][module]
            links = book["editions"]
            self.assertEqual(set(links), {"Read", "PDF", "EPUB", "Verso"})
            self.assertEqual(book["href"], links["Read"])
            expected = editions(module, slug)
            for label, url in links.items():
                actual = urljoin("https://aitobit.github.io/math-books/read/curriculum/", url)
                self.assertEqual(actual, expected[label])
                self.assertEqual(index.count(f"[{label}]({actual})"), 1)

    def test_draft_keeps_manuscript(self):
        import shutil
        import subprocess
        import sys
        import tempfile
        from book_folders import LIB

        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / "library"
            shutil.copytree(LIB / "template", root / "template")
            shutil.copyfile(LIB / "start.py", root / "start.py")
            for folder in ("04-undergraduate/algebra/A1", "proposals/04-undergraduate/E05"):
                p = root / folder
                p.mkdir(parents=True)
                shutil.copyfile(LIB / folder / "README.md", p / "README.md")
                cmd = [sys.executable, root / "start.py", p.name]
                subprocess.run(cmd, check=True, capture_output=True)
                self.assertIn(f'code = "{p.name}"', (p / "draft/book.toml").read_text(encoding="utf-8"))
                chapter = p / "draft/chapters/01.md"
                chapter.write_text("Original work", encoding="utf-8")
                self.assertNotEqual(subprocess.run(cmd, capture_output=True).returncode, 0)
                self.assertEqual(chapter.read_text(encoding="utf-8"), "Original work")

    def test_reader_links(self):
        page = render(ROOT, self.books, slug)
        payload = page.split('id="data">', 1)[1].split("</script>", 1)[0]
        links = json.loads(payload)["books"]
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        graduate_keys = {f"graduate-{edition['code']}" for edition in graduate_editions(ROOT)}
        if "graduate-F8" in graduate_keys:
            graduate_keys.add("graduate-F8-draft")
        from school_editions import books as school_books
        school_keys = {"school-" + code for code, _, _ in school_books(ROOT)}
        previews = {"preview-" + path.split("/")[0] for path in PREVIEW_MODULES.values()}
        self.assertEqual(links.keys(), {book["module"] for book in self.books} | graduate_keys | school_keys | previews)
        data = json.loads(payload)
        self.assertEqual(data["volumes"]["F1"]["books"], ["preview-F1"])
        self.assertEqual(links["preview-F2"]["editions"]["PDF"], "../../previews/F2/Logic.pdf")
        self.assertEqual(data["volumes"]["N8"]["semester"], 1)
        self.assertEqual(data["volumes"]["C12"]["step"], 1)
        for book in self.books:
            record = links[book["module"]]
            self.assertTrue(record["href"].startswith("../"))
            self.assertIn("/read/" + record["href"][3:] + ")", readme)

    def test_elementary_reader_preserves_unnumbered_lessons(self):
        from tempfile import TemporaryDirectory
        from library import elementary_drafts, write

        with TemporaryDirectory() as folder:
            out = Path(folder)
            origin = out / "MathBooks/Elementary/S1/index.html"
            write(origin, '<section class="code-content"><div class="verso-text mod-doc">'
                          '<h1>Counting</h1><p>Count one group.</p><h2>Bundles</h2>'
                          '</div></section><nav class="page-toc"></nav>')
            for ext in ("pdf", "epub", "lean"):
                write(out / f"books/S1/NumbersTo100.{ext}", "fixture")
            for asset in ("mark.svg", "source-serif-4-latin-wght-normal.woff2",
                          "library.css", "library.js"):
                write(out / "read/assets" / asset, "fixture")
            write(out / "index.html", "fixture")
            write(out / "read/index.html", "fixture")

            shelf = elementary_drafts(out)
            self.assertIn('src="assets/covers/S1.svg"', shelf)
            self.assertIn('href="numbers-to-100/"', shelf)
            self.assertIn('href="../MathBooks/Elementary/S1/"', shelf)
            reader = (out / "read/numbers-to-100/index.html").read_text(encoding="utf-8")
            self.assertIn("<h2>Counting</h2>", reader)
            self.assertIn("<h3>Bundles</h3>", reader)
            self.assertIn("Count one group.", reader)

    def test_illustrated_degree_sections(self):
        from tempfile import TemporaryDirectory
        from xml.etree import ElementTree
        from library import shelf, stage_curriculum_covers, undergraduate_previews

        previews = list(undergraduate_previews())
        graduate = graduate_editions(ROOT)
        books = [dict(book, length=book["pages"][-1]) for book in self.books]
        home = shelf(books, graduate, previews)
        for anchor in ("undergraduate", "undergraduate-previews", "graduate"):
            self.assertEqual(home.count(f'id="{anchor}"'), 1)
            self.assertIn(f'href="#{anchor}"', home)
        self.assertCountEqual([v["code"] for v in previews],
                              [path.split("/")[0] for path in PREVIEW_MODULES.values()])
        self.assertEqual([v["year"] for v in previews], sorted(v["year"] for v in previews))

        with TemporaryDirectory() as folder:
            root = Path(folder)
            stage_curriculum_covers(root / "assets/covers", previews, graduate)
            for level, count in (("undergraduate", len(books) + len(previews)),
                                 ("graduate", len(graduate) + 1)):
                section = home.split(f'id="{level}"', 1)[1].split("</section>", 1)[0]
                cards = section.split('<li class="volume"')[1:]
                self.assertEqual(len(cards), count)
                for card in cards:
                    src = re.search(r'<img src="([^"]+)"', card)[1]
                    if src.startswith("assets/covers/"):
                        svg = ElementTree.parse(root / src)
                        self.assertTrue(svg.findtext("{http://www.w3.org/2000/svg}title"))
                    for label, pattern in (("PDF", r'[^"]+\.pdf'), ("EPUB", r'[^"]+\.epub'),
                                           ("Verso", r'\.\./MathBooks/[^"]+/')):
                        self.assertRegex(card, f'<a href="{pattern}"[^>]*>{label}</a>')
        self.assertNotIn('id="graduate"', shelf(books, [], previews))

    def test_model_theory_editions_on_both_shelves(self):
        from urllib.parse import urljoin
        from library import graduate_shelf

        base = "https://aitobit.github.io/math-books/read/"
        shelf = graduate_shelf(graduate_editions(ROOT))
        html = render(ROOT, self.books, slug)
        data = json.loads(html.split('id="data">', 1)[1].split("</script>", 1)[0])
        self.assertEqual(data["volumes"]["F8"]["books"], ["graduate-F8", "graduate-F8-draft"])
        self.assertEqual(data["volumes"]["F9"]["books"], ["graduate-F9"])
        self.assertEqual(data["volumes"]["F10"]["books"], [])
        forcing = data["books"]["graduate-F9"]["editions"]
        self.assertEqual(forcing["Verso"], "../../MathBooks/Forcing/")
        for label, ext in (("PDF", "pdf"), ("EPUB", "epub"), ("Lean", "lean")):
            self.assertEqual(forcing[label], f"../../books/Forcing/Forcing.{ext}")
            self.assertIn(f'href="../books/Forcing/Forcing.{ext}"', shelf)
        self.assertIn("Opening manuscript (draft)", shelf)
        for label, href in model_theory_draft_links("../").items():
            self.assertIn(f'href="{href}"', shelf)
            catalog_link = data["books"]["graduate-F8-draft"]["editions"][label]
            self.assertEqual(urljoin(base, href), urljoin(base + "curriculum/", catalog_link))
        self.assertEqual(data["books"]["graduate-F8"]["editions"]["PDF"],
                         "../../books/ModelTheory/ModelTheory.pdf")

    def test_tactic_states_are_not_source(self):
        from graduate import ListingReader

        reader = ListingReader()
        reader.feed('<code>example in prose</code><code class="hl lean block">'
                    '<span>theorem test : 0 &lt; 1 := by</span>'
                    '<span class="tactic-state"><span>⊢ 0 &lt; 1</span></span>'
                    '<span> decide</span></code>')
        reader.close()
        self.assertEqual(reader.blocks, ["theorem test : 0 < 1 := by decide"])

    def test_graduate_proof_body_must_remain_visible(self):
        from graduate import verify_listings
        from html import escape, unescape

        folder = ROOT / "curriculum/05-graduate/F9-forcing"
        source = (ROOT / "MathBooks/Forcing.lean").read_text(encoding="utf-8")
        web = (folder / "index.html").read_text(encoding="utf-8")
        blocks = re.findall(r"<pre><code>(.*?)</code></pre>", web, re.S)
        visible = "".join(f'<code class="hl lean block">{escape(unescape(s))}</code>'
                          for s in blocks)
        verify_listings(source, visible, folder, "Forcing")
        # Keep every declaration name but remove a proof step.
        damaged = visible.replace("exact False.elim (Nat.not_lt_zero i hi)", "", 1)
        self.assertNotEqual(damaged, visible)
        with self.assertRaisesRegex(ValueError, "Verso differs"):
            verify_listings(source, damaged, folder, "Forcing")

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
