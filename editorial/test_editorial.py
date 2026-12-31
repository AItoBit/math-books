"""End-to-end and mutation tests for the two edition pilots."""
import io
import json
import sqlite3
import tempfile
import unittest
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path

import check_proofs
import historical
import pipeline
import work
from registry import Registry, catalogue


class EditorialTests(unittest.TestCase):
    def test_registry(self):
        c = catalogue()
        self.assertEqual(c.items["A1"]["target"], 560)
        self.assertIn("A1.rankNullity", c.items["A1.lean.rankNullity"]["needs"])
        self.assertEqual(c.summary()["counts"]["Volume"], 303)
        self.assertEqual(c.summary()["counts"]["Exercise"], 804)
        self.assertEqual(c.items["A1.lean.rowReplace"]["chapter"], 4)
        self.assertEqual(c.items["C.strictGrowth"]["needs"], ["C.pointInjective", "C.noEncoding"])

    def test_duplicate(self):
        r = Registry()
        r.add("L", "Lemma", "A test.")
        with self.assertRaises(ValueError):
            r.add("B", "Lemma", "A  test.")
        with self.assertRaises(ValueError):
            r.add("L", "Proof", "Same key")

    def test_missing_and_circular(self):
        r = Registry()
        r.add("P", "Proposition", "First", ["Q"])
        with self.assertRaises(ValueError):
            r.check()
        r.add("Q", "Lemma", "Second", ["P"])
        with self.assertRaises(ValueError):
            r.check()

    def test_translation(self):
        records = historical.read(historical.EDITION/"results.json")
        for mutate in ["duplicate", "missing", "alter"]:
            d = historical.read(historical.EDITION/"edition.json")
            if mutate == "missing":
                del d["blocks"][1]
            elif mutate == "duplicate":
                d["blocks"][0]["id"] = d["blocks"][1]["id"]
            else:
                d["blocks"][1]["es"] = "$$x=0$$"
            with self.assertRaises(ValueError):
                historical.validate(d, records)

    def test_lean(self):
        for s in ["sorry", "admit", "axiom bad : False", "native_decide", "sorryAx"]:
            with self.assertRaises(ValueError):
                check_proofs.declarations("theorem bad : False := by " + s)
        line = "'Historical.Cantor.omitted' depends on axioms: [propext]"
        self.assertEqual(check_proofs.parse(["omitted"], line), {"omitted":["propext"]})
        for bad in ["", line.replace("propext","sorryAx")]:
            with self.assertRaises(ValueError):
                check_proofs.parse(["omitted"], bad)

    def test_diagonal(self):
        checked = 0
        for n in range(5):
            for a in product((False,True), repeat=n*n):
                b = tuple(not a[i*n+i] for i in range(n))
                for i in range(n):
                    self.assertNotEqual(b,a[n*i:n*(i+1)])
                checked += 1
        self.assertEqual(checked,66067)

    def test_no_self_approval(self):
        jobs = {"A1":{"state":"Formalizing"}}
        evidence = dict(code="A1",fingerprint="file")
        r = dict(evidence,reviewer="writer",author="writer",decision="approved",coverage="complete",open_issues=[])
        with self.assertRaises(ValueError):
            pipeline.release_check("A1", jobs, evidence, r, "file", True)
        r["reviewer"] = "independent"
        for stamp, replay in [("different",True),("file",False)]:
            with self.assertRaises(ValueError):
                pipeline.release_check("A1",jobs,evidence,r,stamp,replay)
        pipeline.release_check("A1",jobs,evidence,r,"file",True)
        self.assertEqual(jobs["A1"]["state"],"Verified")

    def test_checkpoint(self):
        with tempfile.TemporaryDirectory() as tmp:
            ledger = Path(tmp) / "queue.json"
            ledger.write_text("{}",encoding="utf-8")
            r = catalogue()
            with self.assertRaises(ValueError):
                work.checkpoint(r,"S1","Formalizing","skip review",ledger)
            work.checkpoint(r,"S1","Writing","Open exercise 2",ledger)
            jobs = pipeline.queue(r,json.loads(ledger.read_text()))
            self.assertEqual(jobs["S1"]["next"], "Open exercise 2")
            self.assertEqual(jobs["S2"]["state"], "Pending")

    def test_build_twice(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            out = Path(tmp)
            pipeline.build(out)
            first = historical.digest(out/"catalogue.json")
            pipeline.build(out)
            self.assertEqual(first,historical.digest(out/"catalogue.json"))
            self.assertEqual(len((out/"resources.jsonl").read_text().splitlines()),2)
            con = sqlite3.connect(out/"catalogue.sqlite")
            try:
                self.assertEqual(con.execute("pragma foreign_key_check").fetchall(),[])
                data = json.loads((out/"catalogue.json").read_text())
                self.assertEqual(len(data["items"]),con.execute("select count(*) from node").fetchone()[0])
            finally:
                con.close()
            (out/"cantor/Diagonal.lean").unlink()
            with self.assertRaises(ValueError):
                pipeline.check_links(out,data["items"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
