"""Build a catalogue and stable cross-references from the existing sources."""
import csv
import graphlib
import json
import re
import sqlite3
import unicodedata
from collections import Counter
from pathlib import Path

import check_proofs
import historical as history

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LINEAR = ROOT / "Year 1/Semester 1/linear-algebra"
SOURCE = ROOT / "MathBooks/LinearAlgebra.lean"
TYPES = {"Definition", "Axiom", "Lemma", "Proposition", "Theorem", "Corollary",
         "Proof", "Example", "Counterexample", "Exercise", "Solution", "Conjecture",
         "Reference", "Passage", "Volume", "Historical"}
LEVELS = ["01-elementary", "02-middle", "03-high", "04-undergraduate", "05-graduate", "06-research"]
STATES = ["Pending", "Writing", "Mathematical review", "Formalizing", "Verified", "Published"]
ITEM = re.compile(r"(?:(?<=/-!\n)|(?<=\n\n))(Theorem|Lemma|Example|Exercise) (\d+\.\d+)\. (.*?)(?=\n\n|\n-/)", re.S)
GH = "https://github.com/AItoBit/math-books/blob/main/"
SITE = "https://aitobit.github.io/math-books/"


class Registry:
    def __init__(self):
        self.items = {}
        self.signatures = {}

    def add(self, key, kind, text, needs=(), **data):
        if not re.fullmatch(r"[\w.-]+", key) or key in self.items or kind not in TYPES:
            raise ValueError("Invalid or repeated identifier " + key)
        normal = " ".join(unicodedata.normalize("NFC", text).split())
        if not normal:
            raise ValueError("Empty text for " + key)
        if kind not in {"Passage", "Proof", "Solution"}:
            scope = (data.get("book", data.get("level")), kind, normal)
            if scope in self.signatures:
                raise ValueError(f"Repeated {kind}: {key} and {self.signatures[scope]}")
            self.signatures[scope] = key
        self.items[key] = dict(id=key, kind=kind, text=normal, needs=list(needs), **data)

    def check(self):
        graph = {key:r["needs"] for key,r in self.items.items()}
        for key, deps in graph.items():
            if len(set(deps)) != len(deps) or set(deps) - graph.keys():
                raise ValueError("Repeated or missing dependency in " + key)
        list(graphlib.TopologicalSorter(graph).static_order())

    def load_volumes(self):
        for level in LEVELS:
            source = ROOT / "curriculum" / level / "volumes.csv"
            with source.open(encoding="utf-8-sig", newline="") as f:
                for r in csv.DictReader(f):
                    code, target = r["code"], int(r["pages"])
                    if target <= 0 or not re.fullmatch("[A-Z][0-9]+", code):
                        raise ValueError("Invalid volume " + code)
                    self.add(code, "Volume", r["title"], r["prerequisites"].split(),
                             target=target, level=level, year=r["year"], link=GH+source.relative_to(ROOT).as_posix())
        with (HERE / "historical/intake.csv").open(encoding="utf-8", newline="") as f:
            for r in csv.DictReader(f):
                self.add(r["code"], "Historical", r["author"] + " · " + r["title"],
                         level="Historical", year=r["year"], language=r["language"], link=r["reference"])

    def load_linear(self):
        index = history.read(LINEAR / "verification.json")
        for path in (SOURCE, LINEAR / "edition.json"):
            if history.digest(path) != index["sha256"][path.name]:
                raise ValueError("Stale A1 verification index")
        src = SOURCE.read_text(encoding="utf-8")
        statements = {(role, num):text for role, num, text in ITEM.findall(src)}
        if len(statements) != len(ITEM.findall(src)) or Counter(k[0] for k in statements) != index["items"]:
            raise ValueError("Incomplete or duplicate statement")
        lines = src.splitlines()
        proofs, primary = index["declarations"], {}
        for name, row in proofs.items():
            if not re.match(r"theorem " + re.escape(name) + r"\b", lines[row["line"]-1]):
                raise ValueError("Stale source line for " + name)
            if set(row["axioms"]) - check_proofs.ALLOWED:
                raise ValueError("Unexpected axiom in " + name)
            key = row["role"], row["item"]
            if row["auxiliary"]:
                continue
            stable = "A1." + name
            primary[key] = stable
            self.add(stable, key[0], statements[key], book="A1", label=" ".join(key),
                     chapter=row["chapter"], link=SITE + f'read/linear-algebra/{row["chapter"]}/')
        if primary.keys() != statements.keys():
            raise ValueError("A1 statements and indexed proofs disagree")
        for name, row in proofs.items():
            key = row["role"], row["item"]
            label = "Solution" if key[0] == "Exercise" else "Proof"
            self.add("A1.lean." + name, label, name, [primary[key]], book="A1", line=row["line"],
                     chapter=row["chapter"], original_page=row["page"], axioms=row["axioms"],
                     link=GH + "MathBooks/LinearAlgebra.lean#L" + str(row["line"]))

    def load_history(self, audit=None):
        d = history.read(history.EDITION / "edition.json")
        results = history.read(history.EDITION / "results.json")
        history.validate(d, results)
        if audit is not None:
            if (audit["sha256"] != history.digest(check_proofs.SOURCE)
                 or audit["toolchain"] != (ROOT / "lean-toolchain").read_text().strip()
                 or set(audit["axioms"]) != {r[0] for r in results}
                 or any(set(row) - check_proofs.ALLOWED for row in audit["axioms"].values())):
                raise ValueError("Stale or incomplete Cantor proof audit")
        for b in d["blocks"]:
            self.add(b["id"], "Passage", b["de"], book="H-CANTOR", es=b["es"], en=b["en"],
                     page=b["page"], link="cantor/" + "index.html#" + b["id"])
        for name, kind, page, deps, en, es in results:
            self.add("C." + name, kind, en, ["C." + dep for dep in deps], es=es,
                     page=page, book="H-CANTOR", link="cantor/index.html#" + name)
            if kind != "Definition":
                self.add("C.lean." + name, "Proof", name, ["C." + name], book="H-CANTOR",
                         axioms=audit["axioms"][name] if audit else None, link="cantor/Diagonal.lean")
        for s in d["sources"]:
            key = "C.ref." + re.sub("[^a-z0-9]+","-",s["label"].lower()).strip("-")
            self.add(key, "Reference", s["label"], book="H-CANTOR", link=s["url"])

    def summary(self):
        return {"counts":dict(Counter(x["kind"] for x in self.items.values())),
                "prerequisites":sum(len(x["needs"]) for x in self.items.values() if x["kind"]=="Volume"),
                "target_pages":sum(x.get("target",0) for x in self.items.values()),
                "edges":sum(len(x["needs"]) for x in self.items.values())}

    def database(self, path):
        """Build a new database transactionally. Keep the task ledger separate."""
        temp = path.with_suffix(".tmp")
        temp.unlink(missing_ok=True)
        db = sqlite3.connect(temp)
        try:
            with db:
                db.executescript("""
                PRAGMA foreign_keys = ON;
                CREATE TABLE node(id TEXT PRIMARY KEY, kind TEXT, title TEXT, data TEXT);
                CREATE TABLE edge(source TEXT REFERENCES node(id), target TEXT REFERENCES node(id),
                                  PRIMARY KEY(source,target));
                CREATE INDEX incoming ON edge(target);
                """)
                db.executemany("INSERT INTO node VALUES(?,?,?,?)",
                               ((k,v["kind"],v["text"],json.dumps(v,ensure_ascii=False)) for k,v in self.items.items()))
                db.executemany("INSERT INTO edge VALUES(?,?)",
                               ((k,n) for k,v in self.items.items() for n in v["needs"]))
        finally:
            db.close()
        temp.replace(path)


def catalogue(audit=None):
    r = Registry()
    r.load_volumes()
    r.load_linear()
    r.load_history(audit)
    r.check()
    return r
