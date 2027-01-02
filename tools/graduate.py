"""Publish the graduate drafts that ship a reader and a source-bound audit."""
from hashlib import sha256
from html.parser import HTMLParser
from xml.etree import ElementTree as ET
from zipfile import ZipFile
import csv
import json
from pathlib import Path
import re
import shutil
import subprocess

from curriculum import graduate_editions
from reader_catalog import GRADUATE_MODULES


class ListingReader(HTMLParser):
    """Read visible Lean tokens. Ignore the proof states behind Verso toggles."""

    def __init__(self):
        super().__init__()
        self.blocks = []
        self.code = False
        self.skip = 0

    def handle_starttag(self, tag, attrs):
        classes = (dict(attrs).get("class") or "").split()
        if tag == "span" and (self.skip or "tactic-state" in classes):
            self.skip += 1
        if tag == "code" and "lean" in classes and "block" in classes:
            self.code = True
            self.blocks.append("")

    def handle_endtag(self, tag):
        if tag == "span" and self.skip:
            self.skip -= 1
        if tag == "code":
            self.code = False

    def handle_data(self, data):
        if self.code and not self.skip:
            self.blocks[-1] += data


def verify_listings(source, verso, folder, name):
    """Compare every block, including variable declarations and proof terms."""
    from html import unescape

    units = re.findall(r"/-!\n.*?\n-/\n(.*?)(?=/-!|end MathBooks\.)", source, re.S)
    blocks = [unit.strip() for unit in units]
    if not blocks:
        raise ValueError(f"No literate sections in {name}")
    web = (folder / "index.html").read_text(encoding="utf-8")
    if [unescape(s) for s in re.findall(r"<pre><code>(.*?)</code></pre>", web, re.S)] != blocks:
        raise ValueError(f"Reader differs from source in {name}")
    with ZipFile(folder / f"{name}.epub") as z:
        ebook = ["".join(el.itertext()).strip() for f in sorted(z.namelist())
                 if f.endswith(".xhtml") for el in ET.fromstring(z.read(f)).iter()
                 if el.tag.endswith("}pre")]
        if ebook != blocks:
            raise ValueError(f"EPUB differs from source in {name}")
    rendered = ListingReader()
    rendered.feed(verso)
    rendered.close()
    visible = [s for s in rendered.blocks if not s.startswith("set_option ")]
    expected = "".join("".join(blocks).split())
    actual = "".join("".join(visible).split())
    if actual != expected:
        first = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                     min(len(actual), len(expected)))
        raise ValueError(f"{name} Verso differs at {first}: "
                         f"{actual[first:first+60]!r} vs {expected[first:first+60]!r}")


def verify_audit(root, entry, module, audit, manuscript):
    """Replay the published list of dependencies with the checkout's toolchain."""
    code = entry["code"]
    draft, = (root / "library/05-graduate").glob(f"*/{code}/draft")
    if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide)\b", manuscript):
        raise ValueError(f"Unfinished or unauthorized proof in {code}")
    records = {name: details["axioms"] for section in audit["sections"]
               for name, details in section["declarations"].items()}
    prefix = f"MathBooks.{module}"
    checks = draft / "proofs/Audit.lean"
    source = f"import {prefix}\n\nopen {prefix}\n\n"
    source += "".join(f"#print axioms {prefix}.{name}\n" for name in records)
    if checks.read_text(encoding="utf-8") != source:
        raise ValueError(f"Outdated Lean audit driver for {code}")
    lines = subprocess.check_output(["lake", "env", "lean", str(checks)], cwd=root, text=True)
    observed = {}
    reports = re.sub(r"\[[^\[\]]*\]", lambda match: " ".join(match[0].split()), lines)
    for line in reports.splitlines():
        match = re.fullmatch(rf"'{re.escape(prefix)}\.(\w+)' (?:does not depend on any axioms|"
                             r"depends on axioms: \[(.*?)\])", line)
        if not match:
            raise ValueError(f"Unexpected audit output for {code}: {line}")
        used = match[2].split(", ") if match[2] else []
        if set(used) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected dependencies in {line}")
        observed[match[1]] = sorted(used)
    if observed != {n: sorted(ds) for n, ds in records.items()}:
        raise ValueError(f"Lean dependencies have changed for {code}")
    with (draft / "obligations.tsv").open(encoding="utf-8", newline="") as stream:
        ledger = list(csv.DictReader(stream, delimiter="\t"))
    for row in ledger:
        row["declarations"] = row["declarations"].split()
    if ledger != [{k: v for k, v in row.items() if k != "id"} for row in audit["obligations"]]:
        raise ValueError(f"The published obligation ledger is out of date for {code}")
    print(f"{code}: replayed {len(records)} declaration audits for {len(ledger)} obligations")


def stage(root: Path, out: Path):
    for entry in graduate_editions(root, base=""):
        if entry["code"] == "F8":
            # The original study edition and its opening manuscript have distinct sources.
            continue
        links = entry["links"]
        module = Path(links["Verso"]).name
        name = Path(links["Read"]).name
        source = root / "MathBooks" / f"{module}.lean"
        folder = root / "curriculum/05-graduate" / GRADUATE_MODULES[module]
        audit = json.loads((folder / "audit.json").read_text(encoding="utf-8"))
        if (audit["code"] != entry["code"] or audit["title"] != entry["title"]
                or audit["target"] != int(entry["pages"])):
            raise ValueError(f"Graduate catalogue mismatch for {module}")
        manuscript = source.read_text(encoding="utf-8")
        names = re.findall(r"^(?:noncomputable )?(?:theorem|abbrev|def|inductive) (\w+)", manuscript, re.M)
        recorded = [n for s in audit["sections"] for n in s["declarations"]]
        if not names or names != recorded:
            raise ValueError(f"Stale declaration map for {module}")
        verso = (out / links["Verso"] / "index.html").read_text(encoding="utf-8")
        if any(n not in verso for n in names):
            raise ValueError(f"Missing declarations in the Verso edition of {module}")
        verify_audit(root, entry, module, audit, manuscript)
        verify_listings(manuscript, verso, folder, name)
        covered = {d for row in audit["obligations"] for d in row["declarations"]}
        if covered != set(names) or f"{audit['pages']} PDF pages" not in entry["status"]:
            raise ValueError(f"Check the obligation map or page count for {module}")
        dest = out / links["Read"]
        dest.mkdir(parents=True, exist_ok=True)
        for file in ("index.html", f"{name}.pdf", f"{name}.epub", f"{name}.lean", f"{name}.tex"):
            path = source if file.endswith(".lean") else folder / file
            if sha256(path.read_bytes()).hexdigest() != audit["sha256"][file]:
                raise ValueError(f"Rebuild {module} before publishing {file}")
            shutil.copyfile(path, dest / file)
        shutil.copyfile(folder / "audit.json", dest / "audit.json")
