"""Check the executable fourth-year course and publish the proof register."""
import csv
import hashlib
from html import escape
from io import StringIO
import json
from pathlib import Path
import re
import shutil
import subprocess
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
MODULE = "FunctionalAnalysis"
NAME = "MathBooks." + MODULE
SOURCE = ROOT / "MathBooks" / (MODULE + ".lean")
ARCHIVE = ROOT / "Year 4/Semester 2/FunctionalAnalysis_Project.zip"
COUNT = 130
CHAPTERS = 17
PAGES = 159


def dependencies():
    return re.findall(r"^(?:public )?import (Mathlib[\w.]*)", SOURCE.read_text(encoding="utf-8"), re.M)


def inspect_project():
    src = SOURCE.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/|--[^\n]*", "", src, flags=re.S)
    if re.search(r"\b(sorryAx|sorry|admit|axiom|unsafe|native_decide|opaque|example)\b", code):
        raise ValueError("Unexpected proof construct in Functional Analysis")
    names = [NAME + "." + s for s in re.findall(r"^(?:lemma|theorem) (\w+)", code, re.M)]
    with ZipFile(ARCHIVE) as z:
        def read(path):
            return z.read(MODULE + "/" + path).decode("utf-8-sig")
        if src != read(MODULE + ".lean") or read("lean-toolchain").strip() != (ROOT / "lean-toolchain").read_text().strip():
            raise ValueError("Update the Functional Analysis archive")
        manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
        revision, = (dep["rev"] for dep in manifest["packages"] if dep["name"] == "mathlib")
        if revision not in read("lakefile.toml"):
            raise ValueError("Functional Analysis and the website must pin the same Mathlib")
        raw = read(MODULE + "_Study.html").split("const chapters=", 1)[1]
        decoder = json.JSONDecoder()
        chapters, offset = decoder.raw_decode(raw)
        embedded, _ = decoder.raw_decode(raw[offset:].removeprefix(", source="))
        entries = [item for chapter in chapters for item in chapter["items"]]
        if len(chapters) != CHAPTERS or embedded != src:
            raise ValueError("The study reader has stale chapters or embedded source")
        if [NAME + "." + it["name"] for it in entries] != names:
            raise ValueError("Study reader and executable book differ")
        practice = [it for it in entries if it["kind"] in {"Exercise", "Workshop"}]
        if len(practice) != 51 or any(not it.get("hint") for it in practice):
            raise ValueError("Missing practice hints")
        records = list(csv.DictReader(StringIO(read("verification/register.csv"))))
        check = json.loads(read("verification/check.json"))
        if hashlib.sha256(src.encode()).hexdigest() != check["sha256"]:
            raise ValueError("Stale formal evidence")
        if (len(set(names)) != COUNT or names != check["targets"] or
                names != [r["Declaration"] for r in records]):
            raise ValueError("Inconsistent theorem register")
        pages = [int(x) for x in re.findall(r"^\[(?:Open page|Page) (\d+)\]", src, re.M)]
        if pages != list(range(8, 8 + CHAPTERS + COUNT)):
            raise ValueError("Incorrect page map")
        for record, item in zip(records, entries, strict=True):
            name = record["Declaration"]
            line = int(record["Block starts"])
            end = int(record["Block ends"])
            body = "\n".join(src.splitlines()[line-1:end])
            if (body != item["code"] or int(record["Page"]) != item["pg"] or
                    not all(item.get(k) for k in ("statement", "proof", "note"))):
                raise ValueError("Incomplete or stale study entry for " + name)
            if not re.search(r"^(?:lemma|theorem) " + name.split(".")[-1] + r"\b", body, re.M):
                raise ValueError("Incorrect proof range for " + name)
            if set(check["axioms"][name]) - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError("Unexpected axiom in " + name)
    return records, check["axioms"]


def audit():
    records, axioms = inspect_project()
    commands = "import " + NAME + "\n" + "".join("#print axioms " + n + "\n" for n in axioms)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=commands, cwd=ROOT,
                            encoding="utf-8", capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    matches = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         result.stdout, re.M)
    actual = {name: sorted(a.strip() for a in raw.split(",") if a.strip()) for name, raw in matches}
    if actual != axioms:
        raise ValueError("Functional Analysis live audit differs from the register")
    print(f"Functional Analysis verified {len(records)} named declarations")


def stage(out):
    records, _ = inspect_project()
    folder = out / "verification" / MODULE
    folder.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(ARCHIVE, folder / "FunctionalAnalysis.zip")
    shutil.copyfile(SOURCE, folder / SOURCE.name)
    with ZipFile(ARCHIVE) as z:
        for name in ("register.csv", "types-and-axioms.txt", "check.json"):
            (folder / name).write_bytes(z.read(MODULE + "/verification/" + name))
        for i in range(1, CHAPTERS + 1):
            name = f"{i:02}.svg"
            (folder / name).write_bytes(z.read(MODULE + "/figures/" + name))
        (folder / "captions.json").write_bytes(z.read(MODULE + "/captions.json"))
    links = []
    sections = []
    headings = re.findall(r"^## (\d+\. .+)$", SOURCE.read_text(encoding="utf-8"), re.M)
    for i, heading in enumerate(headings, 1):
        links.append(f'<a href="#chapter-{i}">{i}</a>')
        sections.append(f'<h2 id="chapter-{i}">{escape(heading)}</h2>')
        for row in (r for r in records if int(r["Chapter"]) == i):
            name = row["Declaration"].split(".")[-1]
            page = row["Page"]
            earlier = row["Earlier results named directly in block"]
            refs = " · ".join(f'<a href="#{ref}">{ref}</a>' for ref in re.findall(r"\w+", earlier))
            sections.append(f'''<article id="{name}">
<h3>{i}.{row["Item"]} · {escape(row["Heading"])}</h3>
<a href="../../books/FunctionalAnalysis.pdf#page={page}">PDF {page}</a> ·
<a href="../../study/FunctionalAnalysis/?page={page}">Study</a> ·
<a href="https://github.com/AItoBit/math-books/blob/main/MathBooks/FunctionalAnalysis.lean#L{row["Block starts"]}-L{row["Block ends"]}"><code>{name}</code></a>
<p>Earlier named results · {refs or "None cited directly"}</p>
<p>Foundations · {escape(row["Axioms"]) or "None"}</p></article>''')
    page = f'''<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Functional Analysis · Proof index</title>
<style>body{{margin:3rem auto;max-width:48rem;padding:0 1.2rem;color:#153343;
font:1rem/1.6 system-ui}}h1,h2{{font-family:Georgia,serif;line-height:1.2}}
a{{color:#066764}}nav a{{display:inline-block;padding:.35rem}}article{{border-top:1px solid #b4cbc9}}
p{{margin:.4em 0}}h3{{margin-bottom:.2em}}article:target{{background:#edf6f3}}code{{overflow-wrap:anywhere}}</style>
<a href="../../read/functional-analysis/">Read by chapter</a> · <a href="../../MathBooks/FunctionalAnalysis/">Verso</a>
<h1>Functional Analysis</h1><p>130 numbered proofs · Lean 4.36.0 · Mathlib</p>
<p>Each entry links the printed argument to its source block. Earlier results are direct
references in the block. The foundation list includes transitive dependencies.
English explanations and figures require separate review.</p>
<p><a href="FunctionalAnalysis.zip">Complete project</a> · <a href="FunctionalAnalysis.lean">Source</a>
 · <a href="register.csv">Register</a> · <a href="types-and-axioms.txt">Types and axioms</a></p>
<nav aria-label="Chapters">{"".join(links)}</nav>{"".join(sections)}</html>'''
    (folder / "index.html").write_text(page, encoding="utf-8")


def illustrate(out, chapters):
    """Use the same vector diagrams in the reader, EPUB and print project."""
    captions = json.loads((out / "verification" / MODULE / "captions.json").read_text(encoding="utf-8"))
    if len(chapters) != len(captions) or len(chapters) != CHAPTERS:
        raise ValueError("Functional Analysis figure count")
    result = []
    for i, (body, caption) in enumerate(zip(chapters, captions), 1):
        pos = body.find("<h3")
        if pos < 0:
            raise ValueError(f"Missing entries in chapter {i}")
        caption = escape(caption.replace("$", ""))
        fig = (f'<figure><img src="verification/{MODULE}/{i:02}.svg" alt="{caption}">'
               f'<figcaption>Figure {i} · {caption}</figcaption></figure>')
        result.append(body[:pos] + fig + body[pos:])
    return result


def study_routes(titles):
    routes = [
        ("Certified iteration", "How small must the final step be?", [1, 2, 3, 4, 5], 150),
        ("Banach space theory", "When can a single constant control a family?", [1, 2, 4, 5, 6, 7, 8], 151),
        ("Best approximation", "How much noise can a projection remove?", [4, 5, 6, 9, 10, 11, 12], 148),
        ("Operators and spectra", "What happens at the zero eigenvalue?", [5, *range(7, 17)], 153),
    ]
    blocks = []
    for label, question, chapters, page in routes:
        links = "".join(f'<li><a href="{i}/">{i}. {escape(titles[i-1])}</a></li>' for i in chapters)
        blocks.append(f'<details><summary>{label}</summary><p>{question}</p><ol>{links}</ol>'
                      f'<a href="../../study/FunctionalAnalysis/?page={page}">Try the final problem</a></details>')
    return '<section class="study-paths"><h2>Four study routes</h2>' + "".join(blocks) + "</section>"
