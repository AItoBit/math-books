"""Publish the proof index from the freshly checked Sampling Techniques module."""
from hashlib import sha256
from html import escape
from pathlib import Path
import json
import re
import shutil
from zipfile import ZipFile

import year4

MODULE = "SamplingTechniques"
ITEM = re.compile(r"^### (\w+) (\d+)\.(\d+) — (.+)$", re.M)


def audit(count):
    checked = year4.check(MODULE, count)
    evidence = {"sha256": year4.digest(year4.source(MODULE)), "axioms": checked}
    print("Sampling audit " + json.dumps(evidence, sort_keys=True), flush=True)
    return checked


def stage(out: Path, checked: dict, book: tuple):
    filename, pages, count = book
    pdf = year4.SEMESTER / filename
    archive = pdf.with_name(f"{MODULE}_Project.zip")
    source = year4.source(MODULE).read_text(encoding="utf-8")
    target = out / "verification" / MODULE
    target.mkdir(parents=True, exist_ok=True)
    with ZipFile(archive) as project:
        data = json.loads(project.read(f"{MODULE}/verification/edition.json"))
        if (project.read(f"{MODULE}/{MODULE}.lean").decode() != source
                or data["sha256"] != sha256(source.encode()).hexdigest()
                or data["pdf"] != year4.digest(pdf) or data["pages"] != pages):
            raise ValueError("Sampling Techniques sources and print edition differ")
        html = project.read(f"{MODULE}/{MODULE}_Study.html").decode()
        cards, _ = json.JSONDecoder().raw_decode(html.split("const chapters=", 1)[1])
    location = "https://github.com/AItoBit/math-books/blob/main/MathBooks/" + MODULE + ".lean"
    rows = ['<!doctype html><html lang="en"><meta charset="utf-8">',
            '<meta name="viewport" content="width=device-width, initial-scale=1">',
            '<title>Sampling Techniques · Proof index</title>',
            '<style>body{font:1rem/1.6 system-ui;color:#18344b;max-width:60rem;margin:3rem auto;'
            'padding:0 1rem}a{color:#006863}h2{border-top:1px solid #aacdc4;padding-top:1rem}'
            'li{margin-bottom:1em}code{overflow-wrap:anywhere}small{display:block}</style>',
            '<main><a href="../../read/sampling-techniques/">← Sampling Techniques</a>',
            '<h1>Proof index</h1>',
            f'<p>{len(ITEM.findall(source))} named results · Lean 4.36.0 · '
            f'<a href="{MODULE}.zip">Project with verification records</a> · '
            '<a href="axioms.json">Current build dependencies</a></p>',
            '<p>Each line links to a statement, its solution and the exact Lean declaration. '
            'The names underneath are the foundational axioms reported by Lean. '
            'The interpretation of a statistical model still requires reading its assumptions.</p>']
    found = []
    if len(cards) != count:
        raise ValueError("Wrong number of study chapters")
    for n, title, section in year4.chapters(MODULE, count):
        chapter = cards[n-1]
        rows.append(f'<h2 id="chapter-{n}"><a href="../../read/sampling-techniques/{n}/">'
                    f'{n}. {escape(title)}</a></h2><ol>')
        items = list(ITEM.finditer(section))
        if len(items) != len(chapter["items"]):
            raise ValueError(title)
        for k, item in enumerate(items, 1):
            card = chapter["items"][k-1]
            end = items[k].start() if k < len(items) else len(section)
            block = section[item.end():end]
            name, = re.findall(r"^(?:theorem|lemma) (\w+)", block, re.M)
            pg = card["pg"]
            if ((name, n, k, item[4]) != (card["name"], card["i"], card["k"], card["title"])
                    or [item[2], item[3]] != [str(n), str(k)]
                    or f"books/{MODULE}.pdf#page={pg})" not in block
                    or card["code"].strip() not in block or name not in checked):
                raise ValueError(name)
            found.append(name)
            lineno = 1 + source.count("\n", 0, re.search(
                rf"^(?:theorem|lemma) {name}\b", source, re.M).start())
            deps = ", ".join(sorted(checked[name])) or "none"
            rows.append(f'<li><a href="../../books/{MODULE}.pdf#page={pg}">'
                        f'{n}.{k} · {escape(item[4])}</a> · '
                        f'<a href="../../study/{MODULE}/?page={pg}">Study</a> · '
                        f'<a href="{location}#L{lineno}"><code>{name}</code></a>'
                        f'<small>{escape(deps)}</small></li>')
        rows.append('</ol>')
    if found != re.findall(r"^(?:theorem|lemma) (\w+)", source, re.M):
        raise ValueError("Unindexed proof")
    rows.append('</main></html>')
    (target / "index.html").write_text("\n".join(rows), encoding="utf-8")
    (target / "axioms.json").write_text(json.dumps(checked, indent=2) + "\n", encoding="utf-8")
    shutil.copyfile(archive, target / f"{MODULE}.zip")
