"""Synchronize the General Topology volume in the Year 3 offline bundle.

Run after python tools/third_year.py, using the same build. The report
must refer to the current source, not a previous edition.
"""
from pathlib import Path
import hashlib
from html import escape
import json
import re
from zipfile import ZipFile, ZIP_DEFLATED

from third_year import ROOT, inventory, STANDARD
from third_year_figures import FIGURES, EXTRA, TOPOLOGY_ART, svg


def study_pages(source, chapters, assumptions):
    pages, names = [[]], ["Reading routes"]
    figures = {i: ("Topology" + key, caption)
               for i, (key, _, caption) in TOPOLOGY_ART.items()}
    for group, key in [(FIGURES, "Topology"), (EXTRA, "TopologyPanel")]:
        i, _, caption = group["Topology"]
        figures[i] = key, caption
    for i, block in enumerate(re.split(r"/-!(.*?)-/", source, flags=re.S)):
        if not i % 2:
            raw = re.sub(r"^--.*\n?", "", block.strip(), flags=re.M).strip()
            if len(names) == 1 or not raw or re.fullmatch(r"(end[^\n]*\s*)+", raw):
                continue
            for snippet in re.split(r"\n\n+", raw):
                label = re.search(r"^(?:theorem|lemma|(?:noncomputable )?def) (\w+)", snippet, re.M)
                title = label[1] if label else "Context"
                pages[-1].append(f'<details><summary>Lean 4 · {title}</summary>'
                                 f'<pre><code>{escape(snippet)}</code></pre></details>')
            continue
        chunks = re.split(r"\n\s*\n", block.strip())
        folded = False
        for part in chunks:
            part = " ".join(part.split())
            if part.startswith("# "):
                continue
            role = re.match(r"^(Reading routes|Conventions|Prerequisites|Notation|Definition|Theorem|Lemma|"
                            r"Example|Exercise|Workshop|Scope|Hint|Proof|Solution|Corollary|Proposition)\. ", part)
            if folded and (role or part.startswith("## ")):
                pages[-1].append("</details>")
                folded = False
            if part.startswith("## "):
                names.append(part[3:])
                pages.append([])
                art = figures.get(len(pages) - 1)
                if art:
                    key, caption = art
                    pages[-1].append(f"<figure>{svg(key)}<figcaption>{escape(caption)}</figcaption></figure>")
            elif role:
                kind, content = role[1], escape(part[role.end():])
                if kind in {"Hint", "Solution", "Proof"}:
                    pages[-1].append(f'<details class="{kind}"><summary>{kind}</summary><p>{content}</p>')
                    folded = True
                else:
                    pages[-1].append(f'<p class="{kind}"><b>{kind}</b>{content}</p>')
            elif part:
                pages[-1].append(f"<p>{escape(part)}</p>")
        if folded:
            pages[-1].append("</details>")
    if names[1:] != [f"{i}. {ch['heading']}" for i, ch in enumerate(chapters, 1)]:
        raise ValueError("Offline chapters disagree with the source")
    names.append("Verification")
    checks = ["<p>Lean 4.36.0 reports the following axiom dependencies. "
              "See README.md for the commands that reproduce the audit.</p>"]
    for i, ch in enumerate(chapters, 1):
        checks.append(f'<h3><a href="#Topology/{i}">{escape(ch["heading"])}</a></h3>')
        for name in ch["names"]:
            deps = ", ".join(assumptions["Topology." + name]) or "None"
            checks.append(f'<div class="dep"><code>{name}</code> <small>{deps}</small></div>')
    return names, ["".join(page) for page in [*pages, checks]]


def rebuild():
    module = "MathBooks/Topology.lean"
    source = (ROOT / module).read_text(encoding="utf-8")
    sha = hashlib.sha256(source.encode()).hexdigest()
    report = json.loads((ROOT / ".lake/build/third-year.json").read_text())
    chapters = inventory()["Topology"]["chapters"]
    if report["books"]["Topology"]["chapters"] != chapters:
        raise ValueError("Recheck Topology")
    path = ROOT / "Year 3/Year3_Study_Project.zip"
    with ZipFile(path) as old:
        keys = old.infolist()
        data = {k.filename: old.read(k) for k in keys}
    old_axioms = json.loads(data["Year3/axioms.json"])
    deps = {n.removeprefix("MathBooks."): a for n, a in report["axioms"].items()
            if n.startswith("MathBooks.Topology.")}
    if set(deps) != {"Topology."+n for ch in chapters for n in ch["names"]}:
        raise ValueError("Some results lack an audit")
    if any(set(a) - STANDARD for a in deps.values()):
        raise ValueError("Unexpected dependencies")
    updated = {n: a for n, a in old_axioms.items() if not n.startswith("Topology.")}
    updated.update(deps)
    if {"MathBooks."+n: a for n, a in updated.items()} != report["axioms"]:
        raise ValueError("Reconcile changes in the other volumes first")
    study = data["Year3/Year3_Study.html"].decode()
    before, remainder = study.split("const data=", 1)
    payload, after = remainder.split(";\nconst $", 1)
    books = json.loads(payload)
    volume, = (item for item in books if item["m"] == "Topology")
    old_count = len(volume["names"]) - 2
    volume["names"], volume["html"] = study_pages(source, chapters, deps)
    body = json.dumps(books, ensure_ascii=False).replace("</", "<\\/")
    data["Year3/Year3_Study.html"] = (before+"const data="+body+";\nconst $"+after).encode()
    data["Year3/"+module] = source.encode()
    data["Year3/axioms.json"] = (json.dumps(updated, indent=2, sort_keys=True)+"\n").encode()
    verify = data["Year3/Verification.md"].decode()
    lines = ["## General Topology", "", f"Source digest · \x60{sha}\x60", ""]
    for i, ch in enumerate(chapters, 1):
        lines.extend([f'### [{i}. {ch["heading"]}](https://aitobit.github.io/math-books/MathBooks/Topology/?chapter={i})',
                      "", "| Lean result | Axioms |", "| --- | --- |"])
        for n in ch["names"]:
            m = re.search(r"^(?:theorem|lemma) "+re.escape(n)+r"\b", source, re.M)
            line = source.count("\n", 0, m.start()) + 1
            assumptions = ", ".join(deps["Topology."+n]) or "None"
            lines.append(f"| [\x60{n}\x60]({module}#L{line}) | {assumptions} |")
        lines.append("")
    start = verify.index("## General Topology")
    end = verify.index("\n## ", start)
    verify = verify[:start] + "\n".join(lines) + verify[end:]
    verify = re.sub(r"checked \d+ named results", f"checked {len(updated)} named results", verify)
    verify = re.sub(r"no axioms for \d+ results",
                    f"no axioms for {sum(not a for a in updated.values())} results", verify)
    data["Year3/Verification.md"] = verify.encode()
    total = sum(len(b["names"])-2 for b in books)
    info = data["Year3/README.md"].decode()
    info = re.sub(r"\d+ chapters include \d+ named results",
                  f"{total} chapters include {len(updated)} named results", info)
    info = re.sub(r"(Topology.lean\) \| )\d+ \| \d+ \|", rf"\g<1>{len(chapters)} | {len(deps)} |", info)
    data["Year3/README.md"] = info.encode()
    entry = data["Year3/MathBooks.lean"].decode()
    entry = entry.replace(f"MathBooks/Topology/) — {old_count} chapters",
                          f"MathBooks/Topology/) — {len(chapters)} chapters")
    data["Year3/MathBooks.lean"] = entry.encode()
    temp = path.with_suffix(".tmp")
    with ZipFile(temp, "w") as new:
        for k in keys:
            new.writestr(k, data[k.filename], compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(temp) as checked:
        if checked.testzip():
            raise ValueError("Invalid bundle")
    temp.replace(path)


if __name__ == "__main__":
    rebuild()

