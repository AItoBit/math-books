"""Synchronize the Year 3 study archive with the compiled Equations manuscript.

Run after typesetting the PDF and building the Year 3 modules. The other eight
volumes and the standalone project's Lake configuration remain in place.
"""
from hashlib import sha256
from html import escape
import json
import re
from zipfile import ZipFile, ZIP_DEFLATED

from third_year import ROOT, audit, inventory
from third_year_figures import EQUATIONS_FIGURES, EXTRA, FIGURES, svg

SOURCE = ROOT / "MathBooks/Equations.lean"
ARCHIVE = ROOT / "Year 3/Year3_Study_Project.zip"
TITLE = "Differential Equations and Boundary Data"
SITE = "https://aitobit.github.io/math-books/MathBooks/Equations/"
TAG = re.compile(r"^(Reading routes|Conventions|Notation|Definition|Theorem|Lemma|"
                 r"Corollary|Proof|Example|Exercise|Workshop|Hint|Solution|Scope)\. ")


def sections(source):
    """Keep mathematical text, answers and complete Lean listings in source order."""
    html = [""]
    figures = {number: (key, title, caption)
               for key, (number, title, caption) in
               (("Equations", FIGURES["Equations"]), ("EquationsPanel", EXTRA["Equations"]))}
    figures.update(EQUATIONS_FIGURES)
    for i, block in enumerate(re.split(r"/-!(.*?)-/", source, flags=re.S)):
        if not i % 2:
            code = block.strip()
            if len(html) == 1 or not code or re.fullmatch(r"(end[^\n]*\s*)+", code):
                continue
            names = re.findall(r"^(?:lemma|theorem) (\w+)", code, re.M)
            label = ", ".join(names) or "Context and definitions"
            html[-1] += (f'<details class="proof"><summary>Lean 4 · {escape(label)}</summary>'
                         f'<pre>{escape(code)}</pre></details>')
            continue
        chunks = re.split(r"\n\s*\n", block.strip())
        folded = False
        for chunk in chunks:
            if chunk.startswith("# "):
                continue
            if chunk.startswith("## "):
                num = len(html)
                assert chunk.startswith(f"## {num}. ")
                html.append("")
                if num in figures:
                    key, title, caption = figures[num]
                    figure = svg(key).replace('<svg ', '<svg style="width:100%" ', 1)
                    html[-1] += (f'<figure>{figure}<figcaption><b>{escape(title)}</b> '
                                 f'{escape(caption)}</figcaption></figure>')
                continue
            text = " ".join(chunk.split())
            label = TAG.match(text)
            if label and folded:
                html[-1] += "</details>"
                folded = False
            if not label:
                html[-1] += f"<p>{escape(text)}</p>"
                continue
            tag = label[1]
            body = escape(text[label.end():])
            if tag in {"Hint", "Proof", "Solution"}:
                folded = True
                html[-1] += f'<details class="{tag}"><summary>{tag}</summary><p>{body}</p>'
            else:
                html[-1] += f'<p class="{tag}"><b>{tag}</b>{body}</p>'
        if folded:
            html[-1] += "</details>"
    return html


def refresh(data):
    source = SOURCE.read_text(encoding="utf-8")
    route = json.loads((ROOT / "tools/print-map/Equations.json").read_text())
    assert sha256(source.encode()).hexdigest() == route["source"]
    assert data["books"] == inventory()
    chapters = data["books"]["Equations"]["chapters"]
    with ZipFile(ARCHIVE) as archive:
        files = {path: archive.read(path) for path in archive.namelist()}
    deps = {name.removeprefix("MathBooks."): axes for name, axes in data["axioms"].items()}
    old = json.loads(files["Year3/axioms.json"])
    actual = [name for c in chapters for name in c["names"]]
    if set(deps) != {f"{m}.{n}" for m, info in data["books"].items()
                     for ch in info["chapters"] for n in ch["names"]}:
        raise ValueError("The audit does not match the manuscripts")

    def other(table):
        return {k: v for k, v in table.items() if not k.startswith("Equations.")}

    if other(deps) != other(old):
        raise ValueError("Check changes in the other eight volumes before updating Equations")
    old_src = files["Year3/MathBooks/Equations.lean"].decode()
    old_count = len(re.findall(r"^## \d+\. ", old_src, re.M))
    total = sum(len(book["chapters"]) for book in data["books"].values())
    old_total = total - len(chapters) + old_count
    files["Year3/MathBooks/Equations.lean"] = source.encode()
    files["Year3/axioms.json"] = (json.dumps(deps, ensure_ascii=False, indent=2) + "\n").encode()
    reader = files["Year3/Year3_Study.html"].decode()
    match = re.search(r"^const data=(.*);$", reader, re.M)
    books = json.loads(match[1])
    book = next(b for b in books if b["m"] == "Equations")
    book["names"] = ["Reading routes"]
    book["html"] = sections(source)
    html = ["<p>The release check compares these expected dependencies with the axioms reported by Lean. "
            "Run the checks in README.md to regenerate the report.</p>"]
    md = ["## " + TITLE, "", "Source digest · `" + route["source"] + "`", ""]
    lines = {m[1]: source.count("\n", 0, m.start()) + 1
             for m in re.finditer(r"^(?:lemma|theorem) (\w+)", source, re.M)}
    if any(n not in lines for n in actual):
        raise ValueError("Missing Lean result in the manuscript")
    for number, ch in enumerate(chapters, 1):
        heading = f'{number}. {ch["heading"]}'
        book["names"].append(heading)
        html.append(f'<h3><a href="#Equations/{number}">{escape(heading)}</a></h3>')
        md.extend([f"### [{heading}]({SITE}?chapter={number})", "",
                   "| Lean result | Axioms |", "| --- | --- |"])
        for name in ch["names"]:
            ax = ", ".join(deps[f"Equations.{name}"]) or "None"
            html.append(f'<div class="dep"><code>{name}</code> <small>{ax}</small></div>')
            md.append(f"| [`{name}`](MathBooks/Equations.lean#L{lines[name]}) | {ax} |")
            if not re.search(r"(?:theorem|lemma) " + re.escape(name) + r"\b", book["html"][number]):
                raise ValueError(f"{name} missing from the offline chapter")
        md.append("")
    book["names"].append("Verification")
    book["html"].append("".join(html))
    assert len(book["names"]) == len(book["html"])
    payload = json.dumps(books, ensure_ascii=False).replace("</", "<\\/")
    files["Year3/Year3_Study.html"] = (reader[:match.start(1)] + payload + reader[match.end(1):]).encode()
    index = files["Year3/Verification.md"].decode()
    start = index.index("## " + TITLE)
    stop = index.index("\n## ", start + 3)
    index = index[:start] + "\n".join(md) + index[stop:]
    index = index.replace(f"{len(old)} named results", f"{len(deps)} named results")
    index = re.sub(r"no axioms for \d+ results",
                   f"no axioms for {sum(not v for v in deps.values())} results", index)
    files["Year3/Verification.md"] = index.encode()
    readme = files["Year3/README.md"].decode()
    readme = readme.replace(f"{old_total} chapters include {len(old)} named",
                            f"{total} chapters include {len(deps)} named")
    readme = re.sub(r"(\(MathBooks/Equations.lean\) \| )\d+ \| \d+ \|",
                    rf"\g<1>{len(chapters)} | {len(lines)} |", readme)
    files["Year3/README.md"] = readme.encode()
    root = files["Year3/MathBooks.lean"].decode()
    root = root.replace(f"Equations/) — {old_count} chapters",
                        f"Equations/) — {len(chapters)} chapters")
    files["Year3/MathBooks.lean"] = root.encode()
    files["Year3/tools/third_year.py"] = (ROOT / "tools/third_year.py").read_bytes()
    with ZipFile(ARCHIVE) as archive:
        infos = archive.infolist()
    temp = ARCHIVE.with_suffix(".tmp")
    with ZipFile(temp, "w", compression=ZIP_DEFLATED) as out:
        for info in infos:
            out.writestr(info, files[info.filename], compress_type=ZIP_DEFLATED, compresslevel=9)
    temp.replace(ARCHIVE)


if __name__ == "__main__":
    refresh(audit())
