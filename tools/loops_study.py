"""Synchronize the Loops volume in the portable third-year project after the Lean audit."""
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from third_year import ROOT, inventory
from third_year_figures import FIGURES, EXTRA, svg
from loops_figures import PANELS

MODULE = "Loops"
BOOK = ROOT / "MathBooks/Loops.lean"
PACKAGE = ROOT / "Year 3/Year3_Study_Project.zip"
PREFIX = "MathBooks.Loops."


def illustration(i):
    if i == 1:
        key, caption = "Loops", FIGURES["Loops"][2]
    elif i == 11:
        key, caption = "LoopsPanel", EXTRA["Loops"][2]
    else:
        key, caption = f"LoopsCh{i}", PANELS[i][1]
    return f"<figure>{svg(key)}<figcaption>{escape(caption)}</figcaption></figure>"


def offline_chapters(src):
    pages = [""]
    for j, chunk in enumerate(re.split(r"/-!(.*?)-/", src, flags=re.S)):
        if j % 2 == 0:
            if len(pages) > 1 and chunk.strip():
                names = re.findall(r"^(?:noncomputable )?(?:theorem|lemma|def|abbrev|inductive) (\w+)",
                                   chunk, re.M)
                title = "Lean 4 · " + (", ".join(names) or "Context")
                pages[-1] += (f'<details><summary>{escape(title)}</summary>'
                              f'<pre>{escape(chunk.strip())}</pre></details>')
            continue
        for para in re.split(r"\n\s*\n", chunk.strip()):
            if para.startswith("# "):
                continue
            if para.startswith("## "):
                pages.append(illustration(len(pages)))
                continue
            text = escape(" ".join(para.split()))
            role, _, rest = text.partition(". ")
            if role in {"Proof", "Hint", "Solution"}:
                pages[-1] += (f'<details class="{role}"><summary>{role}</summary>'
                              f'<p>{rest}</p></details>')
            elif role in {"Workshop", "Exercise", "Theorem", "Lemma", "Example", "Scope",
                          "Definition", "Reading routes", "Prerequisites", "Notation", "Conventions"}:
                pages[-1] += f'<p class="{role}"><b>{role}</b>{rest}</p>'
            else:
                pages[-1] += f"<p>{text}</p>"
    return pages


def rebuild(data):
    src = BOOK.read_text(encoding="utf-8")
    sha = sha256(src.encode()).hexdigest()
    if data["loops_source"] != sha or data["books"][MODULE] != inventory()[MODULE]:
        raise ValueError("Rebuild MathBooks.Loops and run tools/third_year.py on this source")
    chapters = data["books"][MODULE]["chapters"]
    with ZipFile(PACKAGE) as z:
        files = {f.filename: z.read(f) for f in z.infolist()}
    old = files["Year3/Year3_Study.html"].decode()
    before, blob = old.split("const data=", 1)
    records, end = json.JSONDecoder().raw_decode(blob)
    current = next(book for book in records if book["m"] == MODULE)
    pages = offline_chapters(src)
    if len(pages) != len(chapters)+1:
        raise ValueError("Missing chapter")
    verification = [f'<p>Lean checked the results and constructions below. Each row lists '
                    f'the foundational axioms used. Source digest</p><pre>{sha}</pre>']
    summary = ["## Loops, Surfaces and Coverings", "", f"Source digest · `{sha}`", ""]
    names = {n for c in chapters for key in ("names", "constructions") for n in c[key]}
    lines = {}
    for num, line in enumerate(src.splitlines(), 1):
        m = re.match(r"^(?:noncomputable )?(?:theorem|lemma|def|abbrev|inductive) (\w+)", line)
        if m and m[1] in names:
            lines[m[1]] = num
    for i, ch in enumerate(chapters, 1):
        title = ch["heading"]
        verification.append(f'<h3><a href="#Loops/{i}">{escape(title)}</a></h3>')
        summary.extend([f"### [{i}. {title}](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter={i})",
                        "", "| Declaration | Kind | Axioms |", "| --- | --- | --- |"])
        for group, key, kind in [("names","axioms","Result"), ("constructions","constructions","Construction")]:
            for n in ch[group]:
                used = ", ".join(data[key][PREFIX + n]) or "None"
                summary.append(f"| [`{n}`](MathBooks/Loops.lean#L{lines[n]}) | {kind} | {used} |")
                verification.append(f'<div class="dep"><code>{escape(n)}</code>'
                                    f'<small>{kind} · {escape(used)}</small></div>')
        summary.append("")
    current["names"] = ["Reading routes", *[f'{i}. {c["heading"]}' for i,c in enumerate(chapters,1)],
                        "Verification"]
    current["html"] = pages + ["".join(verification)]
    files["Year3/Year3_Study.html"] = (before + "const data=" + json.dumps(
        records,ensure_ascii=False).replace("</script", "<\\/script") + blob[end:]).encode()
    files["Year3/MathBooks/Loops.lean"] = src.encode()
    files["Year3/tools/third_year.py"] = (ROOT / "tools/third_year.py").read_bytes()
    axioms = {n.removeprefix("MathBooks."): v for n,v in data["axioms"].items()}
    files["Year3/axioms.json"] = (json.dumps(axioms, ensure_ascii=False, indent=2)+"\n").encode()
    files["Year3/Loops-constructions.json"] = (json.dumps(data["constructions"],indent=2)+"\n").encode()
    for path in ("Year3/README.md", "Year3/Verification.md"):
        md = files[path].decode().replace("\r\n","\n")
        md = re.sub(r"\d+ named results", f"{len(axioms)} named results", md)
        md = re.sub(r"no axioms for \d+ results", f"no axioms for {sum(not a for a in axioms.values())} results",md)
        if path.endswith("README.md"):
            md = re.sub(r"(Loops\.lean\) \| 12 \| )\d+",lambda m:m[1]+str(sum(len(c["names"]) for c in chapters)),md)
        else:
            start = md.index("## Loops, Surfaces and Coverings")
            md = md[:start]+"\n".join(summary)+"\n"+md[md.index("## Differential Equations",start):]
        files[path] = md.encode()
    with ZipFile(PACKAGE.with_suffix(".tmp"),"w") as archive:
        for name, raw in files.items():
            entry = ZipInfo(name, (2026,1,1,0,0,0))
            archive.writestr(entry,raw,compress_type=ZIP_DEFLATED,compresslevel=9)
    PACKAGE.with_suffix(".tmp").replace(PACKAGE)


if __name__ == "__main__":
    rebuild(json.loads((ROOT / ".lake/build/third-year.json").read_text(encoding="utf-8")))
