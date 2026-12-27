"""Refresh Curves in the Year 3 offline archive after the Lean axiom audit."""
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from third_year import ROOT, inventory
from third_year_figures import FIGURES, EXTRA, svg
from curves_figures import PLATES


def study_block(text, doc):
    if not text.strip():
        return ""
    if not doc:
        code = text.strip()
        names = re.findall(r"^(?:theorem|lemma|(?:noncomputable )?def|abbrev) ([^\s(:{]+)", code, re.M)
        title = ", ".join(names) or "Context"
        return (f'<details class="proof"><summary>Lean 4 · {escape(title)}</summary>'
                f'<pre>{escape(code)}</pre></details>')
    result = []
    for para in re.split(r"\n\n+", text.strip()):
        if para.startswith("#"):
            continue
        para = escape(" ".join(para.split()))
        label = re.match(r"^(Theorem|Proposition|Lemma|Corollary|Definition|Proof|Example|Exercise|"
                         r"Hint|Workshop|Solution|Scope|Notation|Conventions|Prerequisites|Reading routes|Reading note)\. ", para)
        if label:
            title = label[1]
            para = para[label.end():]
            if title in {"Proof", "Hint", "Solution"}:
                result.append(f'<details class="{title}"><summary>{title}</summary><p>{para}</p></details>')
            else:
                result.append(f'<p class="{title}"><b>{title}</b>{para}</p>')
        else:
            result.append(f'<p>{para}</p>')
    return "".join(result)


def update():
    report = json.loads((ROOT / ".lake/build/third-year.json").read_text(encoding="utf-8"))
    books = inventory()
    if books != report["books"]:
        raise ValueError("Check the updated third-year sources before refreshing the archive")
    axioms = {n.removeprefix("MathBooks."): a for n, a in report["axioms"].items()}
    package = ROOT / "Year 3/Year3_Study_Project.zip"
    with ZipFile(package) as z:
        files = {f.filename.removeprefix("Year3/"): z.read(f) for f in z.infolist()}
    for m in books:
        src = f"MathBooks/{m}.lean"
        raw = (ROOT / src).read_text(encoding="utf-8").encode()
        if m != "Curves" and raw.splitlines() != files[src].splitlines():
            raise ValueError(f"Refresh {m} first")
        if m == "Curves":
            files[src] = raw
    chapters = books["Curves"]["chapters"]
    source = files["MathBooks/Curves.lean"].decode()
    names = [name for c in chapters for name in c["names"]]
    total = sum(len(b["chapters"]) for b in books.values())
    result_count = len(axioms)
    no_axioms = sum(not a for a in axioms.values())
    clean = re.sub(r"/-!.*?-/", lambda t: "\n" * t[0].count("\n"), source, flags=re.S)
    lines = {m[1]: clean.count("\n", 0, m.start()) + 1
             for m in re.finditer(r"^(?:theorem|lemma) ([^\s(:{]+)", clean, re.M)}
    if list(lines) != names:
        raise ValueError("Missing or repeated declaration")
    files["axioms.json"] = (json.dumps(axioms, ensure_ascii=False, indent=2) + "\n").encode()
    toc = files["README.md"].decode()
    toc = re.sub(r"The \d+ chapters include \d+ named results",
                 f"The {total} chapters include {result_count} named results", toc)
    toc = re.sub(r"(Curves.lean\) \| )\d+ \| \d+ \|", rf"\g<1>{len(chapters)} | {len(names)} |", toc)
    files["README.md"] = toc.encode()
    home = files["MathBooks.lean"].decode()
    home = re.sub(r"(Curves/\) — )\d+", rf"\g<1>{len(chapters)}", home)
    files["MathBooks.lean"] = home.encode()
    html = files["Year3_Study.html"].decode()
    prefix, data = html.split("const data=", 1)
    items, end = json.JSONDecoder().raw_decode(data)
    item, = (x for x in items if x["m"] == "Curves")
    item["names"] = ["Reading routes"] + [f'{i}. {ch["heading"]}' for i, ch in enumerate(chapters, 1)] + ["Verification"]
    item["html"] = [""]
    figures = {1: ("Curves", FIGURES["Curves"][2]), 9: ("CurvesPanel", EXTRA["Curves"][2])}
    figures.update({i: (f"CurvesFig{i}", plate[1]) for i, plate in PLATES.items()})
    for j, text in enumerate(re.split(r"/-!(.*?)-/", source, flags=re.S)):
        if j == 0:
            continue
        if j % 2 and text.strip().startswith("## "):
            i = len(item["html"])
            item["html"].append("")
            if i in figures:
                img, caption = figures[i]
                item["html"][-1] = f'<figure>{svg(img)}<figcaption>{escape(caption)}</figcaption></figure>'
        item["html"][-1] += study_block(text, j % 2)
    digest = sha256(source.encode()).hexdigest()
    proof = [f'## {books["Curves"]["title"]}', "", f"Source digest · `{digest}`", ""]
    audit = [f'<p>Lean 4.36.0 checked {len(names)} named results. Each entry lists the axioms '
             'of its proof. The project README gives the commands for repeating this check.</p>']
    for i, chapter in enumerate(chapters, 1):
        title = chapter["heading"]
        proof.extend([f"### [{i}. {title}](https://aitobit.github.io/math-books/MathBooks/Curves/?chapter={i})",
                      "", "| Lean result | Axioms |", "| --- | --- |"])
        audit.append(f'<h3><a href="#Curves/{i}">{escape(title)}</a></h3>')
        for name in chapter["names"]:
            deps = ", ".join(axioms["Curves." + name]) or "None"
            proof.append(f"| [`{name}`](MathBooks/Curves.lean#L{lines[name]}) | {deps} |")
            audit.append(f'<div class="dep"><code>{name}</code> <small>{deps}</small></div>')
        proof.append("")
    item["html"].append("".join(audit))
    if len(item["html"]) != len(item["names"]):
        raise ValueError("Chapter split failed")
    enc = json.dumps(items, ensure_ascii=False).replace("</", "<\\/")
    files["Year3_Study.html"] = (prefix + "const data=" + enc + data[end:]).encode()
    md = files["Verification.md"].decode()
    md = re.sub(r"checked \d+ named results", f"checked {result_count} named results", md)
    md = re.sub(r"no axioms for \d+ results", f"no axioms for {no_axioms} results", md)
    start = md.index(proof[0])
    stop = md.index("\n## ", start + 5)
    files["Verification.md"] = (md[:start] + "\n".join(proof) + md[stop:]).encode()
    tmp = package.with_suffix(".tmp")
    with ZipFile(tmp, "w") as z:
        for path, content in files.items():
            entry = ZipInfo("Year3/" + path, (2026, 1, 1, 0, 0, 0))
            z.writestr(entry, content, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(tmp) as z:
        if z.testzip():
            raise ValueError("Damaged study files")
    tmp.replace(package)


if __name__ == "__main__":
    update()

