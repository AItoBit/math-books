"""Rebuild the study archive. The published copy includes the live Lean report.

Run python tools/year3_download.py to refresh the source distribution. The
Pages build calls package() with the report from third_year.audit() instead.
"""
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from third_year import ROOT, inventory, STANDARD
from third_year_figures import plates, svg

SOURCE = ROOT / "Year 3/Year3_Study_Project.zip"
LABEL = re.compile(r"^(Reading routes|Notation|Prerequisites|Conventions|Scope|"
                   r"Exercise|Workshop|Example|Lemma|Theorem|Proposition|Corollary|"
                   r"Proof|Hint|Solution|Definition)\. ")
DECL = re.compile(r"^(?:noncomputable )?(?:theorem|lemma|def|inductive|abbrev) ([^\s(:{]+)", re.M)


def lessons(m, source):
    pages = [""]
    figures = plates(m)
    for k, block in enumerate(re.split(r"/-!(.*?)-/", source, flags=re.S)):
        if not k % 2:
            if len(pages) == 1:
                continue
            for part in re.split(r"\n\s*\n(?=\S)", block.strip()):
                if not part or part.startswith("end "):
                    continue
                names = DECL.findall(part)
                label = ", ".join(names) if names else "Context"
                pages[-1] += ('<details class="Lean"><summary>Lean 4 · ' + escape(label)
                              + '</summary><pre><code>' + escape(part) + '</code></pre></details>')
            continue
        for p in re.split(r"\n\s*\n", block.strip()):
            if p.startswith("# "):
                continue
            if p.startswith("## "):
                i = len(pages)
                pages.append("")
                if i in figures:
                    key, title, caption = figures[i]
                    pages[-1] += ('<figure>' + svg(key) + '<figcaption><b>' + escape(title)
                                  + '</b>' + escape(caption) + '</figcaption></figure>')
                continue
            p = " ".join(p.split())
            if m == "Probability":
                p = re.sub(r'\\([\\_\[\]{}*])', r'\1', p)
            match = LABEL.match(p)
            label = match[1] if match else ""
            body = escape(p[match.end():] if match else p)
            if label in ("Proof", "Hint", "Solution"):
                pages[-1] += (f'<details class="{label}"><summary>{label}</summary>'
                              f'<p>{body}</p></details>')
            elif p:
                prefix = f'<b>{label}</b>' if label else ''
                pages[-1] += f'<p class="{label}">{prefix}{body}</p>'
    return pages


def package(target, report=None):
    """Retain the standalone reader shell and pinned project files from the ZIP."""
    with ZipFile(SOURCE) as src:
        files = {f[6:]: src.read(f) for f in src.namelist() if f.startswith('Year3/')}
    shell = files["Year3_Study.html"].decode()
    before, rest = shell.split("const data=", 1)
    after = rest.split(";\nconst $=", 1)[1]
    books = inventory()
    checked = report is not None
    if checked and books != report["books"]:
        raise ValueError("Source changed during verification")
    evidence = report["axioms"] if checked else {}
    names = {f"MathBooks.{m}.{n}" for m,b in books.items()
             for c in b["chapters"] for n in c["names"]}
    if checked and (set(evidence) != names or any(set(a)-STANDARD for a in evidence.values())):
        raise ValueError("Incomplete or unexpected proof dependencies")
    files.pop("Loops-constructions.json", None)
    if checked:
        extra = report["constructions"]
        objects = {"MathBooks.Loops." + n for c in books["Loops"]["chapters"]
                   for n in c["constructions"]}
        if (set(extra) != objects or any(set(a) - STANDARD for a in extra.values())
                or report["loops_source"] != sha256(
                    (ROOT / "MathBooks/Loops.lean").read_text(encoding="utf-8").encode()).hexdigest()):
            raise ValueError("Incomplete or outdated Loops report")
        files["Loops-constructions.json"] = json.dumps(extra, indent=2).encode()
        evidence = {**evidence, **extra}
    files.pop("axioms.json", None)
    if checked:
        files["axioms.json"] = json.dumps({n.removeprefix("MathBooks."): v
                                           for n,v in report["axioms"].items()}, indent=2).encode()
    note = ("Dependencies below come from the Lean build of these sources." if checked else
            "Source edition. Run lake build and python tools/third_year.py to inspect dependencies. "
            "The published proof index reflects the last successful website build.")
    index = ["# Formal result index · Year 3", "", note, "",
             "[Published proof index](https://aitobit.github.io/math-books/verification/)", ""]
    reader = []
    readme = files["README.md"].decode()
    readme = re.sub(r"\d+ named results", f"{len(names)} named results", readme)
    count = sum(len(b["chapters"]) for b in books.values())
    readme = re.sub(r"\d+ chapters include", f"{count} chapters include", readme)
    landing = files["MathBooks.lean"].decode()
    for m, b in books.items():
        f = "MathBooks/" + m + ".lean"
        source = (ROOT / f).read_text(encoding="utf-8")
        if checked and source.splitlines() != files[f].decode().splitlines():
            raise ValueError(f"Refresh {m} with python tools/year3_download.py")
        files[f] = source.encode()
        pages = lessons(m, source)
        chapters = b["chapters"]
        if len(pages) != len(chapters)+1:
            raise ValueError(f"Missing study chapter for {m}")
        titles = ["Reading routes"]
        deps = ["<p>" + note + "</p>"]
        index += ["## " + b["title"], "", "Source SHA-256 · `" +
                  sha256(files[f]).hexdigest() + "`", ""]
        size = sum(len(c["names"]) for c in chapters)
        readme = re.sub(r"(\]\(" + re.escape(f) + r"\) \| )\d+ \| \d+ \|",
                        lambda h: h[1] + f"{len(chapters)} | {size} |", readme)
        landing = re.sub(r"(MathBooks/" + re.escape(m) + r"/\) — )\d+ chapters",
                         lambda h: h[1] + f"{len(chapters)} chapters", landing)
        lines = {x[1]: i for i,line in enumerate(source.splitlines(),1) if (x:=DECL.match(line))}
        for j,c in enumerate(chapters,1):
            title = str(j) + ". " + c["heading"]
            titles.append(title)
            deps.append(f'<h3><a href="#{m}/{j}">{escape(title)}</a></h3>')
            index += ["### " + title, ""]
            for n in c["names"] + c.get("constructions", []):
                if escape(n) not in pages[j]:
                    raise ValueError(f"Missing study proof {m}.{n}")
                key = "MathBooks." + m + "." + n
                text = (", ".join(evidence[key]) or "None") if checked else "Source line " + str(lines[n])
                if n in c.get("constructions", []):
                    text = "Construction · " + text
                deps.append(f'<div class="dep"><code>{escape(n)}</code><small>{text}</small></div>')
                index.append(f"- [`{n}`]({f}#L{lines[n]}) · {text}")
            index.append("")
        pages.append("".join(deps))
        titles.append("Verification")
        reader.append(dict(m=m,title=b["title"],sem=b["semester"],names=titles,html=pages))
    files["Year3_Study.html"] = (before + "const data=" + json.dumps(reader,ensure_ascii=False)
                                 .replace("</", "<\\/") + ";\nconst $=" + after).encode()
    files["MathBooks.lean"] = landing.encode()
    files["README.md"] = readme.encode()
    files["Verification.md"] = "\n".join(index).encode()
    for f in ("lake-manifest.json", "lakefile.toml", "lean-toolchain", "tools/third_year.py"):
        files[f] = (ROOT/f).read_bytes()
    with ZipFile(target, "w") as archive:
        for f, data in sorted(files.items()):
            entry = ZipInfo("Year3/"+f, (2026,1,1,0,0,0))
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    updated = SOURCE.with_suffix(".new")
    package(updated)
    updated.replace(SOURCE)
