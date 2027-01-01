"""Build reading editions from the pinned, Apache-licensed Math3 formal corpus."""
from pathlib import Path
from html import escape
import json
import re
import shutil
from algebra_study import write_epub, write_pdf, body_for, STYLE

MANIFEST = Path("editions/formal-algebra-2026/manifest.json")
IMPORT = re.compile(r"^(?:public\s+)?import\s+([\w.]+)", re.M)


def package(root):
    packages = root / ".lake/packages"
    for folder in packages.iterdir():
        if (folder / "Math3/A1.lean").is_file():
            return folder
    raise RuntimeError("The pinned Math3 package has not been materialized by Lake")


def uncomment(text):
    """Remove nested Lean comments while preserving line positions."""
    out, depth, quoted, i = [], 0, False, 0
    while i < len(text):
        c, pair = text[i], text[i:i+2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append(c)
                i += 1
        elif quoted:
            out.append(c)
            i += 1
            if c == "\\" and i < len(text):
                out.append(text[i])
                i += 1
            elif c == '"':
                quoted = False
        elif pair == "/-":
            depth = 1
            out.append(" ")
            i += 2
        elif pair == "--":
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(c)
            quoted = c == '"'
            i += 1
    if depth or quoted:
        raise ValueError("Unterminated Lean comment or string")
    return "".join(out)


def dependencies(root):
    """Check the entire imported Math3 graph and list Mathlib cache roots."""
    folder = package(root)
    pending = [f"Math3.A{n}" for n in range(1, 11)]
    seen, mathlib = set(), set()
    for path in (root / "FormalAlgebra/Solved").rglob("*.lean"):
        text = uncomment(path.read_text(encoding="utf-8"))
        commands = re.sub(r'"(?:\\.|[^"\\])*"', '""', text)
        if re.search(r"\b(?:sorry|admit)\b|^\s*(?:private\s+)?axiom\s", commands, re.M):
            raise ValueError(f"Unfinished exercise or new axiom in {path}")
        for dep in IMPORT.findall(commands):
            if dep.startswith("Math3."):
                pending.append(dep)
            elif dep.startswith("Mathlib."):
                mathlib.add(dep)
    while pending:
        mod = pending.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = folder / (mod.replace(".", "/") + ".lean")
        text = uncomment(path.read_text(encoding="utf-8"))
        # Strings are not proof commands.
        commands = re.sub(r'"(?:\\.|[^"\\])*"', '""', text)
        if re.search(r"\b(?:sorry|admit)\b|^\s*(?:private\s+)?axiom\s", commands, re.M):
            raise ValueError(f"Unfinished proof or new axiom in {mod}")
        for dep in IMPORT.findall(commands):
            if dep.startswith("Math3."):
                pending.append(dep)
            elif dep.startswith("Mathlib."):
                mathlib.add(dep)
    return sorted(mathlib)


def stage(root, out):
    manifest = json.loads((root / MANIFEST).read_text(encoding="utf-8"))
    folder = package(root)
    target = out / "read/formal-algebra-2026"
    target.mkdir(parents=True, exist_ok=True)
    license_path = root / "licenses/Math3-Apache-2.0.txt"
    shutil.copyfile(license_path, target / "Apache-2.0.txt")
    links = []
    for volume in manifest["volumes"]:
        code, title = volume["code"], volume["title"]
        directory = target / code
        directory.mkdir(exist_ok=True)
        credit = (f"Formal source by Duc-Tam Nguyen and contributors, Math 3.0. "
                  f"Apache License 2.0. Revision {manifest['revision']}. "
                  "Editorial introduction by AItoBit Mathematics Series.")
        parts = [("# " + title + " — formal edition\n\n" + volume["intro"] + "\n\n" + credit, "")]
        chapter_links = []
        for i, chapter in enumerate(volume["chapters"], 1):
            mod = chapter["module"]
            source = (folder / (mod.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
            name = f"chapter-{i:02d}"
            (directory / (name + ".lean")).write_text(source, encoding="utf-8")
            heading = chapter["title"]
            chapter_parts = [("## " + heading + "\n\n" + credit, source)]
            solved = root / "FormalAlgebra/Solved" / code / (mod.rsplit(".", 1)[-1] + ".lean")
            solved_link = ""
            if solved.is_file():
                proof = solved.read_text(encoding="utf-8")
                (directory / (name + ".solved.lean")).write_text(proof, encoding="utf-8")
                chapter_parts.append(("## Worked exercises · " + heading, proof))
                solved_link = ' · <a href="' + name + '.solved.lean">Worked exercises</a>'
            parts.extend(chapter_parts)
            html = ('<!doctype html><meta charset="utf-8"><style>' + STYLE + '</style>'
                    + '<p><a href="index.html">Contents</a> · <a href="' + name
                    + '.lean">Lean source</a>' + solved_link + '</p>' + body_for(chapter_parts))
            (directory / (name + ".html")).write_text(html, encoding="utf-8")
            chapter_links.append(f'<li><a href="{name}.html">{escape(heading)}</a> '
                                 f'({chapter["statements"]} linked declarations)</li>')
        parts.append(("# Apache License 2.0", license_path.read_text(encoding="utf-8")))
        stem = code + "-formal"
        write_pdf(directory / (stem + ".pdf"), title, parts)
        write_epub(directory / (stem + ".epub"), title, parts, stem)
        wrapper = volume["wrapper"].replace(".", "/")
        base = "https://aitobit.github.io/math-books/"
        solutions = ""
        if (root / "FormalAlgebra" / ("Exercises" + code + ".lean")).is_file():
            solutions = f' · <a href="{base}FormalAlgebra/Exercises{code}/">Verso exercises</a>'
        html = ('<!doctype html><meta charset="utf-8"><style>' + STYLE + '</style>'
                + '<h1>' + escape(title) + '</h1><p>' + escape(volume["intro"]) + '</p>'
                + '<p>' + escape(credit) + '</p><p><a href="' + stem + '.pdf">PDF</a> · '
                + '<a href="' + stem + '.epub">EPUB</a> · '
                + '<a href="' + base + wrapper + '/">Verso</a>' + solutions + ' · '
                + '<a href="../Apache-2.0.txt">License</a></p><ol>'
                + "".join(chapter_links) + '</ol>')
        (directory / "index.html").write_text(html, encoding="utf-8")
        links.append(f'<li><a href="{code}/">{code} · {escape(title)}</a></li>')
    (target / "index.html").write_text(
        '<!doctype html><meta charset="utf-8"><style>' + STYLE + '</style>'
        + '<h1>Algebra formal editions</h1><p>English reading editions of the pinned '
          'Math 3.0 formal corpus. Coverage follows the upstream formal statements. '
          'Unformalized textbook exercises remain outside this collection.</p><ol>'
        + "".join(links) + '</ol>', encoding="utf-8")
