"""One physics manuscript for Verso, print, executable chapter files and the proof index."""
from html import escape, unescape
import json
import re
import shutil


from year4 import ROOT, digest, source, check_names

SOURCE = source("Physics")
DIR = ROOT / "Year 1/Semester 2/physics"
PDF = DIR.parent / "Physics_in_Lean.pdf"
REPORT = DIR / "verification.json"
ROUTES = [
    ("Motion and energy", "1 2 3 4 5 7 8 9 10 11 15 45 46"),
    ("Inferring causes", "1 5 12 14 17 18 24 29 38 44"),
    ("Fields and circuits", "3 21 22 23 24 25 26 27 28 29 30 31 32"),
    ("From waves to quanta", "15 16 17 33 34 35 36 37 38 39 40 41 48"),
    ("Continuous and discrete change", "2 8 15 16 32 42 45 46 47 48"),
]
FIGURES = {
    4: "Two launches with equal speed land at the same point. Exchanging the velocity components changes the flight time.",
    11: "At fixed angular momentum of magnitude 6, halving the inertia from 6 to 3 doubles the angular speed.",
    17: "Only the approach reading changes. The recession reading stays fixed as the inferred speed shifts.",
    25: "Equal capacitances at 0, 3 and 9 volts settle at 4 volts. Voltage differences drive the energy loss.",
    32: "A constant vertical shift preserves the change between the two flux readings.",
    37: "A boost with speed parameter 3/5 takes the event (t,x) = (5,3) to (4,0). Both have squared interval 16.",
    38: "The line through two measured points gives a slope and a threshold. The dashed extension lies outside the emitting regime.",
    48: "The detector advances with the profile. At the two marked times it records the same height.",
}
PAGES = 163


def dependencies():
    return re.findall(r"^public import (Mathlib[\w.]*)", SOURCE.read_text(), re.M)


def unpack(doc):
    return [" ".join(p.split()).replace(r"\[", "[").replace(r"\]", "]").replace("{lit}", "").replace("`", "")
            for p in doc.strip().split("\n\n")]


def manuscript():
    text = SOURCE.read_text(encoding="utf-8")
    front, *blocks = re.split(r"(?m)(?=^/-!\n## \d+\. )", text)
    if len(blocks) != 48:
        raise ValueError("Check Physics chapter boundaries")
    header, guide = front.split("/-!", 1)
    units = []
    pos = len(front)
    page = 7
    hints = set()
    for i, block in enumerate(blocks, 1):
        content = block.split("end MathBooks.Physics")[0].strip()
        match = re.fullmatch(r"/-!(.*?)\n-/\n\nnamespace (\w+)\n(.*)\nend \2", content, re.S)
        if not match:
            raise ValueError(f"Check Physics chapter {i} namespace")
        opening, ns, body = match.groups()
        title, link, background, question, formula, scope = unpack(opening)
        if (not title.startswith(f"## {i}. ") or f"books/Physics.pdf#page={page})" not in link
                or not scope.startswith("Scope. ") or not formula.startswith("Model. ")):
            raise ValueError(f"Check Physics heading, scope or print link at chapter {i}")
        entries = []
        roles = ["Lemma", "Theorem", "Example", "Exercise", "Exercise"]
        if i in FIGURES:
            roles.append("Workshop")
        parts = re.split(r"/-!(.*?)-/\n", body, flags=re.S)
        if parts[0].strip() or len(parts) != 1 + 2 * len(roles):
            raise ValueError(f"Unexpected Physics material in chapter {i}")
        for j, role in enumerate(roles):
            doc, code = parts[1+2*j:3+2*j]
            code = code.strip()
            label, prompt, *steps = unpack(doc)
            heading = (f"### Workshop {list(FIGURES).index(i)+1} · " if j == 5
                       else f"{role} {i}.{2 if j == 4 else 1}. ")
            if not label.startswith(heading) or not steps[-1].startswith("Proof. " if j < 2 else "Solution. "):
                raise ValueError(f"Check statement and answer for {label}")
            hint = ""
            if j >= 3:
                if len(steps) != 2 or not steps[0].startswith("Hint. ") or steps[0] in hints:
                    raise ValueError(f"Missing or repeated hint for {label}")
                hints.add(steps[0])
                hint = steps[0][6:]
            if not re.match(r"^theorem \w+", code) or len(re.findall(r"^theorem ", code, re.M)) != 1:
                raise ValueError(f"Check declaration for {label}")
            name = ns + "." + code.split()[1]
            line = text.count("\n", 0, text.index(code, pos)) + 1
            entries.append(dict(role=role, label=label.removeprefix("### "), title=label[len(heading):],
                                prompt=prompt, hint=hint, answer=steps[-1].split(". ", 1)[1],
                                name=name, line=line, page=page+(3 if j == 5 else 2), code=code))
        units.append(dict(n=i, title=title.split(". ", 1)[1], ns=ns, page=page, block=content,
                          background=background.removeprefix("Reading note. "), question=question,
                          formula=formula[7:], scope=scope[7:], entries=entries))
        pos += len(block)
        page += 3 + int(i in FIGURES)
    return header, unpack(guide.split("-/")[0]), units


def check(update=False):
    text = re.sub(r"/-.*?-/|--[^\n]*", "", SOURCE.read_text(), flags=re.S)
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|example|opaque)\b", text):
        raise ValueError("Unverified declaration in Physics")
    rows = {e["name"]: dict(chapter=u["n"], **{k: e[k] for k in ("label", "line", "page")})
            for u in manuscript()[2] for e in u["entries"]}
    if len(rows) != 248 or len(re.findall(r"^theorem ", text, re.M)) != len(rows):
        raise ValueError("Missing or repeated Physics declarations")
    for name, axioms in check_names("Physics", list(rows)).items():
        rows[name]["axioms"] = axioms
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    files = [SOURCE, PDF, *(DIR / f"figure-{n}.svg" for n in FIGURES)]
    report = dict(toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                  revisions={p["name"]: p["rev"] for p in manifest["packages"]
                             if p["name"] in ("mathlib", "verso")},
                  sha256={path.name: digest(path) for path in files}, declarations=rows)
    if update:
        REPORT.write_text(json.dumps(report, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
    elif report != json.loads(REPORT.read_text(encoding="utf-8")):
        raise ValueError("Rebuild Physics and refresh its proof report")
    return report


def stage(out, report):
    dest = out / "verification/Physics"
    dest.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(REPORT, dest / REPORT.name)
    header, _, units = manuscript()
    links = []
    for name, route in ROUTES:
        stops = " · ".join(f'<a href="read/physics/{n}/">{n}</a>' for n in route.split())
        links.append(f'<p><strong>{name}</strong> · {stops}</p>')
    page = ['<!doctype html><html lang="en"><meta charset="utf-8">',
            '<meta name="viewport" content="width=device-width,initial-scale=1">',
            '<title>Physics in Lean 4 · Proof index</title><link rel="stylesheet" href="../../books.css">',
            '<main class="proof-index"><a href="../../read/physics/">← Physics in Lean 4</a>',
            '<h1>Proof index</h1><p>Each of the 48 chapters contains a lemma, a theorem, '
            'an example and two exercises. Eight workshops bring the total to 248 checked statements. '
            'Physical laws enter as model assumptions. Units and experimental validity require separate checks.</p>',
            '<p><a href="verification.json">Source locations, checksums and axiom dependencies</a> · '
            '<a href="../../books/Physics.pdf#page=159">Reproduce the check</a></p>',
            '<pre>lake build MathBooks.Physics\npython3 tools/physics.py</pre>']
    path = out / "MathBooks/Physics/index.html"
    raw = re.sub(r"<!-- physics:start -->.*?<!-- physics:end -->", "", path.read_text(), flags=re.S)

    def wrap(html):
        return "<!-- physics:start -->"+html+"<!-- physics:end -->"

    raw = raw.replace("</h1>", "</h1>"+wrap("".join(links)), 1)
    for u in units:
        n = u["n"]
        page.append(f'<h2 id="chapter-{n}"><a href="../../read/physics/{n}/">{n}. {escape(u["title"])}</a></h2>'
                    f'<p>{escape(u["scope"])}</p><dl>')
        for e in u["entries"]:
            row = report["declarations"][e["name"]]
            url = f'https://github.com/AItoBit/math-books/blob/main/MathBooks/Physics.lean#L{row["line"]}'
            page.append(f'<dt><a href="{url}"><code>{e["name"]}</code></a></dt>'
                        f'<dd>{escape(e["label"])} · <a href="../../books/Physics.pdf#page={row["page"]}">'
                        f'p. {row["page"]}</a> · {", ".join(row["axioms"]) or "No axioms"}</dd>')
        page.append('</dl>')
        target = out / "read/physics" / str(n) / "Chapter.lean"
        target.parent.mkdir(exist_ok=True, parents=True)
        single = header + "/-!\n# Physics in Lean 4\n-/\n\n" + u["block"] + "\n\nend MathBooks.Physics\n"
        target.write_text(single.replace("](books/", "](https://aitobit.github.io/math-books/books/"), encoding="utf-8")
        if n in FIGURES:
            file = f"figure-{n}.svg"
            shutil.copyfile(DIR / file, out / "books" / ("physics-"+file))
            caption = escape(FIGURES[n])
            graphic = f'<figure class="study-figure"><img src="books/physics-{file}" alt="{caption}"><figcaption>{caption}</figcaption></figure>'
            raw, count = re.subn(rf"<h3\b[^>]*>Workshop {list(FIGURES).index(n)+1} · [^<]+</h3>",
                                 lambda m: m[0]+wrap(graphic), raw)
            if count != 1:
                raise ValueError(f"Check the figure for Physics {n}")
    path.write_text(raw, encoding="utf-8")
    (dest / "index.html").write_text("\n".join(page+["</main></html>"]), encoding="utf-8")


def check_reader(chapters):
    for u, fragment in zip(manuscript()[2], chapters, strict=True):
        expected = 2 + int(u["n"] in FIGURES)
        if (fragment.count('class="hint"') != expected or fragment.count('class="solution"') != expected+1
                or fragment.count('class="proof"') != 2 or fragment.count('<figure') != expected-2):
            raise ValueError(f'Check practice components for Physics {u["n"]}')
        content = unescape(fragment)
        if any(e["code"] not in content for e in u["entries"]):
            raise ValueError(f'Incomplete Physics listing for chapter {u["n"]}')


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="Refresh the report after typesetting")
    check(parser.parse_args().update)
