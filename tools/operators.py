"""Audit and stage the second-semester English Linear Algebra course."""
from collections import Counter
from html import escape
import json
import re
import shutil

from year4 import ROOT, source, check, digest

MODULE = "Operators"
SOURCE = source(MODULE)
DIR = ROOT / "Year 1/Semester 2"
PDF = DIR / "Linear_Algebra_with_Lean4.pdf"
TEX = PDF.with_suffix(".tex")
START = (9, 29, 49, 87, 101, 133, 153, 191, 217)
CAPTIONS = (
    "The two paths along the sides of the parallelogram have the same sum.",
    "Replacing v by w = u + v preserves the span because v = w − u.",
    "Projection onto the first coordinate sends each vertical line to a single point.",
    "The curve touches the axis at the double root −1 and crosses at the simple root 1.",
    "Stretching along the coordinate axes preserves both lines but can turn a diagonal.",
    "The error from choosing y instead of the projection p increases in square by ‖p−y‖².",
    "The two semiaxes of the image ellipse give the singular values.",
    "Each application of the shifted operator takes a chain vector one step closer to zero.",
    "Sliding the top edge parallel to the base preserves signed area.",
)
ITEM = re.compile(r"^(Lemma|Theorem|Example|Exercise) (\d+\.\d+)\. (.*?)(?=\n\n)", re.M | re.S)
DECL = re.compile(r"^theorem (\w+).*?(?=\n\n)", re.M | re.S)


def decode(block):
    """Undo only the verbatim font substitutions used by the print file."""
    for token, char in (("myinf", "⨅"), ("mysup", "⨆"), ("perpglyph", "ᗮ"),
                        ("quotglyph", "⧸"), ("mdotglyph", "⬝")):
        block = block.replace("\\" + token + "{}", char)
    return block.replace(r"\{", "{").replace(r"\}", "}")


def inventory():
    text = SOURCE.read_text(encoding="utf-8")
    print_pages = re.split(r"^\\newpageat\{", TEX.read_text(encoding="utf-8"), flags=re.M)
    if len(print_pages) != 260:
        raise ValueError("Check print page breaks")
    listings = {}
    for page, block in enumerate(print_pages, 1):
        for body in re.findall(r"\\begin\{Verbatim\}[^\n]*\n(theorem .*?)\n\\end\{Verbatim\}", block, re.S):
            name = body.split()[1]
            code = decode(body)
            if name in listings and listings[name][1] != code:
                raise ValueError(f"Different previews of {name}")
            listings[name] = page, code

    result = {}
    items = list(ITEM.finditer(text))
    parts = list(DECL.finditer(text))
    if len(parts) != 369 or len(items) != len(parts):
        raise ValueError("Check the 360 lesson items and nine workshops")
    kinds = ("Lemma", "Theorem", "Example", "Exercise", "Exercise")
    slots = []
    for ch, first in enumerate(START, 1):
        stop = START[ch] if ch < 9 else 243
        for p in range(first + 1, stop - 1, 3):
            num = (p - 10 - 2 * (ch - 1)) // 3 + 1
            for i, role in enumerate(kinds, 1):
                slots.append((ch, role, f"{num:02}.{i}", p + int(i > 2), p + (1 if i == 3 else 2)))
        slots.append((ch, "Exercise", f"{ch}.6", 247 + ch, 247 + ch))

    for item, decl, (ch, role, ident, statement, page) in zip(items, parts, slots, strict=True):
        name = decl[1]
        if (role, ident) != item.group(1, 2) or item.start() >= decl.start():
            raise ValueError(f"Incorrect number or order near {name}")
        doc = text[item.end():decl.start()]
        labels = ("Hint.", "Solution.") if role == "Exercise" else (
            ("Calculation.",) if role == "Example" else ("Proof.",))
        if not all("\n" + label + " " in doc for label in labels):
            raise ValueError(f"Missing explanation for {ident}")
        if listings.get(name) != (page, decl[0]):
            raise ValueError(f"Printed proof or page differs for {name} ({ident})")
        result[name] = dict(chapter=ch, item=ident, role=role, page=page, statementPage=statement,
                            statement=" ".join(item[3].replace("\\", "").split()),
                            line=text.count("\n", 0, decl.start()) + 1)
    if set(result) != set(listings) or len(result) != 369:
        raise ValueError("Duplicate or unmatched printed proof")
    return result


def audit():
    rows = inventory()
    checked = check(MODULE, 9)
    if rows.keys() != checked.keys():
        raise ValueError("Missing axiom reports")
    for name in rows:
        rows[name]["axioms"] = checked[name]
    counts = dict(Counter(row["role"] for row in rows.values()))
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    return dict(toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                revisions={p["name"]: p["rev"] for p in manifest["packages"]
                           if p["name"] in ("mathlib", "verso")},
                sha256={p.name: digest(p) for p in [PDF, TEX, SOURCE]},
                items=counts, declarations=rows)


def stage(out, report):
    dest = out / "verification" / MODULE
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "verification.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n",
                                              encoding="utf-8")
    shutil.copyfile(SOURCE, dest / "Operators.lean")
    url = "https://github.com/AItoBit/math-books/blob/main/MathBooks/Operators.lean"
    links = ['<!doctype html><html lang="en"><meta charset="utf-8">',
             '<meta name="viewport" content="width=device-width, initial-scale=1">',
             '<title>Proof index · From Vector Spaces to Tensors</title>',
             '<link rel="stylesheet" href="../../books.css">',
             '<main class="proof-index" style="overflow-wrap:anywhere">',
             '<a href="../../read/operators/">← Linear Algebra · Semester 2</a>',
             '<h1>Proof index</h1>',
             '<p>72 lemmas, 72 theorems, 72 examples and 153 solved exercises. '
             'Nine of the exercises are workshops. Revision papers reuse earlier problems.</p>',
             '<p>Lean checks the formal statements. Diagrams, background notes and the match between '
             'English and formal hypotheses require separate review. Each row gives the transitive '
             'axioms reported by Lean. The links distinguish the statement from its printed proof.</p>',
             f'<p>{report["toolchain"]} · Mathlib <code>{report["revisions"]["mathlib"]}</code></p>',
             '<p><a href="Operators.lean" download>Download the module</a> · '
             '<a href="verification.json">Axioms and checksums</a> · '
             '<a href="../../books/Operators.pdf#page=247">Rebuild instructions</a></p>']
    src = SOURCE.read_text(encoding="utf-8")
    for chapter, name in re.findall(r"^## (\d+)\. (.+)$", src, re.M):
        n = int(chapter)
        links.append(f'<h2 id="chapter-{n}"><a href="../../read/operators/{n}/">{n}. {escape(name)}</a></h2><dl>')
        for theorem, row in report["declarations"].items():
            if row["chapter"] != n:
                continue
            side = "Workshop" if row["item"].endswith(".6") else row["role"]
            links.append(f'<dt id="{theorem}">{side} {row["item"]} · '
                         f'<a href="{url}#L{row["line"]}"><code>{theorem}</code></a><br>'
                         f'{escape(row["statement"])}</dt>'
                         f'<dd><a href="../../books/Operators.pdf#page={row["statementPage"]}">'
                         f'Statement p. {row["statementPage"]}</a> · '
                         f'<a href="../../books/Operators.pdf#page={row["page"]}">Proof p. {row["page"]}</a>'
                         f'<br>{", ".join(row["axioms"]) or "No axioms"}</dd>')
        links.append('</dl>')
    (dest / "index.html").write_text("\n".join(links + ["</main></html>"]), encoding="utf-8")
    path = out / "MathBooks" / MODULE / "index.html"
    markup = re.sub(r"<!-- op:start -->.*?<!-- op:end -->", "", path.read_text(encoding="utf-8"), flags=re.S)

    def illustrate(match):
        n = int(match[1])
        caption = escape(CAPTIONS[n-1])
        filename = f"operators-{n}.svg"
        shutil.copyfile(DIR / "operators" / f"figure-{n}.svg", out / "books" / filename)
        return (match[0] + '<!-- op:start --><figure class="study-figure">'
                f'<img src="books/{filename}" alt="{caption}">'
                f'<figcaption>Figure {n}. {caption}</figcaption></figure><!-- op:end -->')

    markup, total = re.subn(r"<h2\b[^>]*>(\d+)\. [^<]+</h2>", illustrate, markup)
    if total != 9:
        raise ValueError("Missing Operators chapters in Verso")
    path.write_text(markup, encoding="utf-8")


def check_reader(parts):
    names = re.findall(r"^theorem (\w+)", SOURCE.read_text(encoding="utf-8"), re.M)
    rendered = "\n".join(parts)
    if re.findall(r"<pre><code>theorem (\w+)", rendered) != names:
        raise ValueError("Check the order of the 369 Operators listings")
    for label, count in (("exercise", 153), ("hint", 153), ("solution", 153), ("scope", 81)):
        if rendered.count(f'class="{label}"') != count:
            raise ValueError(f"Check Operators {label} blocks")
    if rendered.count('<figure') != 9:
        raise ValueError("Missing Operators figures")


if __name__ == "__main__":
    print(json.dumps(audit(), ensure_ascii=False, indent=2))
