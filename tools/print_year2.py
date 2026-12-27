"""Typeset the Year 2 volumes directly from the literate Lean files.

Requires ReportLab 4.4.9 and a directory with the fonts listed below.
Run after reviewing changes to statements, figures and scope notes.
"""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import json
from hashlib import sha256
import algebra_figures as algebra
import re

from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

from year2 import DOC, HEADING, LINK, ROOT, SEMESTERS, THEOREM, inspect, read
from year2_figures import diagram
import complex_figures
import complex_index

W, H, L, R = 600, 840, 50, 550
INK, MUTED, RULE, MIST = "#142D3A", "#405968", "#D6E1E3", "#F2F6F7"
ACCENTS = ["#086B62", "#77365C", "#1C6087", "#53429A", "#985024", "#196040"]
FONTS = {"text": "SourceSerif4-Regular", "title": "SourceSerif4-Semibold",
         "ui": "SourceSans3-Regular", "bold": "SourceSans3-Semibold", "code": "JuliaMono-Regular"}


@lru_cache(maxsize=16384)
def width(s, font, size):
    return fm.stringWidth(s, font, size)


def label(c, x, y, s, font="ui", size=11, color=INK, align="left"):
    c.setFont(font, size)
    c.setFillColor(HexColor(color))
    {"left": c.drawString, "right": c.drawRightString, "center": c.drawCentredString}[align](x, y, s)


def clean(text):
    return re.sub(r"\{(?:lit|lean|name)\}", "", text).replace("\x60", "").replace("\\*", "*")


@lru_cache(maxsize=4096)
def wrap(s, font, size, maximum):
    """Wrap words without discarding mathematical symbols absent from the prose font."""
    face = fm.getFont(font).face.charWidths
    mono = fm.getFont("code").face.charWidths
    lines, line, x = [], [], 0
    for word in clean(s).split():
        runs = []
        for ch in word:
            f = font if ord(ch) in face else "code"
            if f == "code" and ord(ch) not in mono:
                raise ValueError(f"No glyph for {ch!r}")
            if runs and runs[-1][1] == f:
                runs[-1][0] += ch
            else:
                runs.append([ch, f])
        units = [(a, f, size if f == font else size * .91) for a, f in runs]
        w = sum(width(*u) for u in units)
        if w > maximum:
            raise ValueError(f"Unbreakable word {word}")
        if x and x + w > maximum:
            lines.append(line)
            line, x = [], 0
        for unit in units:
            line.append((x, *unit))
            x += width(*unit)
        x += width(" ", font, size)
    return lines + [line] if line else lines


def paragraph(c, x, y, text, font, size, maxwidth, leading, color=INK):
    for line in wrap(text, font, size, maxwidth):
        if c:
            for dx, s, f, pt in line:
                label(c, x + dx, y - size, s, f, pt, color)
        y -= leading
    return y


def codebox(c, top, text, scale, accent):
    lines = text.splitlines()
    for ch in text:
        if not ch.isspace() and ord(ch) not in fm.getFont("code").face.charWidths:
            raise ValueError(f"Missing code glyph {ch!r}")
    size = min(9.5 * scale, (R-L-24) / max(width(a, "code", 1) for a in lines))
    if size < 7:
        raise ValueError(f"Split long Lean line in {text[:80]}")
    leading = 1.33 * size
    h = len(lines) * leading + 15
    if c:
        c.setFillColor(HexColor(MIST))
        c.rect(L, top - h, R-L, h, fill=1, stroke=0)
        c.setFillColor(HexColor(accent))
        c.rect(L, top - h, 1.6, h, fill=1, stroke=0)
        for i, t in enumerate(lines):
            label(c, L + 11, top - 7 - size - leading*i, t, "code", size,
                  accent if t.startswith(("theorem ", "def ", "structure ", "class ", "abbrev ")) else INK)
    return top - h - 10 * scale


def draw_group(c, y, group, scale, accent):
    for kind, body in group:
        if kind == "algebra-figure":
            if c:
                c.saveState()
                c.translate(L+38, y-191)
                c.scale(.9, .9)
                algebra.draw(c, body)
                c.restoreState()
            y = paragraph(c, L+16, y-199, f"Figure {body}. {algebra.FIGURES[body]}",
                          "ui", 10.6, R-L-32, 13, MUTED) - 13
            continue
        if kind == "figure":
            y = complex_figures.print_figure(c, y, body, paragraph, label)
            continue
        if kind == "code":
            y = codebox(c, y, body, scale, accent)
            continue
        tag = re.match(r"^(Lemma|Theorem|Exercise|Example|Workshop|Hint|Proof|Solution|Corollary|Proposition)\. ", body)
        if tag:
            name = tag[1]
            body = body[tag.end():]
            color = MUTED if name in ("Hint", "Solution", "Proof") else accent
            if c:
                label(c, L, y - 11 * scale, name, "bold", 10.8 * scale, color)
            x = L + 59 * scale
        else:
            x = L
        y = paragraph(c, x, y, body, "text", 11.6*scale, R-x, 15.3*scale) - 6.5*scale
    return y


def sections(src):
    """Keep the explanation, solution and formal declaration on one page together."""
    output = []
    for i, part in enumerate(re.split(r"(?m)(?=^/-!\s*## \d+\. )", LINK.sub("", src))):
        if not i:
            title = re.search(r"^# (.+)$", part, re.M)[1]
            intro = DOC.search(part)[1].split("\n\n", 1)[1].strip()
            continue
        head = HEADING.search(part)
        assert i == int(head[1])
        groups, current, scope = [], [], ""
        for j, chunk in enumerate(DOC.split(part)):
            if not j % 2:
                code = re.sub(r"(?m)^end MathBooks\.\w+\s*$", "", chunk).strip()
                if code:
                    current.append(("code", code))
                    groups.append(current)
                    current = []
            else:
                for p in re.split(r"\n\s*\n", HEADING.sub("", chunk).strip()):
                    if p.startswith("Scope. "):
                        scope = p[7:]
                    elif p:
                        current.append(("prose", p))
        if current:
            groups.append(current)
        assert scope and groups
        output.append((clean(head[2]), scope, groups))
    return title, intro, output


def paginate(scope, groups, accent):
    bottom = 64 + 12 * len(wrap(scope, "ui", 9.8, R - L - 51))
    space = 728 - bottom
    for count in range(1, len(groups) + 1):
        for factor in (1.10, 1.05, 1, .97, .94, .91, .88, .85):
            heights = [-draw_group(None, 0, group, factor, accent) for group in groups]
            possibles = []
            for cuts in combinations(range(1, len(groups)), count - 1):
                bounds = (0, *cuts, len(groups))
                pages = list(zip(bounds, bounds[1:]))
                sizes = [sum(heights[a:b]) for a, b in pages]
                if max(sizes) <= space:
                    possibles.append((max(sizes) - min(sizes), pages))
            if possibles:
                return [(groups[a:b], factor) for a, b in min(possibles)[1]]
    raise ValueError(f"Statement too long to fit. Split the argument in {scope}")


def nav(c, title, page, accent, scope=None):
    label(c, L, H - 37, title, "bold", 10.5, accent)
    label(c, R, H - 37, "YEAR  02     /     LEAN  4", "bold", 9, MUTED, "right")
    c.setStrokeColor(HexColor(RULE))
    c.line(L, H-48, R, H-48)
    c.line(L, 46, R, 46)
    if scope:
        y = 56 + 12 * len(wrap(scope, "ui", 9.8, R-L-51))
        label(c, L, y-10, "SCOPE", "bold", 9, accent)
        paragraph(c, L+51, y, scope, "ui", 9.8, R-L-51, 12, MUTED)
    for x, name, dest in [(L, "Contents", "contents"), (L+72, "Proof index", "index")]:
        label(c, x, 26, name, "bold", 10, accent)
        c.linkRect("", dest, (x, 20, x + 65, 40), relative=0, thickness=0)
    label(c, R, 26, f"{page:02}", "bold", 11, INK, "right")


def bookmark(c, key, heading):
    c.bookmarkPage(key)
    c.addOutlineEntry(heading, key)


def algebra_index(c, title, accent, entries, at, first, start):
    """Provide an entry point by topic, then link each declaration to its proof."""
    bookmark(c, "index", "Subject index and verification")
    nav(c, title, start, accent)
    label(c, L, 744, "Subject index and verification", "title", 25)
    y = paragraph(c, L, 721, "Choose a topic to return to its lesson. The following two pages "
                  "link each Lean name to the statement, argument and formal proof on its printed page.",
                  "text", 11.6, R-L, 16)
    topics = [("Action and stabilizer", 7), ("Affine map", 15), ("Bézout certificate", 9),
              ("Cancellation", 1), ("Character", 17), ("Chinese remainder theorem", 9),
              ("Coboundary", 16), ("Cohomology class", 16), ("Conjugation of pairs", 12),
              ("Coset", 5), ("Crossed homomorphism", 15), ("Determinant", 18),
              ("Exactness", 14), ("Fibre", 5), ("First isomorphism theorem", 6),
              ("Fixed point", 12), ("Group", 1), ("Homomorphism", 4), ("Horner evaluation", 10),
              ("Ideal of integers", 8), ("Inverse of a pair", 11), ("Kernel", 4),
              ("Matrix representation", 17), ("Norm", 11), ("Normal subgroup", 4), ("Orbit", 7),
              ("Projection", 13), ("Quotient", 6), ("Shear", 17), ("Subgroup test", 3),
              ("Trace", 17), ("Vanishing criterion", 16)]
    for j, (subject, lesson) in enumerate(topics):
        x, top = L + (j // 16)*260, y-26-19*(j % 16)
        label(c, x, top, subject, "ui", 11.5)
        label(c, x+232, top, str(first[lesson-1]), "bold", 11, accent, "right")
        c.linkRect("", f"s{lesson}", (x, top-4, x+235, top+13), thickness=0)
    label(c, L, 320, "Check the proofs", "title", 19)
    y = paragraph(c, L, 304, f"All {len(entries)} named results use Lean 4.36.0 and Std. "
                  "Run the following commands at the repository root. The second compares the six "
                  "second-year modules with Verification.md. Only --update rewrites that report.",
                  "text", 11.5, R-L, 15.5)
    y = codebox(c, y-7, "lake build MathBooks.AbstractAlgebra\npython tools/year2.py", 1, accent)
    y = paragraph(c, L, y, "To check just this volume, download the standalone project below. "
                  "Its Audit.lean queries every theorem. The kernel replay checks the formal terms. "
                  "The English arguments and figures require separate mathematical review.",
                  "text", 11.5, R-L, 15.5)
    for j, (name, url) in enumerate([
        ("Lean project", "https://aitobit.github.io/math-books/verification/AbstractAlgebra/AbstractAlgebra.zip"),
        ("Proof dependencies", "https://aitobit.github.io/math-books/verification/AbstractAlgebra/"),
        ("Read by lesson", "https://aitobit.github.io/math-books/read/abstract-algebra/")]):
        x = L + 175*j
        label(c, x, 111, name, "bold", 11, accent)
        c.linkURL(url, (x, 106, x+140, 126), relative=0)
    pairs = sorted(at.items(), key=lambda item: item[0].lower())
    mid = (len(pairs)+1)//2
    for i, batch in enumerate((pairs[:mid], pairs[mid:])):
        key = f"proofs{i}"
        heading = f"Proofs   /   {batch[0][0]} – {batch[-1][0]}"
        label(c, L+255*i, 72, heading, "bold", 10.2, accent)
        c.linkRect("", key, (L+255*i, 65, L+255*i+242, 87), thickness=0)
    for i, batch in enumerate((pairs[:mid], pairs[mid:])):
        c.showPage()
        bookmark(c, f"proofs{i}", f"Proof index {i+1}")
        nav(c, title, start+i+1, accent)
        label(c, L, 743, "Proof index", "title", 25)
        label(c, R, 744, f"{i+1}   /   2", "bold", 12, accent, "right")
        label(c, L, 711, "Select a declaration to see the full proof and its hypotheses.", "ui", 12)
        rows = (len(batch)+1)//2
        for n, (name, pg) in enumerate(batch):
            x, top = L + (n//rows)*258, 672 - 21.3*(n%rows)
            label(c, x, top, name, "code", min(10, 202/width(name, "code", 1)))
            label(c, x+230, top, str(pg), "bold", 11, accent, "right")
            c.linkRect("", f"p{pg}", (x, top-5, x+232, top+14), thickness=0)
        label(c, L, 66, f"Go to proof index {2-i}", "bold", 11, accent)
        c.linkRect("", f"proofs{1-i}", (L, 62, L+176, 79), thickness=0)
    c.showPage()


def print_book(module, preview=False):
    if module == "LinearOptimization":
        from print_optimization import print_book as print_optimization
        return print_optimization(preview)
    if module == "Manifolds":
        raise ValueError("Run book.py in Year 2/Semester 1/manifolds for the combined course")
    if module == "FiniteProbability":
        import sys
        from print_finite import render
        return render(sys.modules[__name__], preview)
    semester = SEMESTERS[module]
    src = read(module)
    entries = inspect(module, src)
    title, intro, lessons = sections(src)
    accent = ACCENTS[list(SEMESTERS).index(module)]
    if module == "AbstractAlgebra":
        fm.registerFont(TTFont("SansB", fm.getFont("bold").face.filename))
        for i in algebra.FIGURES:
            lessons[i-1][2].insert(0, [("algebra-figure", i)])
    directory = ROOT / f"Year 2/Semester {semester}"
    path = directory / (module + ".pdf")
    c = Canvas(str(path), pagesize=(W, H), invariant=1, pageCompression=1)
    c.setTitle(title)
    c.setAuthor("Math Books")
    c.setSubject("Year 2 mathematics in Lean 4")
    bookmark(c, "cover", title)
    c.setFillColor(HexColor(INK))
    c.rect(0, 0, W, H, fill=1, stroke=0)
    label(c, L, 778, "MATHEMATICS     /     YEAR  02", "bold", 11, "#B8DAD6")
    label(c, R, 778, f"SEMESTER  0{semester}", "bold", 11, "#B8DAD6", "right")
    c.setStrokeColor(HexColor("#56707B"))
    c.line(L, 760, R, 760)
    font_size = min(45, 490 / width(title, "title", 1))
    label(c, L, 662, title, "title", font_size, "#FFFFFF")
    label(c, L, 620, "Statements, proofs and workshops in Lean 4", "ui", 17, "#D4E6EB")
    c.setFillColor(HexColor("#F3F8F9"))
    c.rect(L, 236, R-L, 310, fill=1, stroke=0)
    c.saveState()
    c.translate(L, 236)
    caption = diagram(c, module, accent)
    c.restoreState()
    paragraph(c, L, 213, caption, "ui", 13, R-L, 17, "#DEECEF")
    c.line(L, 111, R, 111)
    label(c, L, 76, f"{len(lessons)} lessons     /     {len(entries)} checked proofs", "bold", 13, "#FFFFFF")
    label(c, R, 76, "Open contents  ›", "bold", 13, "#B8DAD6", "right")
    c.linkRect("", "contents", (R-125, 64, R, 102), thickness=0)
    c.showPage()
    pages, first, at = [], [], {}
    for i, (heading, scope, groups) in enumerate(lessons, 1):
        if module == "ComplexPlane" and i in complex_figures.NOTES:
            groups.insert(0, [("figure", i)])
        first.append(3 + len(pages))
        for j, (blocks, factor) in enumerate(paginate(scope, groups, accent)):
            for block in blocks:
                for kind, body in block:
                    if kind == "code":
                        for name in THEOREM.findall(body):
                            at[name] = 3 + len(pages)
            pages.append((i, j, heading, scope, blocks, factor))
    assert set(at) == {e.name for e in entries}
    last = 3 + len(pages) + int(module == "ComplexPlane")
    algebra_book = module == "AbstractAlgebra"
    end = last + 2 if algebra_book else last
    bookmark(c, "contents", "Contents and reading routes")
    nav(c, title, 2, accent)
    label(c, L, 742, "Contents and reading routes", "title", 26)
    if module == "ComplexPlane":
        label(c, R, 744, "Subject index  ›", "bold", 11, accent, "right")
        c.linkRect("", "topics", (R-97, 736, R, 762), thickness=0)
    y = 714
    for p in intro.split("\n\n"):
        y = paragraph(c, L, y, p, "text", 11.6, R-L, 15.6) - 7
    y -= 18
    step = min(31, (y-67) / (len(lessons)+1))
    if step < (17 if module == "ComplexPlane" else 20):
        raise ValueError(f"{module}: shorten the introduction")
    for i, ((heading, _, _), pg) in enumerate(zip(lessons + [("Verification and proof index", "", [])],
                                                  first + [last]), 1):
        key = f"s{i}" if i <= len(lessons) else "index"
        c.line(L, y+step-8, R, y+step-8)
        label(c, L, y, f"{i:02}" if key != "index" else "A", "bold", 11, accent)
        label(c, L+37, y, heading, "ui", 12.6)
        label(c, R, y, str(pg), "bold", 11.4, accent, "right")
        c.linkRect("", key, (L, y-5, R, y+step-6), thickness=0)
        y -= step
    c.showPage()
    for pg, (i, j, heading, scope, blocks, factor) in enumerate(pages, 3):
        if not j:
            bookmark(c, f"s{i}", f"{i}. {heading}")
        c.bookmarkPage(f"p{pg}")
        nav(c, title, pg, accent, scope)
        label(c, L, 754, f"{i:02}", "bold", 15, accent)
        text = heading + ("   ·   continued" if j else "")
        size = min(22, (R-L-40)/width(text, "title", 1))
        label(c, L+37, 753, text, "title", size)
        y = 728
        for group in blocks:
            y = draw_group(c, y, group, factor, accent)
        c.showPage()
    if algebra_book:
        algebra_index(c, title, accent, entries, at, first, last)
    else:
        if module == "ComplexPlane":
            bookmark(c, "topics", "Subject index and notation")
            nav(c, title, end - 1, accent)
            complex_index.print_topics(c, at, label, paragraph, accent)
            c.showPage()
        bookmark(c, "index", "Verification and proof index")
        nav(c, title, end, accent)
        label(c, L, 745, "Verification and proof index", "title", 26)
        y = paragraph(c, L, 722,
                      f"The {len(entries)} statements below correspond to named theorems. Select a name to go "
                      "to its proof. To check the entire book, run these commands from the repository root.",
                      "text", 11.6, R-L, 15.5)
        y = codebox(c, y-9, f"lake build MathBooks.{module}\npython tools/year2.py", 1, accent)
        y = paragraph(c, L, y, "Lean 4.36.0 checks the declarations, including the worked examples and solutions. "
                      "The second command checks the project and reports which foundational axioms each "
                      "proof uses in Verification.md. The prose and diagrams explain the proofs. Lean "
                      "checks the formal statements in their stated domains.", "text", 11.6, R-L, 15.5)
        y -= 30
        rows = (len(entries) + 1) // 2
        step = min((y-69)/rows, 23)
        assert step > (12 if module == "ComplexPlane" else 14)
        for n, (name, pg) in enumerate(sorted(at.items(), key=lambda item: item[0].lower())):
            x = L + (n//rows) * 261
            top = y - step * (n % rows)
            label(c, x, top, name, "code", min(9.4, 208 / width(name, "code", 1)))
            label(c, x+237, top, str(pg), "bold", 10.4, accent, "right")
            c.linkRect("", f"p{pg}", (x, top-4, x+239, top+step-4), thickness=0)
        c.showPage()
    c.save()
    print(module, end, "pages,", len(entries), "proofs", first)
    if not preview:
        def link(t, n):
            return f"[{t}](books/{module}.pdf#page={n})"
        src = LINK.sub("", src)
        src = re.sub(r"^# .+\n", lambda m: m[0] + "\n" + link("Open book", 1)
                     + " · " + link("Reading routes", 2) + "\n", src, count=1, flags=re.M)
        src = HEADING.sub(lambda h: h[0] + "\n\n" + link(f"Page {first[int(h[1])-1]}", first[int(h[1])-1]), src)
        src = re.sub(r"\nend MathBooks\.", "\n/-!\n" + link("Verification and proof index", last)
                     + "\n-/\n\nend MathBooks.", src)
        src = re.sub(r"\n/-!\s*-/\n", "\n", src)
        src = re.sub(r"\n{3,}", "\n\n", src)
        (ROOT / "MathBooks" / (module+".lean")).write_text(src, encoding="utf-8", newline="\n")
        if algebra_book:
            metadata = dict(pages=end, chapters=first, proofs=at, verification=last,
                            figures=algebra.FIGURES, sourceHash=sha256(src.encode()).hexdigest(),
                            pdfHash=sha256(path.read_bytes()).hexdigest())
            (algebra.ART / "edition.json").write_text(json.dumps(metadata, indent=2,
                ensure_ascii=False) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fonts", type=Path, required=True)
    parser.add_argument("--preview", action="store_true", help="do not update page links in Lean")
    parser.add_argument("modules", nargs="*")
    args = parser.parse_args()
    for name, font in FONTS.items():
        if name == "title" and not (args.fonts / (font+".ttf")).exists():
            font = FONTS["text"]
        fm.registerFont(TTFont(name, str(args.fonts / (font + ".ttf"))))
    for module in args.modules or [m for m in SEMESTERS if m != "Manifolds"]:
        print_book(module, args.preview)
