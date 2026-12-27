"""Print the longer optimization course with illustrated lessons and two indexes."""
from itertools import combinations
import json
import re
from hashlib import sha256
from pathlib import Path
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
from print_year2 import (ROOT, INK, MUTED, RULE, L, R, W, H, LINK, HEADING, THEOREM,
                         bookmark, codebox, draw_group, inspect, label, nav, paragraph,
                         read, sections, width, wrap)
from optimization_figures import CAPTIONS, GREEN, RUST, figure
from year2_figures import diagram

MODULE = "LinearOptimization"
TITLE = "Linear Optimization"
TERMS = [
    ("Admissible time window", 14), ("Basic solution", 10), ("Bounded objective", 1),
    ("Budget sensitivity", 11), ("Capacity price", 7), ("Certificate of failure", 8),
    ("Column cost", 18), ("Complementary slackness", 9), ("Convex combination", 4),
    ("Cut capacity", 23), ("Degeneracy", 24), ("Dictionary", 10),
    ("Dot product", 18), ("Dual feasibility", 18), ("Elimination", 3),
    ("Endpoint test", 12), ("Face", 5), ("Farkas certificate", 8),
    ("Feasibility", 1), ("Finite sums", 17), ("Flow conservation", 23),
    ("Fourier–Motzkin elimination", 3), ("Game value", 13), ("Half-plane", 4),
    ("Integer relaxation", 25), ("Matching prices", 20), ("Matrix slackness", 19),
    ("Maximum flow", 23), ("Minimax fit", 2), ("Objective coefficient", 21),
    ("Optimal edge", 21), ("Pivot", 10), ("Primal feasibility", 18),
    ("Projection", 15), ("Ratio test", 24), ("Recession direction", 6),
    ("Robust constraint", 12), ("Saddle point", 13), ("Shadow prices at a kink", 20),
    ("Simplex method", 10), ("Slack", 9), ("Strong duality for windows", 16),
    ("Theorem of alternatives", 15), ("Transportation", 22), ("Unboundedness", 6),
    ("Vertex", 5), ("Weak duality", 7), ("Zero step", 24)
]


def draw(c, y, group, factor, n):
    for kind, body in group:
        if kind != "figure":
            y = draw_group(c, y, [(kind, body)], factor, GREEN)
            continue
        if c:
            c.saveState()
            c.translate(L, y-161)
            figure(n, c)
            c.restoreState()
        y = paragraph(c, L, y-166, f"Figure {n}.  {body}", "ui", 10.6, R-L, 13, MUTED)-11
    return y


def paginate(n, groups, scope):
    if n in CAPTIONS:
        groups[0].insert(1, ("figure", CAPTIONS[n]))
    bottom = 65 + 12 * len(wrap(scope, "ui", 9.8, R-L-51))
    for k in range(2, len(groups)+1):
        for factor in (1.15, 1.10, 1.05, 1.0, .97):
            heights = [-draw(None, 0, g, factor, n) for g in groups]
            candidates = []
            for cuts in combinations(range(1, len(groups)), k-1):
                bounds = (0, *cuts, len(groups))
                ranges = list(zip(bounds, bounds[1:]))
                sizes = [sum(heights[a:b]) for a, b in ranges]
                if max(sizes) <= 725-bottom:
                    candidates.append((max(sizes)-min(sizes), ranges))
            if candidates:
                return [(groups[a:b], factor) for a, b in min(candidates)[1]]
    raise ValueError(f"Split an oversized group in lesson {n}")


def print_book(preview=False):
    src = read(MODULE)
    entries = inspect(MODULE, src)
    title, intro, lessons = sections(src)
    pages, first, at = [], [], {}
    for i, (heading, scope, groups) in enumerate(lessons, 1):
        first.append(4 + len(pages))
        for j, (blocks, factor) in enumerate(paginate(i, groups, scope)):
            for block in blocks:
                for kind, body in block:
                    if kind == "code":
                        for name in THEOREM.findall(body):
                            at[name] = 4 + len(pages)
            pages.append((i, j, heading, scope, blocks, factor))
    end = 5 + len(pages)
    assert set(at) == {e.name for e in entries}
    path = ROOT / "Year 2/Semester 2/LinearOptimization.pdf"
    c = Canvas(str(path), pagesize=(W, H), invariant=1, pageCompression=1)
    c.setTitle(TITLE)
    c.setAuthor("AItoBit")
    c.setSubject("Feasible plans, prices and certificates in Lean 4")
    bookmark(c, "cover", TITLE)
    c.setFillColor(HexColor(INK))
    c.rect(0, 0, W, H, fill=1, stroke=0)
    label(c, L, 778, "MATHEMATICS     /     YEAR  02", "bold", 11, "#B8DAD6")
    label(c, R, 778, "SEMESTER  02", "bold", 11, "#B8DAD6", "right")
    c.setStrokeColor(HexColor("#56707B"))
    c.line(L, 760, R, 760)
    label(c, L, 662, TITLE, "title", 45, "#FFFFFF")
    label(c, L, 620, "Feasible plans, prices and certificates in Lean 4", "ui", 17, "#D4E6EB")
    c.setFillColor(HexColor("#F3F8F9"))
    c.rect(L, 236, R-L, 310, fill=1, stroke=0)
    c.saveState()
    c.translate(L, 236)
    diagram(c, MODULE, GREEN)
    c.restoreState()
    paragraph(c, L, 208, "A plan earns ten. How can we tell that no other plan earns more?",
              "text", 14, R-L, 19, "#DEECEF")
    c.line(L, 111, R, 111)
    label(c, L, 76, f"{len(lessons)} lessons     /     {len(entries)} checked proofs", "bold", 13, "#FFFFFF")
    label(c, R, 76, "Open contents  ›", "bold", 13, "#B8DAD6", "right")
    c.linkRect("", "contents", (R-125, 64, R, 102), thickness=0)
    c.showPage()

    def frame(pg, heading, key=None, scope=None):
        if key:
            bookmark(c, key, heading)
        nav(c, TITLE, pg, GREEN, scope)
        label(c, L+157, 26, "Subject index", "bold", 10, GREEN)
        c.linkRect("", "subjects", (L+155, 20, L+224, 40), thickness=0)
        if key:
            label(c, L, 743, heading, "title", 26)

    frame(2, "Contents", "contents")
    items = [("guide", "Reading routes and notation", 3)]
    items += [(f"s{i}", f"{i:02}    {item[0]}", first[i-1]) for i, item in enumerate(lessons, 1)]
    items += [("subjects", "Subject index", end-1), ("index", "Verification and proof index", end)]
    for i, (key, text, num) in enumerate(items):
        y = 707-23.4*i
        color = GREEN if i in (0, len(items)-1, len(items)-2) else INK
        label(c, L, y, text, "ui", 12.4, color)
        label(c, R, y, str(num), "bold", 11.6, GREEN, "right")
        c.setStrokeColor(HexColor(RULE))
        c.line(L, y-6, R, y-6)
        c.linkRect("", key, (L, y-6, R, y+15), thickness=0)
    c.showPage()

    frame(3, "Reading routes and notation", "guide")
    y = 716
    for p in intro.split("\n\n"):
        y = paragraph(c, L, y, p, "text", 12.2, R-L, 17.4)-11
    label(c, L, y-22, "Read the claim before the code", "title", 18, GREEN)
    y -= 42
    for p in [
        "A proof of feasibility checks one point. A proof of optimality compares that point with every feasible competitor. In Lesson 1 cover the proof of plantBound and try to obtain the profit coefficients by adding copies of the constraints.",
        "Read the left column below as Lean and the right column as mathematics. The symbol ∧ requires both claims. An implication → starts from an assumption. A double arrow ↔ calls for both directions.",
    ]:
        y = paragraph(c, L, y, p, "text", 12, R-L, 17)-10
    for a, b in [("x : Rat", "x is a rational number, a fraction of integers with nonzero denominator."),
                 ("∀ x, P x", "For every x in the stated domain, P holds."),
                 ("∃ x, P x", "Some x in the domain satisfies P."),
                 ("h : Plant x y", "The name h records all five constraints at once."),
                 ("by grind", "Lean searches for deductions and checks the resulting proof term.")]:
        label(c, L, y-12, a, "code", 10.5, GREEN)
        y = paragraph(c, L+125, y, b, "ui", 11.8, R-L-125, 15)-10
    assert y > 45
    c.showPage()

    for pg, (i, j, heading, scope, blocks, factor) in enumerate(pages, 4):
        if not j:
            bookmark(c, f"s{i}", f"{i}. {heading}")
        c.bookmarkPage(f"p{pg}")
        frame(pg, heading, scope=scope)
        label(c, L, 754, f"{i:02}", "bold", 15, GREEN)
        text = heading + ("   ·   continued" if j else "")
        label(c, L+37, 753, text, "title", min(22, (R-L-40)/width(text, "title", 1)))
        y = 725
        for group in blocks:
            y = draw(c, y, group, factor, i)
        assert y >= 65 + 12 * len(wrap(scope, "ui", 9.8, R-L-51))
        c.showPage()

    frame(end-1, "Subject index", "subjects")
    paragraph(c, L, 715, "Select a topic to return to its lesson. For individual Lean declarations, use the proof index on the next page.", "text", 12, R-L, 17)
    for k, (topic, lesson) in enumerate(TERMS):
        x, y = L+262*(k//24), 650-(k%24)*24
        label(c, x, y, topic, "ui", 11.8)
        label(c, x+234, y, str(first[lesson-1]), "bold", 11.2, GREEN, "right")
        c.linkRect("", f"s{lesson}", (x, y-5, x+235, y+15), thickness=0)
    c.showPage()
    frame(end, "Verification and proof index", "index")
    y = paragraph(c, L, 722, f"Each of the {len(at)} named results has an English argument and a Lean proof. Select a name to open its page. To reproduce the check from the repository root, run", "text", 11.4, R-L, 15)
    y = codebox(c, y-8, "lake build MathBooks.LinearOptimization\npython3 tools/year2.py", 1.07, GREEN)
    y = paragraph(c, L, y, "Lean 4.36.0 checks the formal statements. Verification.md lists their foundational dependencies. Read the English hypotheses and figures separately. The matrix theorems check dual bounds and equality conditions. Existence of matching prices is proved for windows and the factory family.", "text", 11, R-L, 14)
    y -= 22
    rows = (len(at)+1)//2
    step = (y-67)/(rows-1)
    assert step > 12
    for k, name in enumerate(sorted(at, key=str.lower)):
        x, top = L+260*(k//rows), y-(k%rows)*step
        label(c, x, top, name, "code", 9.7)
        label(c, x+238, top, str(at[name]), "bold", 10, GREEN, "right")
        c.linkRect("", f"p{at[name]}", (x, top-3, x+240, top+step-3), thickness=0)
    c.showPage()
    c.save()
    print(MODULE, end, "pages,", len(entries), "proofs", first)
    if preview:
        return

    def link(text, pg):
        return f"[{text}](books/{MODULE}.pdf#page={pg})"

    src = LINK.sub("", src)
    src = re.sub(r"^# .+\n", lambda m: m[0] + "\n" + link("Open book", 1)
                 + " · " + link("Reading routes", 3) + "\n", src, count=1, flags=re.M)
    src = HEADING.sub(lambda h: h[0] + "\n\n" + link(f"Page {first[int(h[1])-1]}", first[int(h[1])-1]), src)
    src = re.sub(r"\nend MathBooks\.", "\n/-!\n" + link("Verification and proof index", end)
                 + "\n-/\n\nend MathBooks.", src)
    src = re.sub(r"\n/-!\s*-/\n", "\n", src)
    src = re.sub(r"\n{3,}", "\n\n", src)
    (ROOT / "MathBooks" / (MODULE+".lean")).write_text(src, encoding="utf-8", newline="\n")
    report = {"chapters": first, "pages": end, "proofs": at,
              "source": sha256(src.encode()).hexdigest(), "pdf": sha256(path.read_bytes()).hexdigest()}
    (ROOT/"tools/print-map/LinearOptimization.json").write_text(json.dumps(report, indent=2)+"\n")

