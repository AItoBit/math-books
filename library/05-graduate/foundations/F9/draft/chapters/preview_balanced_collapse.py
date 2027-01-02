"""Assemble the F9 closure and collapse block and measure pagination in a clean checkout."""

from pathlib import Path
import re
import subprocess


DRAFT = Path(__file__).resolve().parents[1]
ROOT = DRAFT.parents[4]


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return text.replace(old, new)


class PageBudgetError(ValueError):
    """The measured page budget cannot fit the requested sections."""


def fit_print_budget(manuscript_text, dedicated_listings, source, rejected, compact):
    """Choose additional spreads from measured whitespace in the current PDF."""
    from collections import Counter
    import json
    import pymupdf

    edition = ROOT / "curriculum" / "05-graduate" / "F9-forcing"
    audit = json.loads((edition / "audit.json").read_text(encoding="utf-8"))
    rows = audit["sections"]
    ordered = re.findall(r"^### (\d+\.\d+[a-z]?)  ", manuscript_text, re.M)
    expected = len(ordered) - len(rows) + len(dedicated_listings) - 5
    if len(rows) != 639 or len(ordered) != 646 or audit["pages"] != 510:
        raise ValueError("The continuation requires the verified 639-section, 510-page baseline.")

    import ast

    generator = DRAFT / "print" / "build.py"
    existing = ast.literal_eval(source.split("SPREADS = ", 1)[1].split("\nextra = ", 1)[0].strip())
    previous_pairs = ast.literal_eval(next(line.split(" = ", 1)[1] for line in source.splitlines()
                                           if line.startswith("PAIRS = ")))
    occupied = {label for group in existing + previous_pairs for label in group}
    fixed_leads = {a for a, _, _ in existing}
    uses = Counter(page for row in rows for page in {row["page"], row["listing_page"]})
    geometry = {}
    with pymupdf.open(edition / "Forcing.pdf") as pdf:
        for i, row in enumerate(rows):
            page = row["page"]
            if row["number"] in occupied:
                continue
            listing = row["listing_page"]
            if uses[page] != 1 or uses[listing] != 1:
                continue
            def measured_bottom(leaf):
                return max(w[3] for w in leaf.get_text("words") if w[3] < leaf.rect.height-54)
            leaf = pdf[page-1]
            code_leaf = pdf[listing-1]
            markers = code_leaf.search_for("LEAN 4")
            if len(markers) != 1:
                continue
            bottom = measured_bottom(code_leaf)
            if page == listing:
                split = markers[0].y0
                geometry[i] = (bottom-65, split-65, bottom-split)
            else:
                geometry[i] = (None, measured_bottom(leaf)-65, bottom-65)

    groups = {}
    for i, a in enumerate(rows):
        if i not in geometry:
            continue
        chapter = a["number"].split(".")[0]
        for width in (2, 3):
            block = rows[i:i + width]
            if len(block) != width or not all(i+j in geometry for j in range(width)):
                continue
            if (any(row["number"].split(".")[0] != chapter for row in block)
                    or any(right["page"] != left["listing_page"] + 1
                           for left, right in zip(block, block[1:]))):
                continue
            if geometry[i][0] is None or geometry[i+width-1][0] is None:
                continue
            labels = tuple(row["number"] for row in block)
            if labels in rejected:
                continue
            if width == 2:
                peak = geometry[i][0] + geometry[i+1][0]
            else:
                peak = max(geometry[i][0] + geometry[i+1][1],
                           geometry[i+1][2] + geometry[i+2][0])
            saving = block[-1]["listing_page"] - a["page"] + 1 - (width - 1)
            groups[i, width] = (round(peak), saving)

    remaining_fixed = {i for i, row in enumerate(rows) if row["number"] in fixed_leads}
    last_fixed = max(remaining_fixed, default=-1)
    best = {}
    unreachable = float("inf"), ()
    for i in range(len(rows), -1, -1):
        for count in range(expected, -1, -1):
            if count == expected:
                best[i, count] = unreachable if count % 2 and i <= last_fixed else (0, ())
                continue
            if i == len(rows) or (i in remaining_fixed and count % 2):
                best[i, count] = unreachable
                continue
            score, picked = best[i+1, count]
            for width in (2, 3):
                if (i, width) not in groups or (width == 3 and (rows[i]["page"]-count) % 2):
                    continue
                trial, saving = groups[i, width]
                if count + saving > expected:
                    continue
                later, chosen = best[i+width, count+saving]
                cost = max(trial, later)
                if cost < score:
                    score, picked = cost, ((i, width), *chosen)
            best[i, count] = score, picked
    score, picks = best[0, 0]
    if sum(groups[pick][1] for pick in picks) != expected:
        raise PageBudgetError(f"No candidate layout for {expected} recovered pages.")
    pairs, spreads = [], []
    for i, width in picks:
        group = tuple(row["number"] for row in rows[i:i+width])
        (pairs if width == 2 else spreads).append(group)
    insert = "".join(f"    {spread!r},\n" for spread in spreads)
    source = replace_once(source, "\n]\nextra = set(", "\n" + insert + "]\nextra = set(")
    extra = source.split("extra = set(", 1)[1].split(")\n", 1)[0]
    split_in_spread = {group[1] for group in spreads}
    additions = [number for number in ast.literal_eval(extra) if number not in split_in_spread]
    additions.extend(dedicated_listings)
    source = replace_once(source, "extra = set(" + extra + ")", "extra = set(" + repr(additions) + ")")
    old_wrap = '", "16.158", "16.159"}:'
    new_wrap = old_wrap[:-2] + ", " + ", ".join(f'"{number}"' for number in ordered[-(len(ordered) - len(rows)):]) + "}:"
    source = replace_once(source, old_wrap, new_wrap)

    for label, fresh in (("PACKED_START", [g[0] for g in pairs + spreads]),
                         ("PACKED_END", [g[-1] for g in pairs + spreads]),
                         ("PAIRS", pairs)):
        old = next(line for line in source.splitlines() if line.startswith(label + " = "))
        previous = ast.literal_eval(old.split(" = ", 1)[1])
        source = replace_once(source, old, label + " = " + repr(previous + fresh))
    # Keep every named guide and solution target while sharing index pages.
    offsets = (0, 0, 0, 1, 1, 1, 2, 3, 3)
    source = replace_once(source, "starts, listings, guide_start = pagination()",
                          "starts, listings, guide_start = pagination()\n"
                          + "GUIDE_OFFSETS = " + repr(offsets))
    start = source.index("    for i, (title, entries) in enumerate(study_guide(), 1):", source.index("def typeset("))
    end = source.index('    appendix = r"""', start)
    old = source[start:end]
    content_start = old.index("        for para in entries:\n")
    content_end = old.index(r'        pages.append(r"\endgroup\bottomline")')
    rebuild = r'''    for i, (title, entries) in enumerate(study_guide(), 1):
        page = guide_start + GUIDE_OFFSETS[i - 1]
        index.append(rf"\hyperlink{{guide{i}}}{{{tex(title)}\hfill {page}}}\par")
        if i in (1, 4, 7, 8):
            pages.append(r"\topline{STUDY GUIDE AND INDEXES}")
            pages.append(r"\begingroup")
            pages.append(r"\setlength\columnsep{13pt}\setlength\multicolsep{0pt}"
                         r"\begin{multicols}{2}\raggedcolumns")
        pages.append(rf"\hypertarget{{guide{i}}}{{}}\pdfbookmark[1]{{{tex(title)}}}{{g{i}}}")
        pages.append(r"{\normalsize\bfseries " + tex(title) + r"\par}")
        if i <= 3:
            pages.append(r"\fontsize{9.8pt}{10.8pt}\selectfont\setlength\parskip{1.1pt}")
        elif i <= 6:
            pages.append(r"\fontsize{9pt}{10.1pt}\selectfont\setlength\parskip{0.25pt}")
        else:
            pages.append(r"\fontsize{9.0pt}{10.0pt}\selectfont\setlength\parskip{0.4pt}")
'''
    if compact:
        rebuild = rebuild.replace("9.8pt}{10.8pt", "9.5pt}{10.4pt")
        rebuild = rebuild.replace("9pt}{10.1pt", "8.8pt}{9.8pt")
    rebuild += old[content_start:content_end]
    rebuild += r'''        if i in (3, 6, 7, 9):
            pages.append(r"\end{multicols}")
            pages.append(r"\endgroup\bottomline")
        else:
            pages.append(r"\medskip")
'''
    source = source[:start] + rebuild + source[end:]
    source = replace_once(source, "guide_start + len(study_guide())", "guide_start + max(GUIDE_OFFSETS) + 1")
    source = replace_once(source, "guide_start+i-1", "guide_start+GUIDE_OFFSETS[i-1]")
    source = replace_once(source,
                          "expected = len(pdf.pages) - len(study_guide()) - 2 + i",
                          "expected = guide_start + GUIDE_OFFSETS[i-1] - 1")
    proof_start = source.index('        for para in d["paragraphs"]:', source.index("def typeset("))
    proof_end = source.index('        if num == "6.26":', proof_start)
    source = (source[:proof_start] + r'''        if num in {"16.164", "16.165"}:
            pages.append(r"\begingroup\setlength\columnsep{18pt}\setlength\multicolsep{0pt}"
                         r"\begin{multicols}{2}\raggedcolumns")
            pages.append(r"\fontsize{10.2pt}{11.8pt}\selectfont\setlength\parskip{3pt}")
''' + source[proof_start:proof_end] + r'''        if num in {"16.164", "16.165"}:
            pages.append(r"\end{multicols}\endgroup")
''' + source[proof_end:])

    source = replace_once(source, r"\newcommand{\bottomline}",
                          r"\newcommand{\ForcingCompactListing}{\fontsize{8.8pt}{10.0pt}\selectfont}"
                          + "\n" + r"\newcommand{\bottomline}")
    old_size = r'''        size = r"\footnotesize" if len(d["code"].splitlines()) > 21 else r"\small"'''
    source = replace_once(source, old_size, old_size
                          + '\n        if num in {"16.164", "16.165"}:\n'
                          + r'''            size = r"\ForcingCompactListing"''')
    source = replace_once(source, "            for i, leaf in enumerate(reader.pages[:15], 1):",
                          '''            for label, page in (*starts.items(), *((f"guide{i}", guide_start+GUIDE_OFFSETS[i-1])
                                                        for i, _ in enumerate(study_guide(), 1))):
                if not (label.startswith("guide") or label.startswith("16.16")):
                    continue
                key = label if label.startswith("guide") else "sec" + label
                if key in dest:
                    print(f"Tail anchor {key}: wanted {page}, observed {reader.get_destination_page_number(dest[key]) + 1}")
            for i, leaf in enumerate(reader.pages[guide_start-1:], guide_start):
                tail = leaf.extract_text().splitlines()
                print(f"Guide page {i}: {len(tail)} lines, first {tail[:3]}, last {tail[-3:]}")
            for i, leaf in enumerate(reader.pages[:15], 1):''')
    generator.write_text(source, encoding="utf-8")
    print(f"Proposed {expected} recovered pages at a measured peak of {score}pt; "
          f"pairs={pairs}; facing spreads={spreads}", flush=True)
    return pairs + spreads


def rebalance_solution_index(source, expected):
    start = source.index("### G. Worked solutions,")
    tail = source[start:]
    if not tail.strip().endswith("-/"):
        raise ValueError("Check the end of the worked-solution index.")
    entries = []
    for line in tail.splitlines():
        if line.startswith("Solution "):
            entries.append(line)
        elif line and not line.startswith(("### G.", "### H.", "### I.", "-/")):
            raise ValueError(f"Unexpected solution-index line: {line!r}")
    if len(entries) != expected:
        raise ValueError(f"Expected {expected} solution entries, got {len(entries)}")
    pages = []
    middle = expected // 2
    tail = middle + (expected - middle + 1) // 2
    batches = (entries[:middle], entries[middle:tail], entries[tail:])
    for label, batch in zip(("G", "H", "I"), batches, strict=True):
        first, last = batch[0].split()[1], batch[-1].split()[1]
        heading = f"### {label}. Worked solutions, {first} to {last}"
        pages.append("\n\n".join([heading, *batch]))
    return source[:start] + "\n\n".join(pages) + "\n-/\n"


BLOCKS = [("ClosureAndCollapse", "closure-and-collapse", 35, 160, 166)]


def assemble(source, ledger, blocks):
    end = "end MathBooks.Forcing\n"
    heading = next(line for line in source.splitlines() if line.startswith("Solution 16.159 · "))
    exercises = []
    for name, book, obligations, first, last in blocks:
        fragment = (DRAFT / "chapters" / f"{name}.lean").read_text(encoding="utf-8")
        opening = "namespace MathBooks.Forcing\n"
        if fragment.count(opening) != 1 or not fragment.endswith(end):
            raise ValueError(f"Unexpected namespace boundaries in {name}")
        content = fragment.split(opening, 1)[1][:-len(end)].strip()
        numbered = re.findall(r"^### 16\.(\d+)  ", content, re.M)
        if [int(number) for number in numbered] != list(range(first, last + 1)):
            raise ValueError(f"Unexpected section numbering in {name}")
        if f"### 16.{first}  " in source:
            raise ValueError(f"The manuscript already contains the start of {name}")
        source = replace_once(source, end, content + "\n\n" + end)
        header, *rows = (DRAFT / "chapters" / f"{book}.tsv").read_text(encoding="utf-8").splitlines()
        if header != ledger.splitlines()[0] or len(rows) != obligations:
            raise ValueError(f"Unexpected obligation ledger for {name}")
        ledger = ledger.rstrip("\n") + "\n" + "\n".join(rows) + "\n"
        for number, title, stars in re.findall(
            r"^### (16\.\d+)  Exercise\. ([^\n]+)\n(?:(?!^### ).)*?\*\*Difficulty\.\*\* (★+)", content, re.M | re.S
        ):
            exercises.append(f"Solution {number} · {stars} · {title}")
    source = replace_once(source, heading, "\n\n".join([heading, *exercises]))
    if len(exercises) != 2:
        raise ValueError(f"Expected two new solution entries, got {len(exercises)}")
    return rebalance_solution_index(source, 186), ledger



def main():
    import runpy
    from pypdf import PdfReader

    dirty = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True
    )
    if dirty:
        raise SystemExit("Render the preview in a clean, disposable checkout.")
    manuscript = ROOT / "MathBooks" / "Forcing.lean"
    ledger = DRAFT / "obligations.tsv"
    generator = DRAFT / "print" / "build.py"
    original = generator.read_text(encoding="utf-8")
    proposed, proposed_ledger = assemble(manuscript.read_text(encoding="utf-8"),
                                         ledger.read_text(encoding="utf-8"), BLOCKS)
    manuscript.write_text(proposed, encoding="utf-8")
    ledger.write_text(proposed_ledger, encoding="utf-8")
    from contextlib import redirect_stdout
    from io import StringIO

    numbered = re.findall(r"^### (\d+\.\d+[a-z]?)  ", proposed, re.M)
    rank = {label: i for i, label in enumerate(numbered)}
    for compact in (False, True):
        listings = ()
        rejected = set()
        accepted = False
        for attempt in range(2):
            try:
                groups = fit_print_budget(proposed, listings, original, rejected, compact)
            except PageBudgetError as issue:
                print(issue, flush=True)
                break
            diagnostics = StringIO()
            try:
                book = runpy.run_path(str(generator))
                lessons = list(book["sections"]())
                with redirect_stdout(diagnostics):
                    pages = book["typeset"](lessons)
            except (RuntimeError, ValueError) as issue:
                print(diagnostics.getvalue(), end="", flush=True)
                print(f"Pagination trial with listing pages {listings} failed: {issue}", flush=True)
                shifted = re.search(r"First shifted print anchor: sec(\d+\.\d+[a-z]?)", diagnostics.getvalue())
                if "First shifted print anchor: guide" in diagnostics.getvalue():
                    break
                before = rank[shifted[1]] if shifted else len(numbered)
                plausible = [group for group in groups if rank[group[0]] <= before]
                if not plausible:
                    break
                group = max(plausible, key=lambda group: rank[group[0]])
                rejected.add(group)
                print(f"Next trial excludes {group} after the first displaced anchor.", flush=True)
                continue
            print(diagnostics.getvalue(), end="", flush=True)
            accepted = True
            break
        if not accepted:
            continue
        if (pages, len(lessons)) != (510, 646):
            raise ValueError(f"Unexpected preview size: {pages} pages, {len(lessons)} lessons")
        pdf = PdfReader(book["OUT"] / "Forcing.pdf")
        anchors = pdf.named_destinations
        for number, page in book["starts"].items():
            anchor = anchors.get("sec" + number)
            if anchor is None or pdf.get_destination_page_number(anchor) + 1 != page:
                raise ValueError(f"Check print anchor {number} on page {page}")
        for i, offset in enumerate(book["GUIDE_OFFSETS"], 1):
            if pdf.get_destination_page_number(anchors["guide" + str(i)]) + 1 != book["guide_start"] + offset:
                raise ValueError(f"Check print guide target {i}")
        exercises = [item["number"] for item in lessons if item["title"].startswith("Exercise.")]
        indexed = [para.split()[1] for _, paras in book["study_guide"]()
                   for para in paras if para.startswith("Solution ")]
        if exercises != indexed or len(exercises) != 186:
            raise ValueError("Check the worked-solution index.")
        for number in exercises:
            if pdf.get_destination_page_number(anchors["sol" + number]) + 1 != book["starts"][number]:
                raise ValueError(f"Check print solution target {number}")
        print("Verified 510 pages, 646 section anchors and listings, and 186 solution targets.", flush=True)
        return
    raise SystemExit("No proposed print layout passed. Inspect the typesetting log.")


if __name__ == "__main__":
    main()
