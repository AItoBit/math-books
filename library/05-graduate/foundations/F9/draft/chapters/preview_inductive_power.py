"""Assemble the pending F9 sections in a disposable checkout for print review."""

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


def fit_print_budget(manuscript_text, dedicated_listings, legal_paper):
    """Choose additional spreads from measured whitespace in the current PDF."""
    from collections import Counter
    import json
    import pymupdf

    edition = ROOT / "curriculum" / "05-graduate" / "F9-forcing"
    audit = json.loads((edition / "audit.json").read_text(encoding="utf-8"))
    rows = audit["sections"]
    ordered = re.findall(r"^### (\d+\.\d+[a-z]?)  ", manuscript_text, re.M)
    expected = len(ordered) - len(rows) + len(dedicated_listings)
    if len(rows) != 590 or expected not in (10, 26, 32) or audit["pages"] != 510:
        raise ValueError("The continuation requires the verified 590-section, 510-page baseline.")

    import ast

    generator = DRAFT / "print" / "build.py"
    source = generator.read_text(encoding="utf-8")
    existing = ast.literal_eval(source.split("SPREADS = ", 1)[1].split("\nextra = ", 1)[0].strip())
    previous_pairs = ast.literal_eval(next(line.split(" = ", 1)[1] for line in source.splitlines()
                                           if line.startswith("PAIRS = ")))
    occupied = {label for group in existing + previous_pairs for label in group}
    fixed_leads = {a for a, _, _ in existing}
    uses = Counter(row["page"] for row in rows)
    geometry = {}
    with pymupdf.open(edition / "Forcing.pdf") as pdf:
        # Keep the measured A4 section heights as a conservative estimate on wider paper.
        text_height = (14 * 72 if legal_paper else pdf[0].rect.height) - 65 - 54
        for i, row in enumerate(rows):
            page = row["page"]
            if row["number"] in occupied:
                continue
            if page != row["listing_page"] or uses[page] != 1:
                continue
            leaf = pdf[page-1]
            markers = leaf.search_for("LEAN 4")
            if len(markers) != 1:
                continue
            bottom = max(w[3] for w in leaf.get_text("words") if w[3] < leaf.rect.height-54)
            split = markers[0].y0
            geometry[i] = (bottom-65, split-65, bottom-split)

    groups = {}
    for i, a in enumerate(rows):
        if i not in geometry:
            continue
        chapter = a["number"].split(".")[0]
        for width in (2, 3):
            block = rows[i:i + width]
            if len(block) != width or not all(i+j in geometry for j in range(width)):
                continue
            if any(row["page"] != a["page"] + j or row["number"].split(".")[0] != chapter
                   for j, row in enumerate(block)):
                continue
            if width == 2:
                peak = geometry[i][0] + geometry[i+1][0]
            else:
                peak = max(geometry[i][0] + geometry[i+1][1],
                           geometry[i+1][2] + geometry[i+2][0])
            groups[i, width] = round(peak)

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
                later, chosen = best[i+width, count+1]
                cost = max(groups[i, width], later)
                if cost < score:
                    score, picked = cost, ((i, width), *chosen)
            best[i, count] = score, picked
    score, picks = best[0, 0]
    if len(picks) != expected or 0.92 * score > text_height - 18:
        raise PageBudgetError(f"No layout for {expected} recovered pages: {score}pt")
    pairs, spreads = [], []
    for i, width in picks:
        group = tuple(row["number"] for row in rows[i:i+width])
        (pairs if width == 2 else spreads).append(group)
    insert = "".join(f"    {spread!r},\n" for spread in spreads)
    source = replace_once(source, "\n]\nextra = set(", "\n" + insert + "]\nextra = set(")
    extra = source.split("extra = set(", 1)[1].split(")\n", 1)[0]
    additions = ast.literal_eval(extra) + list(dedicated_listings)
    source = replace_once(source, "extra = set(" + extra + ")", "extra = set(" + repr(additions) + ")")
    old_wrap = '", "16.109", "16.110"}:'
    new_wrap = old_wrap[:-2] + ", " + ", ".join(f'"{number}"' for number in ordered[-(len(ordered) - len(rows)):]) + "}:"
    source = replace_once(source, old_wrap, new_wrap)

    for label, fresh in (("PACKED_START", [g[0] for g in pairs + spreads]),
                         ("PACKED_END", [g[-1] for g in pairs + spreads]),
                         ("PAIRS", pairs)):
        old = next(line for line in source.splitlines() if line.startswith(label + " = "))
        previous = ast.literal_eval(old.split(" = ", 1)[1])
        source = replace_once(source, old, label + " = " + repr(previous + fresh))
    old_breaks = next(line for line in source.splitlines() if line.startswith("    breaks = {"))
    sizes = ([52] if len(ordered) > 600 else [51]) * 11
    breaks = [ordered[sum(sizes[:i])] for i in range(1, len(sizes) + 1)]
    source = replace_once(source, old_breaks, "    breaks = {" + ", ".join(repr(x) for x in breaks) + "}")
    if legal_paper:
        source = replace_once(source, "paperwidth=210mm,paperheight=297mm",
                              "paperwidth=8.5in,paperheight=14in")
    source = replace_once(
        source,
        "    for line in lines.splitlines():",
        '    reports = re.sub(r"\[[^\[\]]*\]", lambda m: " ".join(m[0].split()), lines)\n'
        "    for line in reports.splitlines():",
    )
    generator.write_text(source, encoding="utf-8")
    print(f"Recovered {len(picks)} pages at a measured peak of {score}pt; "
          f"pairs={pairs}; facing spreads={spreads}", flush=True)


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
    size = expected // 3
    for i, label in enumerate(("G", "H", "I")):
        batch = entries[i * size:] if i == 2 else entries[i * size:(i + 1) * size]
        first, last = batch[0].split()[1], batch[-1].split()[1]
        heading = f"### {label}. Worked solutions, {first} to {last}"
        pages.append("\n\n".join([heading, *batch]))
    return source[:start] + "\n\n".join(pages) + "\n-/\n"


BLOCKS = [
    ("InfiniteRelativePower", "infinite-relative-power", 37, 111, 119),
    ("OrdinalPower", "ordinal-power", 39, 120, 127),
    ("BoundedRelativePower", "bounded-relative-power", 13, 128, 131),
    ("ApproximatingRelativePower", "approximating-relative-power", 14, 132, 135),
]


def assemble(source, ledger, blocks):
    end = "end MathBooks.Forcing\n"
    source = replace_once(source, "import Mathlib.Data.Set.Finite.Lemmas\n",
                          "import Mathlib.Data.Set.Finite.Lemmas\nimport Mathlib.Data.Set.Countable\n")
    heading = "Solution 16.106 · ★★★★ · Naming the elements can miss a subset"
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
    expected = {1: 176, 3: 178, 4: 179}[len(blocks)]
    return rebalance_solution_index(source, expected), ledger


def main():
    dirty = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True
    )
    if dirty:
        raise SystemExit("Render the preview in a clean, disposable checkout.")
    manuscript = ROOT / "MathBooks" / "Forcing.lean"
    ledger = DRAFT / "obligations.tsv"
    source = manuscript.read_text(encoding="utf-8")
    current = ledger.read_text(encoding="utf-8")
    full_listings = ("16.116", "16.121", "16.123", "16.127", "16.130", "16.132", "16.134")
    plans = (
        (BLOCKS, full_listings, False),
        (BLOCKS, full_listings, True),
        (BLOCKS[:3], ("16.116", "16.121", "16.123", "16.127", "16.130"), True),
        (BLOCKS[:1], ("16.116",), True),
    )
    for blocks, listings, legal_paper in plans:
        final_section = f"16.{blocks[-1][-1]}"
        proposed, proposed_ledger = assemble(source, current, blocks)
        try:
            fit_print_budget(proposed, listings, legal_paper)
        except PageBudgetError as issue:
            print(f"Continuation through {final_section} did not fit the measured print budget: {issue}", flush=True)
            if len(blocks) == 1:
                raise
        else:
            break
    manuscript.write_text(proposed, encoding="utf-8")
    ledger.write_text(proposed_ledger, encoding="utf-8")
    paper = "US Legal" if legal_paper else "A4"
    print(f"Prepared the power continuation through Section {final_section} on {paper}.", flush=True)


if __name__ == "__main__":
    main()
