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


def fit_print_budget():
    """Choose additional spreads from measured whitespace in the current PDF."""
    from collections import Counter
    import json
    import pymupdf

    edition = ROOT / "curriculum" / "05-graduate" / "F9-forcing"
    audit = json.loads((edition / "audit.json").read_text(encoding="utf-8"))
    rows = audit["sections"]
    dedicated_listings = ()
    expected = preview_section_count() - len(rows) + len(dedicated_listings)
    if expected != 10 or audit["pages"] != audit["target"]:
        raise ValueError("This review needs the 573-section baseline and 10 recovered pages.")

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
        text_height = pdf[0].rect.height - 65 - 54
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
        raise ValueError(f"No layout for {expected} recovered pages: {score}pt")
    pairs, spreads = [], []
    for i, width in picks:
        group = tuple(row["number"] for row in rows[i:i+width])
        (pairs if width == 2 else spreads).append(group)
    insert = "".join(f"    {spread!r},\n" for spread in spreads)
    source = replace_once(source, "\n]\nextra = set(", "\n" + insert + "]\nextra = set(")
    extra = source.split("extra = set(", 1)[1].split(")\n", 1)[0]
    additions = ast.literal_eval(extra) + list(dedicated_listings)
    source = replace_once(source, "extra = set(" + extra + ")", "extra = set(" + repr(additions) + ")")
    old_wrap = '", "16.92", "16.93"}:'
    new_wrap = old_wrap[:-2] + ", " + ", ".join(f'"16.{i}"' for i in range(94, 104)) + "}:"
    source = replace_once(source, old_wrap, new_wrap)

    for label, fresh in (("PACKED_START", [g[0] for g in pairs + spreads]),
                         ("PACKED_END", [g[-1] for g in pairs + spreads]),
                         ("PAIRS", pairs)):
        old = next(line for line in source.splitlines() if line.startswith(label + " = "))
        previous = ast.literal_eval(old.split(" = ", 1)[1])
        source = replace_once(source, old, label + " = " + repr(previous + fresh))
    manuscript = ROOT / "MathBooks" / "Forcing.lean"
    ordered = re.findall(r"^### (\d+\.\d+[a-z]?)  ",
                         manuscript.read_text(encoding="utf-8"), re.M)
    old_breaks = next(line for line in source.splitlines() if line.startswith("    breaks = {"))
    sizes = [49] * 7 + [50] * 4
    breaks = [ordered[sum(sizes[:i])] for i in range(1, len(sizes) + 1)]
    source = replace_once(source, old_breaks, "    breaks = {" + ", ".join(repr(x) for x in breaks) + "}")
    generator.write_text(source, encoding="utf-8")
    print(f"Recovered {len(picks)} pages at a measured peak of {score}pt; "
          f"pairs={pairs}; facing spreads={spreads}", flush=True)


def preview_section_count():
    manuscript = ROOT / "MathBooks" / "Forcing.lean"
    source = manuscript.read_text(encoding="utf-8")
    return len(re.findall(r"^### \d+\.\d+[a-z]?  ", source, re.M))


def rebalance_solution_index(source):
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
    if len(entries) != 173:
        raise ValueError(f"Expected 173 solution entries, got {len(entries)}")
    pages = []
    for i, label in enumerate(("G", "H", "I")):
        batch = entries[i * 58:] if i == 2 else entries[i * 58:(i + 1) * 58]
        first, last = batch[0].split()[1], batch[-1].split()[1]
        heading = f"### {label}. Worked solutions, {first} to {last}"
        pages.append("\n\n".join([heading, *batch]))
    return source[:start] + "\n\n".join(pages) + "\n-/\n"


def main():
    dirty = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True
    )
    if dirty:
        raise SystemExit("Render the preview in a clean, disposable checkout.")
    manuscript = ROOT / "MathBooks" / "Forcing.lean"
    ledger = DRAFT / "obligations.tsv"
    source = manuscript.read_text(encoding="utf-8")
    end = "end MathBooks.Forcing\n"
    current_ledger = ledger.read_text(encoding="utf-8")
    fragment = (DRAFT / "chapters" / "EarlierSearch.lean").read_text(encoding="utf-8")
    marker = "/-!\n### 16.94  "
    if fragment.count(marker) != 1 or not fragment.endswith(end):
        raise SystemExit("Check section boundaries in EarlierSearch.lean.")
    source = replace_once(source, end, fragment[fragment.index(marker):-len(end)] + end)
    header, *rows = (DRAFT / "chapters" / "earlier-search.tsv").read_text(encoding="utf-8").splitlines()
    if header != current_ledger.splitlines()[0] or len(rows) != 28:
        raise SystemExit("Check the earlier-search obligation ledger.")
    if any(line.startswith("16.94\t") for line in current_ledger.splitlines()):
        raise SystemExit("The Choice sections already appear in the ledger.")
    heading = "Solution 16.90 · ★★★★★ · Take the exact output from the common round"
    source = replace_once(source, heading, heading
        + "\n\nSolution 16.96 · ★★★★★ · Read the search over an earlier list"
        + "\n\nSolution 16.103 · ★★★★ · Read the fragment in one domain")
    manuscript.write_text(rebalance_solution_index(source), encoding="utf-8")
    ledger.write_text(current_ledger.rstrip("\n") + "\n" + "\n".join(rows) + "\n",
                      encoding="utf-8")
    fit_print_budget()
    print("Prepared the choice and transitive reading sections for print review.", flush=True)


if __name__ == "__main__":
    main()
