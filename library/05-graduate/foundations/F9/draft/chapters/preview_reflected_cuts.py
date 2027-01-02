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
    dedicated_listings = ('16.73', '16.75', '16.76')
    expected = preview_section_count() - len(rows) + len(dedicated_listings)
    if expected <= 0 or audit["pages"] != audit["target"]:
        raise ValueError("The additional spreads require an on-target baseline edition.")

    import ast

    generator = DRAFT / "print" / "build.py"
    source = generator.read_text(encoding="utf-8")
    existing = ast.literal_eval(source.split("SPREADS = ", 1)[1].split("\nextra = ", 1)[0].strip())
    occupied = {label for spread in existing for label in spread}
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
    for i, (a, b, c) in enumerate(zip(rows, rows[1:], rows[2:])):
        if not all(j in geometry for j in (i,i+1,i+2)):
            continue
        if b["page"] != a["page"]+1 or c["page"] != b["page"]+1:
            continue
        if a["number"].split(".")[0] != c["number"].split(".")[0]:
            continue
        peak = max(geometry[i][0]+geometry[i+1][1], geometry[i+1][2]+geometry[i+2][0])
        groups[i] = round(peak)

    remaining_fixed = {i for i, row in enumerate(rows) if row["number"] in fixed_leads}
    last_fixed = max(remaining_fixed, default=-1)
    best = {}
    unreachable = float("inf"), ()
    for i in range(len(rows), -1, -1):
        for count in range(expected, -1, -1):
            if count == expected:
                best[i, count] = unreachable if count % 2 and i <= last_fixed else (0, ())
                continue
            if i == len(rows) or (rows[i]["number"] in fixed_leads and count % 2):
                best[i, count] = unreachable
                continue
            score, picked = best[i+1, count]
            if i in groups and (rows[i]["page"]-count) % 2 == 0:
                later, chosen = best[i+3, count+1]
                cost = max(groups[i], later)
                if cost < score:
                    score, picked = cost, (i, *chosen)
            best[i, count] = score, picked
    score, picks = best[0, 0]
    # Reserve space for the separation between consecutive sections.
    if len(picks) != expected or score > text_height - 18:
        raise ValueError(f"No layout with the required spread parity: {expected} spreads, {score}pt")
    # Keep the text size and margins. Tighten the baseline and inter-paragraph
    # spacing only on these additional two-page spreads. The full PDF build
    # and page inspection verify the resulting placement at the final size.
    spreads = [tuple(row["number"] for row in rows[i:i+3]) for i in picks]
    insert = "".join(f"    {spread!r},\n" for spread in spreads)
    source = replace_once(source, "\n]\nextra = set(", "\n" + insert + "]\nextra = set(")
    extra = source.split("extra = set(", 1)[1].split(")\n", 1)[0]
    existing_extra = ast.literal_eval(extra)
    added_extra = ", ".join(repr(x) for x in existing_extra + list(dedicated_listings))
    source = replace_once(source, "extra = set(" + extra + ")", "extra = set([" + added_extra + "])")
    old_wrap = '", "16.70", "16.71"}:'
    new_wrap = old_wrap[:-2] + ", " + ", ".join(
        f'"16.{i}"' for i in range(72, 81)
    ) + "}:"
    source = replace_once(source, old_wrap, new_wrap)
    manuscript = ROOT / "MathBooks" / "Forcing.lean"
    ordered = re.findall(r"^### (\d+\.\d+[a-z]?)  ",
                         manuscript.read_text(encoding="utf-8"), re.M)
    columns = [47] * 6 + [48] * 5
    contents_breaks = [ordered[sum(columns[:i])] for i in range(1, len(columns) + 1)]
    old_breaks = next(line for line in source.splitlines() if line.startswith("    breaks = {"))
    new_breaks = "    breaks = {" + ", ".join(repr(x) for x in contents_breaks) + "}"
    source = replace_once(source, old_breaks, new_breaks)
    source = source.replace(r"\fontsize{9.5pt}{11.6pt}", r"\fontsize{9.0pt}{10.0pt}")
    failure = '            raise ValueError(f"Unexpected print pagination: {len(reader.pages)}")'
    trace = (
        '            for i, leaf in enumerate(reader.pages[:15], 1):\n'
        '                words = leaf.extract_text().splitlines()\n'
        '                print(f"Print page {i}: {len(words)} lines, {words[:4]}")\n'
    )
    source = replace_once(source, failure, trace + failure)
    layout_line = "lead, middle, last = map(set, zip(*SPREADS))"
    source = replace_once(
        source, layout_line, layout_line
        + "\nTIGHT_START = " + "{" + ", ".join(repr(p) for p in sorted({a for a, _, _ in spreads})) + "}"
        + "\nTIGHT_END = " + "{" + ", ".join(repr(p) for p in sorted({c for _, _, c in spreads})) + "}",
    )
    list_start = '        if num not in middle and num not in last:'
    start_spacing = (
        '        if num in TIGHT_START:\n'
        r'            pages.append(r"\begingroup\linespread{0.96}\selectfont\setlength\parskip{4pt}")'
        + "\n" + list_start
    )
    source = replace_once(source, list_start, start_spacing)
    list_end = '        if num not in lead and num not in middle:\n' + r'            pages.append(r"\bottomline")'
    end_spacing = list_end + '\n        if num in TIGHT_END:\n' + r'            pages.append(r"\endgroup")'
    source = replace_once(source, list_end, end_spacing)
    generator.write_text(source, encoding="utf-8")
    print(f"Selected {len(spreads)} facing spreads for the added sections: {spreads}",
          flush=True)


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
    if len(entries) != 169:
        raise ValueError(f"Expected 169 solution entries, got {len(entries)}")
    pages = []
    for i, label in enumerate(("G", "H", "I")):
        batch = entries[i * 56:] if i == 2 else entries[i * 56:(i + 1) * 56]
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
    checkpoint = DRAFT / "chapters" / "ReflectedCuts.lean"
    extra_ledger = DRAFT / "chapters" / "reflected-cuts.tsv"
    source = manuscript.read_text(encoding="utf-8")
    text = checkpoint.read_text(encoding="utf-8")
    marker = "/-!\n### 16.72  "
    end = "end MathBooks.Forcing\n"
    if text.count(marker) != 1 or not text.endswith(end):
        raise SystemExit("Check the boundary of the candidate sections.")
    body = text[text.index(marker):-len(end)]
    source = replace_once(source, end, body + end)
    heading = "Solution 16.71 · ★★★★ · Local closure at the same limit"
    source = replace_once(
        source, heading,
        heading + "\n\nSolution 16.79 · ★★★★ · Local closure of the reflected roster",
    )
    header, *rows = extra_ledger.read_text(encoding="utf-8").splitlines()
    current_ledger = ledger.read_text(encoding="utf-8")
    if header != current_ledger.splitlines()[0] or any(line.startswith("16.72\t") for line in current_ledger.splitlines()):
        raise SystemExit("Check the candidate obligation ledger.")
    manuscript.write_text(rebalance_solution_index(source), encoding="utf-8")
    ledger.write_text(current_ledger.rstrip("\n") + "\n" + "\n".join(rows) + "\n",
                      encoding="utf-8")
    fit_print_budget()
    print("Prepared the reflected-cut sections for print review.", flush=True)


if __name__ == "__main__":
    main()
