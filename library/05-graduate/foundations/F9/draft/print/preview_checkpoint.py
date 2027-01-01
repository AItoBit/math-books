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
    from functools import cache
    import json
    import pymupdf

    edition = ROOT / "curriculum" / "05-graduate" / "F9-forcing"
    audit = json.loads((edition / "audit.json").read_text(encoding="utf-8"))
    rows = audit["sections"]
    expected = preview_section_count() - len(rows)
    if expected <= 0 or audit["pages"] != audit["target"]:
        raise ValueError("The additional spreads require an on-target baseline edition.")

    uses = Counter(row["page"] for row in rows)
    geometry = {}
    with pymupdf.open(edition / "Forcing.pdf") as pdf:
        for i, row in enumerate(rows):
            page = row["page"]
            if int(row["number"].split(".")[0]) < 14:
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

    @cache
    def select(i, count):
        if count == expected:
            return 0, ()
        if i >= len(rows):
            return float("inf"), ()
        score, picked = select(i+1, count)
        if i in groups and (rows[i]["page"]-count) % 2 == 0:
            later, chosen = select(i+3, count+1)
            cost = max(groups[i], later)
            if cost < score:
                return cost, (i, *chosen)
        return score, picked

    score, picks = select(next(i for i,row in enumerate(rows)
                               if row["number"].startswith("14.")), 0)
    if len(picks) != expected or score > 680:
        raise ValueError(f"No safe layout estimate for {expected} additional spreads: {score}")
    spreads = [tuple(row["number"] for row in rows[i:i+3]) for i in picks]
    generator = DRAFT / "print" / "build.py"
    source = generator.read_text(encoding="utf-8")
    insert = "".join(f"    {spread!r},\n" for spread in spreads)
    source = replace_once(source, "\n]\nextra = set(", "\n" + insert + "]\nextra = set(")
    generator.write_text(source, encoding="utf-8")
    print(f"Selected {len(spreads)} facing spreads for the added sections: {spreads}",
          flush=True)


def preview_section_count():
    manuscript = ROOT / "MathBooks" / "Forcing.lean"
    source = manuscript.read_text(encoding="utf-8")
    return len(re.findall(r"^### \d+\.\d+[a-z]?  ", source, re.M))


def main():
    dirty = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True
    )
    if dirty:
        raise SystemExit("Render the preview in a clean, disposable checkout.")
    manuscript = ROOT / "MathBooks" / "Forcing.lean"
    ledger = DRAFT / "obligations.tsv"
    checkpoint = DRAFT / "chapters" / "FirstHitOmission.lean"
    extra_ledger = DRAFT / "chapters" / "first-hit-omission.tsv"
    source = manuscript.read_text(encoding="utf-8")
    text = checkpoint.read_text(encoding="utf-8")
    marker = "/-!\n### 16.35  "
    end = "end MathBooks.Forcing\n"
    if text.count(marker) != 1 or not text.endswith(end):
        raise SystemExit("Check the boundary of the candidate sections.")
    body = text[text.index(marker):-len(end)]
    # The canonical manuscript already declares a variable named X.
    body = re.sub(r"\bX\b", "Probe", body)
    body = replace_once(
        body,
        "\n-/\n\ndef HitBefore",
        "\n-/\n\nuniverse uF9Probe\n\nvariable {Probe : Type uF9Probe}\n\ndef HitBefore",
    )
    source = replace_once(source, end, body + end)
    source = replace_once(source, "### I. Worked solutions, 12.7 to 16.34",
                          "### I. Worked solutions, 12.7 to 16.42")
    heading = "Solution 16.34 · ★★★★★ · Why all names cannot be listed"
    source = replace_once(
        source, heading,
        heading + "\n\nSolution 16.40 · ★★★★ · When every continuation includes a value"
        + "\n\nSolution 16.42 · ★★★★★ · Zero is selected without a singleton block",
    )
    heading = "**Diagonal obstruction.**"
    if source.count(heading) != 1:
        raise SystemExit("Check the subject index.")
    source = source.replace(
        heading,
        "**Avoidance certificates.** Section 16.37, Section 16.39, Section 16.42."
        + "\n\n" + heading,
    )
    header, *rows = extra_ledger.read_text(encoding="utf-8").splitlines()
    current_ledger = ledger.read_text(encoding="utf-8")
    if header != current_ledger.splitlines()[0] or any(line.startswith("16.35\t") for line in current_ledger.splitlines()):
        raise SystemExit("Check the candidate obligation ledger.")
    manuscript.write_text(source, encoding="utf-8")
    ledger.write_text(current_ledger.rstrip("\n") + "\n" + "\n".join(rows) + "\n",
                      encoding="utf-8")
    fit_print_budget()
    print("Prepared the eight new sections for print review.", flush=True)


if __name__ == "__main__":
    main()
