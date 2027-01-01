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
    expected = preview_section_count() - len(rows) + 1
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

    best = {}
    unreachable = float("inf"), ()
    for i in range(len(rows), -1, -1):
        for count in range(expected, -1, -1):
            if count == expected:
                best[i, count] = 0, ()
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
    if len(picks) != expected or score > 680:
        raise ValueError(f"No safe layout estimate for {expected} additional spreads: {score}")
    spreads = [tuple(row["number"] for row in rows[i:i+3]) for i in picks]
    insert = "".join(f"    {spread!r},\n" for spread in spreads)
    source = replace_once(source, "\n]\nextra = set(", "\n" + insert + "]\nextra = set(")
    source = replace_once(source, "'16.26v'])", "'16.26v', '16.44'])")
    source = replace_once(source, '"15.23", "16.20"}', '"15.23", "16.26"}')
    source = replace_once(
        source,
        '            raise ValueError(f"Unexpected print pagination: {len(reader.pages)}")',
        """            dest = reader.named_destinations
            for number, expected in [*starts.items(),
                                     *((f"guide{i}", guide_start+i-1)
                                       for i, _ in enumerate(study_guide(), 1))]:
                key = number if number.startswith("guide") else "sec" + number
                if key in dest:
                    seen = reader.get_destination_page_number(dest[key]) + 1
                    if seen != expected:
                        print(f"First shifted print anchor: {key}, expected {expected}, got {seen}")
                        break
            raise ValueError(f"Unexpected print pagination: {len(reader.pages)}")""",
    )
    source = replace_once(
        source,
        '        size = r"\\footnotesize" if len(d["code"].splitlines()) > 21 else r"\\small"',
        '''        code = d["code"]
        if num == "16.44":
            code = code.replace(
                "      (search_omit_iff truth closed ht (search_member_is_listed truth closed ht hJ yes)).mpr",
                "      (search_omit_iff truth closed ht\\n"
                "        (search_member_is_listed truth closed ht hJ yes)).mpr",
            ).replace(
                "      apply (search_unavoidable_iff truth closed ht (search_member_is_listed truth closed ht eq hz)).mpr",
                "      apply (search_unavoidable_iff truth closed ht\\n"
                "        (search_member_is_listed truth closed ht eq hz)).mpr",
            )
            if len(code.splitlines()) != len(d["code"].splitlines()) + 2:
                raise ValueError("Check both print line breaks in Section 16.44")
        size = r"\\footnotesize" if len(d["code"].splitlines()) > 21 else r"\\small"''',
    )
    source = replace_once(source, '                  d["code"], r"\\end{Verbatim}"]',
                          '                  code, r"\\end{Verbatim}"]')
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
    if len(entries) != 162:
        raise ValueError(f"Expected 162 solution entries, got {len(entries)}")
    pages = []
    for i, label in enumerate(("G", "H", "I")):
        batch = entries[i*54:(i+1)*54]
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
    checkpoint = DRAFT / "chapters" / "FirstHitStability.lean"
    extra_ledger = DRAFT / "chapters" / "first-hit-stability.tsv"
    source = manuscript.read_text(encoding="utf-8")
    text = checkpoint.read_text(encoding="utf-8")
    marker = "/-!\n### 16.43  "
    end = "end MathBooks.Forcing\n"
    if text.count(marker) != 1 or not text.endswith(end):
        raise SystemExit("Check the boundary of the candidate sections.")
    body = text[text.index(marker):-len(end)]
    source = replace_once(source, end, body + end)
    source = replace_once(
        source,
        "entries required simultaneously. No individual pair\nforces the use of z.",
        "entries required simultaneously. At the empty prefix, a\nsingle pair can avoid selecting z if its companion occurs\non the list and differs from z. See Section 16.45.",
    )
    source = replace_once(source, "### I. Worked solutions, 12.7 to 16.42",
                          "### I. Worked solutions, 12.7 to 16.47")
    heading = "Solution 16.42 · ★★★★★ · Zero is selected without a singleton block"
    source = replace_once(
        source, heading,
        heading + "\n\nSolution 16.46 · ★★★★ · Changing the shared value with a finite family"
        + "\n\nSolution 16.47 · ★★★ · One missing companion",
    )
    heading = "**Avoidance certificates.** Section 16.37, Section 16.39, Section 16.42."
    source = replace_once(source, heading,
                          "**Avoidance certificates.** Section 16.37, Section 16.39, Section 16.45.")
    header, *rows = extra_ledger.read_text(encoding="utf-8").splitlines()
    current_ledger = ledger.read_text(encoding="utf-8")
    if header != current_ledger.splitlines()[0] or any(line.startswith("16.43\t") for line in current_ledger.splitlines()):
        raise SystemExit("Check the candidate obligation ledger.")
    manuscript.write_text(rebalance_solution_index(source), encoding="utf-8")
    ledger.write_text(current_ledger.rstrip("\n") + "\n" + "\n".join(rows) + "\n",
                      encoding="utf-8")
    fit_print_budget()
    print("Prepared the five new sections for print review.", flush=True)


if __name__ == "__main__":
    main()
