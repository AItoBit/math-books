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
    print("Prepared the eight new sections for print review.", flush=True)


if __name__ == "__main__":
    main()
