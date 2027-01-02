"""Assemble the F9 closure and collapse proofing copy in a clean checkout."""

from pathlib import Path
import re
import subprocess


DRAFT = Path(__file__).resolve().parents[1]
ROOT = DRAFT.parents[4]


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return text.replace(old, new)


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
    """Assemble a proofing copy without repacking the existing book."""
    import ast

    dirty = subprocess.check_output(
        ["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT, text=True
    )
    if dirty:
        raise SystemExit("Assemble the proofing copy in a clean checkout.")
    manuscript = ROOT / "MathBooks" / "Forcing.lean"
    ledger = DRAFT / "obligations.tsv"
    generator = DRAFT / "print" / "build.py"
    proposed, proposed_ledger = assemble(manuscript.read_text(encoding="utf-8"),
                                         ledger.read_text(encoding="utf-8"), BLOCKS)
    manuscript.write_text(proposed, encoding="utf-8")
    ledger.write_text(proposed_ledger, encoding="utf-8")
    source = generator.read_text(encoding="utf-8")
    extra = source.split("extra = set(", 1)[1].split(")\n", 1)[0]
    dedicated = ["16.164", "16.165"]
    source = replace_once(source, "extra = set(" + extra + ")",
                          "extra = set(" + repr(ast.literal_eval(extra) + dedicated) + ")")
    old_wrap = '", "16.158", "16.159"}:'
    new_wrap = old_wrap[:-2] + ", " + ", ".join(f'"16.{n}"' for n in range(160, 167)) + "}:"
    source = replace_once(source, old_wrap, new_wrap)
    generator.write_text(source, encoding="utf-8")
    print("Assembled Sections 16.160–16.166 for proofing. The 510-page release edition is unchanged.")


if __name__ == "__main__":
    main()
