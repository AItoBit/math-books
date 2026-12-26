"""Create the repository-wide chapter index from the Verso sources."""

from pathlib import Path
import re
import archives

ROOT = Path(__file__).resolve().parents[1]
PAGES = "https://aitobit.github.io/math-books/MathBooks/"


def catalog():
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    rows = ["# Chapter index", "",
            "Select a chapter to open it in Verso, or jump to its first line in Lean. "
            "Use the PDF link for a printable copy.", ""]
    covered = []
    for title, module, pdf in re.findall(
            r"- \*\*(.+?)\*\* \(\[Verso page\]\(" + re.escape(PAGES) +
            r"(\w+)/\)\) \(\[PDF\]\(([^)]+)\)", readme):
        path = ROOT / "MathBooks" / f"{module}.lean"
        if not path.is_file():
            raise ValueError(f"Unknown course {module}")
        covered.append(module)
        rows.extend([f"## {title}", "",
                     f"[Verso book]({PAGES}{module}/) · [PDF]({pdf}) · [Lean source](MathBooks/{module}.lean)",
                     "", "| Chapter | Read | Proofs |", "| --- | --- | --- |"])
        count = 0
        for line_num, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            m = re.match(r"## (\d+)\. (.*)", line)
            if not m:
                continue
            count += 1
            if int(m[1]) != count:
                raise ValueError(f"Unexpected chapter number in {module}: {line}")
            name = m[2].replace("|", r"\|")
            rows.append(f"| {count}. {name} | [Verso page]({PAGES}{module}/?chapter={count}) "
                        f"| [Lean source](MathBooks/{module}.lean#L{line_num}) |")
        if not count:
            raise ValueError(f"No chapters found in {module}")
        rows.append("")
    if sorted(covered) != sorted(f.stem for f in (ROOT / "MathBooks").glob("*.lean")):
        raise ValueError("Check that every Verso book has one row in the main README")
    for module, (title, _, _) in archives.ARCHIVES.items():
        base = f"https://aitobit.github.io/math-books/Study/{module}/"
        _, _, headings = archives.read(module)
        rows.extend([f"## {title}", "",
                     f"[Study edition]({base}) · [PDF](Year%204/Semester%202/{module}_Lean4.pdf) · "
                     f"[Lean source]({base}source.html)", "",
                     "| Chapter | Read | Proofs |", "| --- | --- | --- |"])
        for n, (line, heading) in enumerate(headings, 1):
            name = heading[3:].replace("|", r"\|")
            rows.append(f"| {name} | [Study page]({base}?chapter={n}) "
                        f"| [Lean source]({base}source.html#L{line}) |")
        rows.append("")
    return "\n".join(rows)


if __name__ == "__main__":
    (ROOT / "CHAPTERS.md").write_text(catalog(), encoding="utf-8")
