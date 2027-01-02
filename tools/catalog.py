"""Create the repository-wide chapter index from the Verso sources."""

from pathlib import Path
import re

from reader_catalog import COMPANION_MODULES, GRADUATE_MODULES, PREVIEW_MODULES, slug
from algebra_study import BOOKS as ALGEBRA_BOOKS

ROOT = Path(__file__).resolve().parents[1]
STUDY_MODULES = ["ElementaryNumberStudy","AlgebraicNumberStudy","AnalyticNumberStudy","EllipticCurvesStudy","LocalFieldsStudy","RationalApproximation","ArithmeticTranscendence","DiophantineMethods"]
SITE = "https://aitobit.github.io/math-books/"
PAGES = SITE + "MathBooks/"
READER = SITE + "read/"


def catalog():
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    rows = ["# Chapter index", "",
            f"[Browse the library]({READER}) · [All books in Verso]({SITE})", "",
            "Read a chapter online, open it in Verso or jump to its first line in Lean. "
            "Each book also has PDF and EPUB downloads. Discrete Mathematics, Linear Algebra and Physics include chapter downloads and a proof index. Abstract Algebra, Geometry, Statistics and Calculus II also link to complete proof indexes.", ""]
    covered = []
    for title, module, pdf, links in re.findall(
            r"- \*\*\[([^\]]+)\]\(" + re.escape(PAGES) +
            r"(\w+)/\)\*\* \(\[PDF\]\(([^)]+)\)(.*)", readme):
        path = ROOT / "MathBooks" / f"{module}.lean"
        if not path.is_file():
            raise ValueError(f"Unknown course {module}")
        reader = f"{READER}{slug(module)}/"
        epub = reader + module + ".epub"
        if f"[Read]({reader})" not in links or f"[EPUB]({epub})" not in links:
            raise ValueError(f"Check the README reader and EPUB links for {module}")
        covered.append(module)
        rows.extend([f"## {title}", "",
                     f"[Contents]({reader}) · [Verso book]({PAGES}{module}/) · "
                     f"[PDF]({pdf}) · [EPUB]({epub}) · [Lean source](MathBooks/{module}.lean)",
                     "", "| Chapter | Reader | Verso | Proofs |", "| --- | --- | --- | --- |"])
        count = 0
        for line_num, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            m = re.match(r"## (\d+)\. (.*)", line)
            if not m:
                continue
            count += 1
            if int(m[1]) != count:
                raise ValueError(f"Unexpected chapter number in {module}: {line}")
            name = m[2].replace("|", r"\|")
            rows.append(f"| {count}. {name} | [Read chapter]({reader}{count}/) "
                        f"| [Verso page]({PAGES}{module}/?chapter={count}) "
                        f"| [Lean source](MathBooks/{module}.lean#L{line_num}) |")
        if not count:
            raise ValueError(f"No chapters found in {module}")
        rows.append("")
    if sorted(covered) != sorted(f.stem for f in (ROOT / "MathBooks").glob("*.lean")
                                 if f.stem != "Verification" and f.stem not in GRADUATE_MODULES and f.stem not in PREVIEW_MODULES
                                 and f.stem not in STUDY_MODULES and f.stem not in {m for _, m, _ in ALGEBRA_BOOKS} and f.stem not in COMPANION_MODULES):
        raise ValueError("Check that every Verso book has one row in the main README")
    rows.extend(["", "## Number theory study drafts (2026)", "",
                 "Selected Lean results. The source volumes are not fully formalized.", ""])
    for module, title in zip(STUDY_MODULES, ["Elementary Number Theory","Algebraic Number Theory","Analytic Number Theory","Elliptic Curves","Local Fields","Rational Approximation","Arithmetic of Transcendence","Diophantine Methods"]):
        base = f"{READER}diophantine-2026/{module}"
        rows.extend([f"- **{title}** · [HTML]({base}.html) · [PDF]({base}.pdf) · "
                     f"[EPUB]({base}.epub) · [Verso]({PAGES}{module}/) · "
                     f"[Lean source](MathBooks/{module}.lean)"])
    rows.extend(["", "## Algebra study drafts (2026)", "",
                 "Selected Lean results. The source volumes are not fully formalized.", ""])
    for volume, module, title in ALGEBRA_BOOKS:
        base = f"{READER}algebra-2026/{volume}/"
        rows.append(f"- **{volume} · {title}** · [HTML]({base}) · [PDF]({base}{module}.pdf) · "
                    f"[EPUB]({base}{module}.epub) · [Verso]({PAGES}{module}/) · "
                    f"[Lean source](MathBooks/{module}.lean)")
    base = f"{READER}linear-systems/"
    rows.extend(["", "## Linear Systems in Lean", "",
                 "Selected results and worked exercises. Coverage is partial.", "",
                 f"[Contents]({base}#contents) · [Numbered index]({base}#index) · "
                 f"[Verso]({PAGES}LinearSystems/) · [PDF]({base}LinearSystems.pdf) · "
                 f"[EPUB]({base}LinearSystems.epub) · [Lean source](MathBooks/LinearSystems.lean)"])
    rows.append("")
    return "\n".join(rows)


if __name__ == "__main__":
    (ROOT / "CHAPTERS.md").write_text(catalog(), encoding="utf-8")

