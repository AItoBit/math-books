"""Audit the compiled first-semester book and check its print and reader maps."""
import argparse
import json
import re
import subprocess

from year4 import ROOT, check as check_declarations, chapters, DECL, digest, source

MODULE = "LinearAlgebra"
SOURCE = source(MODULE)
DIR = ROOT / "Year 1/Semester 1/linear-algebra"
PDF = DIR.parent / "Linear_Algebra.pdf"
AUDIT = DIR / "verification.json"
EDITION = json.loads((DIR / "edition.json").read_text(encoding="utf-8"))
COUNT = 120


def dependencies():
    return re.findall(r"^public import (Mathlib[\w.]*)", SOURCE.read_text(encoding="utf-8"), re.M)


def check_pdf():
    """Verify every printed item and both directions of each exercise link."""
    import pymupdf
    with pymupdf.open(PDF) as book:
        if len(book) != EDITION["pages"]:
            raise ValueError("Unexpected page count in Linear Algebra")
        text = {}
        links = {}
        for page in book:
            n = page.number + 1
            text[n] = page.get_text()
            links[n] = [ref["page"] + 1 for ref in page.get_links() if ref["kind"] == pymupdf.LINK_GOTO]
            if any(not 1 <= dest <= len(book) for dest in links[n]):
                raise ValueError(f"Invalid PDF link on page {n}")
    for label, page in EDITION["statements"].items():
        if label.upper() + "\n" not in text[page]:
            raise ValueError(f"Missing printed {label} on page {page}")
    for item, pair in EDITION["problems"].items():
        q, a = pair["question"], pair["solution"]
        if (q != EDITION["statements"][f"Exercise {item}"] or a not in links[q] or q not in links[a]
                or f"SOLUTION   {item}\n" not in text[a]):
            raise ValueError(f"Exercise {item} needs matching links between pages {q} and {a}")
    for name, page in EDITION["declarations"].items():
        if not re.search(rf"\btheorem {re.escape(name)}\b", text[page]):
            raise ValueError(f"Missing proof of {name} on page {page}")
    print(f"Checked {len(text)} pages and {sum(map(len, links.values()))} internal PDF links.")


def check(update=False):
    src = SOURCE.read_text(encoding="utf-8")
    page_refs = list(map(int, re.findall(r"\(books/LinearAlgebra\.pdf#page=(\d+)\)", src)))
    if page_refs != [1, *EDITION["chapters"], EDITION["verification"]]:
        raise ValueError("Check print links against the edition map")
    if len(EDITION["chapters"]) != COUNT or len(EDITION["solutions"]) != COUNT:
        raise ValueError("Missing chapters or solutions")
    for label, expected in (("Workshop", 72), ("Practice lab", 80)):
        numbers = re.findall(rf"^### {label} (\d+) · ", src, re.M)
        if list(map(int, numbers)) != list(range(1, expected + 1)):
            raise ValueError(f"Check sequence of {label} headings")
    if re.search(r"^Workshop\. |physical range|\bLesson \d+|^Exercise\. |^Theorem\. ", src, re.M):
        raise ValueError("Check old lab prose, references and statement numbers")
    for prefix in (r"Exercise \d+\.\d+", "Hint"):
        paragraphs = re.findall(rf"^{prefix}\. (.*?)(?=\n\n)", src, re.M | re.S)
        unique = {" ".join(text.split()) for text in paragraphs}
        if len(unique) != EDITION["exercises"] or len(paragraphs) != len(unique):
            raise ValueError(f"Check missing or repeated prompts in {prefix}")
    if EDITION["labs"] != 80 or EDITION["workshops"] != 72:
        raise ValueError("Check workshop count")
    code = re.sub(r"/-.*?-/|--[^\n]*", lambda m: "\n" * m[0].count("\n"), src, flags=re.S)
    lines = {m[2]: code.count("\n", 0, m.start()) + 1 for m in DECL.finditer(code)}
    if lines.keys() != EDITION["declarations"].keys():
        raise ValueError("The PDF proof index and Lean source disagree")
    by_name = {}
    counts = dict.fromkeys(["Theorem", "Lemma", "Example", "Exercise"], 0)
    # A line break can put an ordinary cross-reference at column zero.
    # Only the start of a documentation paragraph introduces a new item.
    item = re.compile(r"(?:(?<=/-!\n)|(?<=\n\n))(Theorem|Lemma|Example|Exercise) (\d+)\.(\d+)\. ")
    for n, title, section in chapters(MODULE, COUNT):
        if not all(label in section for label in ["Prerequisites.", f"Example {n}.", f"Theorem {n}."]) or section.count("Scope. ") != 1:
            raise ValueError(f"Incomplete chapter {n}")
        if n > 40 and f"### Practice lab {n-40} · " not in section:
            raise ValueError(f"Missing practice lab for chapter {n}")
        numbers = dict.fromkeys(counts, 0)
        starts = list(item.finditer(section))
        if sum(m[1] == "Exercise" for m in starts) < 4:
            raise ValueError(f"Too few problems in {title}")
        for i, match in enumerate(starts):
            role = match[1]
            counts[role] += 1
            numbers[role] += 1
            if (int(match[2]), int(match[3])) != (n, numbers[role]):
                raise ValueError(f"Check {role} numbering in chapter {n}")
            stop = starts[i + 1].start() if i + 1 < len(starts) else len(section)
            fragment = section[match.end():stop]
            if role in {"Lemma", "Theorem"} and not re.search(r"^Proof\. ", fragment, re.M):
                raise ValueError(f"Missing English proof in {title}")
            if role == "Exercise" and not re.search(r"^Hint\. .*?^Solution\. ", fragment, re.M | re.S):
                raise ValueError(f"Missing hint or solution in {title}")
            proofs = DECL.findall(re.sub(r"/-.*?-/|--[^\n]*", "", "/-!"+fragment, flags=re.S))
            if not proofs:
                raise ValueError(f"Missing Lean proof for {role} in {title}")
            headings = re.findall(r"^### ((?:Workshop|Practice lab) \d+) ·", section[:match.start()], re.M)
            for position, (_, name) in enumerate(proofs):
                by_name[name] = dict(chapter=n, role=role, item=f"{n}.{match[3]}",
                                     group=headings[-1] if headings else "Core",
                                     auxiliary=bool(position), line=lines[name],
                                     page=EDITION["declarations"][name])
    if counts["Exercise"] != EDITION["exercises"] or by_name.keys() != lines.keys():
        raise ValueError("Check exercises and proof locations")
    # The PDF has a separate destination for every question and every answer.
    labels = {row["role"]+" "+row["item"] for row in by_name.values()}
    prompts = {row["item"] for row in by_name.values() if row["role"] == "Exercise"}
    if labels != EDITION["statements"].keys() or prompts != EDITION["problems"].keys():
        raise ValueError("Check the two-way exercise links and statement destinations")
    for item, pages in EDITION["problems"].items():
        if not (EDITION["statements"]["Exercise "+item] == pages["question"]
                < pages["solution"] < EDITION["verification"]):
            raise ValueError(f"Invalid problem or solution destination for {item}")
    results = check_declarations(MODULE, COUNT)
    for name, axioms in results.items():
        by_name[name]["axioms"] = axioms
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    report = dict(toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                  revisions={p["name"]: p["rev"] for p in manifest["packages"]
                             if p["name"] in ("mathlib", "verso")},
                  sha256={path.name: digest(path) for path in (SOURCE, PDF, DIR / "edition.json")},
                  items=counts, declarations=by_name)
    if update:
        AUDIT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    elif report != json.loads(AUDIT.read_text(encoding="utf-8")):
        previous = json.loads(AUDIT.read_text(encoding="utf-8"))["declarations"]
        for name, row in by_name.items():
            if row["axioms"] != previous.get(name, {}).get("axioms"):
                print(f"{name} now depends on {row['axioms']}")
        raise ValueError("Run python tools/check_linear.py --update after rebuilding the edition")
    return report


def check_downloads(out):
    """Check all chapter files under distinct namespaces in one Lean process."""
    folder = out / "read/linear-algebra"
    files = [(folder / str(n) / "Chapter.lean").read_text(encoding="utf-8")
             for n in range(1, COUNT + 1)]
    header = SOURCE.read_text(encoding="utf-8").split("noncomputable section", 1)[0]
    if not all(file.startswith(header) for file in files):
        raise ValueError("Check chapter imports")
    # Keep the shared import header once. Each chapter opens and closes its
    # own namespace and sections, without importing MathBooks.LinearAlgebra.
    target = ROOT / ".lake/build/LinearAlgebraChapters.lean"
    target.write_text(header + "\n".join(f[len(header):] for f in files), encoding="utf-8")
    for n, file in enumerate(files, 1):
        if not file[len(header):].split("/-!", 1)[-1].startswith(f"\n# Linear Algebra · Chapter {n}\n"):
            raise ValueError(f"Missing root heading in Linear Algebra chapter {n}")
    subprocess.run(["lake", "env", "lean", "-Ddoc.verso=true", str(target)], cwd=ROOT, check=True)
    print(f"Checked {COUNT} downloadable Linear Algebra chapters.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="Replace the tracked verification report")
    parser.add_argument("--pdf", action="store_true", help="Inspect printed statements, proofs and links with PyMuPDF")
    args = parser.parse_args()
    if args.pdf:
        check_pdf()
    check(args.update)
