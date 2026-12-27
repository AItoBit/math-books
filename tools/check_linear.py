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
    """Read the rendered pages independently of the typesetter's page map."""
    import pymupdf

    text, destinations = {}, {}
    with pymupdf.open(PDF) as book:
        if len(book) != EDITION["pages"]:
            raise ValueError("Check PDF page count")
        for number, page in enumerate(book, 1):
            text[number] = page.get_text()
            destinations[number] = [link["page"] + 1 for link in page.get_links()
                                    if link["kind"] == pymupdf.LINK_GOTO]
            if any(not 1 <= target <= len(book) for target in destinations[number]):
                raise ValueError(f"Bad PDF destination on page {number}")
            if number > 1 and not {2, EDITION["verification"]}.issubset(destinations[number]):
                raise ValueError(f"Missing footer links on page {number}")
    for label, page in EDITION["statements"].items():
        if label.upper() + "\n" not in text[page]:
            raise ValueError(f"Missing printed statement for {label}")
    for item, answer in EDITION["answers"].items():
        prompt = EDITION["statements"][f"Exercise {item}"]
        if (f"SOLUTION   {item}\n" not in text[answer] or answer not in destinations[prompt]
                or prompt not in destinations[answer]):
            raise ValueError(f"Check exercise and answer links for {item}")
    for n, (first, scope) in enumerate(zip(EDITION["chapters"], EDITION["scopes"], strict=True), 1):
        if "SCOPE\n" not in text[scope] or any(scope not in destinations[p] for p in range(first, scope + 1)):
            raise ValueError(f"Check scope links in chapter {n}")
    for name, page in EDITION["declarations"].items():
        if not re.search(rf"\btheorem {re.escape(name)}\b", text[page]):
            raise ValueError(f"Check printed declaration for {name}")
    print(f"Checked {len(text)} pages and {sum(map(len, destinations.values()))} internal PDF links.")


def check(update=False):
    src = SOURCE.read_text(encoding="utf-8")
    page_refs = list(map(int, re.findall(r"\(books/LinearAlgebra\.pdf#page=(\d+)\)", src)))
    if page_refs != [1, *EDITION["chapters"], EDITION["verification"]]:
        raise ValueError("Check print links against the edition map")
    if any(len(EDITION[key]) != COUNT for key in ("chapters", "solutions", "scopes")):
        raise ValueError("Missing chapters, solutions or scope notes")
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
    item = re.compile(r"^(Theorem|Lemma|Example|Exercise) (\d+)\.(\d+)\. ", re.M)
    for n, title, section in chapters(MODULE, COUNT):
        if not all(label in section for label in ["Prerequisites.", f"Example {n}.", f"Theorem {n}."]) or section.count("Scope. ") != 1:
            raise ValueError(f"Incomplete chapter {n}")
        if n > 40 and f"### Practice lab {n-40} · " not in section:
            raise ValueError(f"Missing practice lab for chapter {n}")
        numbers = dict.fromkeys(counts, 0)
        first = EDITION["chapters"][n - 1]
        scope = EDITION["scopes"][n - 1]
        stop_chapter = EDITION["chapters"][n] if n < COUNT else EDITION["solutions"][0]
        if not first <= scope < stop_chapter:
            raise ValueError(f"Scope appears outside chapter {n}")
        if EDITION["answers"][f"{n}.1"] != EDITION["solutions"][n - 1]:
            raise ValueError(f"Misplaced solution heading in chapter {n}")
        starts = list(item.finditer(section))
        if sum(m[1] == "Exercise" for m in starts) < 4:
            raise ValueError(f"Too few problems in {title}")
        for i, match in enumerate(starts):
            role = match[1]
            counts[role] += 1
            numbers[role] += 1
            if (int(match[2]), int(match[3])) != (n, numbers[role]):
                raise ValueError(f"Check {role} numbering in chapter {n}")
            number = f"{n}.{match[3]}"
            page = EDITION["statements"][f"{role} {number}"]
            if not first <= page <= scope:
                raise ValueError(f"Statement outside chapter for {role} {number}")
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
                if role == "Exercise" and not position:
                    answer = EDITION["answers"][number]
                    if not page < answer <= EDITION["declarations"][name]:
                        raise ValueError(f"Check solution and proof order for {number}")
                by_name[name] = dict(chapter=n, role=role, item=number,
                                     group=headings[-1] if headings else "Core",
                                     auxiliary=bool(position), line=lines[name],
                                     page=EDITION["declarations"][name])
    if counts["Exercise"] != EDITION["exercises"] or by_name.keys() != lines.keys():
        raise ValueError("Check exercises and proof locations")
    if sum(counts.values()) != len(EDITION["statements"]) or counts["Exercise"] != len(EDITION["answers"]):
        raise ValueError("Unexpected entries in the statement or solution map")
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
    subprocess.run(["lake", "env", "lean", str(target)], cwd=ROOT, check=True)
    print(f"Checked {COUNT} downloadable Linear Algebra chapters.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="Replace the tracked verification report")
    parser.add_argument("--pdf", action="store_true", help="Also inspect rendered pages using PyMuPDF")
    args = parser.parse_args()
    if args.pdf:
        check_pdf()
    check(args.update)
