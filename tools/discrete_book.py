"""Shared reading order for the Discrete Mathematics print, web and proof editions."""
import re
import json
from pathlib import Path
from hashlib import sha256

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "MathBooks/Discrete.lean"
DIR = ROOT / "Year 1/Semester 1/discrete"
PDF = DIR.parent / "Discrete_Mathematics_with_Lean_4.pdf"
MAP = DIR / "edition.json"
REPORT = ROOT / ".lake/build/discrete-verification.json"
TABLES = json.loads((DIR / "figures.json").read_text(encoding="utf-8"))
SITE = "https://aitobit.github.io/math-books/"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def figure_id(caption):
    """Tables and drawings have unique keys even when a lesson uses several."""
    match = re.match(r"Figure ([A-Z0-9]+(?:[.][0-9R]+)?[a-z]?)[.] ", caption)
    if not match:
        raise ValueError(caption)
    return match[1]


def stream():
    """Each record is (kind, body, chapter, lesson, qualified theorem name)."""
    text = SOURCE.read_text(encoding="utf-8")
    n, lesson, namespace = 0, "", ""
    for i, block in enumerate(re.split(r"/-!\n(.*?)\n-/", text, flags=re.S)):
        block = block.strip()
        if not block:
            continue
        if not i % 2:
            block = re.sub(r"^import Std\n?", "", block)
            for tag in re.findall(r"^namespace (\S+)", block, flags=re.M):
                namespace = tag
            block = re.sub(r"^(?:namespace|end) MathBooks\.Discrete\.\S+\s*$", "", block, flags=re.M).strip()
            if block:
                name = re.search(r"^theorem (\w+)", block, flags=re.M)
                yield "code", block, n, lesson, namespace+"."+name[1] if name else ""
            continue
        for p in block.split("\n\n"):
            p = re.sub(r"\\([_\[\]*{}])", r"\1", p.strip())
            if not p or p.startswith(("# ", "Year 1 ·", "[")):
                continue
            kind = "text"
            if p == "Reading guide":
                kind = "guide"
            elif p.startswith("## "):
                n, p = p[3:].split(". ", 1)
                n, lesson, kind = int(n), "", "chapter"
            elif p.startswith("### "):
                p = p[4:]
                if " · " in p:
                    lesson = p.split(" · ")[0]
                    kind = "lesson"
                else:
                    kind, lesson = ("guide" if n == 0 else "verify"), ""
            elif p.startswith("Figure "):
                kind = "table"
            elif p.startswith("Scope. "):
                kind = "scope"
            elif p.startswith("Exercise "):
                kind = "exercise"
            elif p.startswith("Hint. "):
                kind = "hint"
            elif re.match(r"^Solution \S+\. ", p):
                kind = "answer"
            elif p.startswith("Workshop · "):
                kind = "workshop"
            elif p.startswith(("Lemma · ", "Theorem · ", "Example · ", "Theorem. ", "Lemma. ", "Example. ")):
                kind = "result"
            elif p.startswith(("Proof. ", "Solution. ")):
                kind = "argument"
            elif p.startswith("Takeaway. "):
                kind = "takeaway"
            yield kind, p, n, lesson, ""


def chapters():
    src = SOURCE.read_text(encoding="utf-8")
    return re.split(r"(?m)(?=^/-!\n## \d+\. )", src)[1:]


def chapter_file(i):
    blocks = chapters()
    indices = [4, 5, 6, 8, 13, 14, 15] if i == 15 else [i]
    return "import Std\n\n" + "".join(blocks[k-1] for k in indices)
