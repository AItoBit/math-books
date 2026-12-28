"""Index the fourth-year chapters and check every named result against Lean's environment."""

import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SEMESTER = ROOT / "Year 4" / "Semester 2"
COURSES = {
    "TopologySeminar": ("Algebraic Topology · proof seminar", 5),
    "ComplexAnalysis": ("Complex Analysis", 13),
    "MeasureIntegration": ("Measure and Integration", 12),
    "SmoothManifolds": ("Smooth Manifolds", 22),
    "StochasticProcesses": ("Stochastic Processes", 10),
}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
DECL = re.compile(r"^(?:(?:noncomputable|protected|private|scoped) )*(theorem|lemma|def|abbrev|structure|instance) +([\w'.]+)", re.M)
HEADER = re.compile(r"^## (\d+)\. (.+)$", re.M)


def source(module):
    return ROOT / "MathBooks" / (module + ".lean")


def digest(path):
    data = path.read_bytes()
    if path.suffix != ".pdf":
        data = data.replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def chapters(module, count=None):
    text = source(module).read_text(encoding="utf-8")
    headings = list(HEADER.finditer(text))
    if [int(m[1]) for m in headings] != list(range(1, (count or COURSES[module][1]) + 1)):
        raise ValueError(f"{module} needs consecutive chapter numbers starting at one")
    for pos, heading in enumerate(headings):
        end = headings[pos + 1].start() if pos + 1 < len(headings) else len(text)
        yield int(heading[1]), heading[2], text[heading.end():end]


def dependencies():
    return sorted({m for module in COURSES
                   for m in re.findall(r"^(?:public )?import (Mathlib[\w.]*)", source(module).read_text(encoding="utf-8"), re.M)})


def check(module, count=None):
    text = source(module).read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|example|opaque)\b", code):
        raise ValueError(f"Unproved or unindexed declaration in {module}")
    names = [name for _, name in DECL.findall(code)]
    if not names or len(set(names)) != len(names):
        raise ValueError(f"Empty or ambiguous index for {module}")
    listed = []
    for n, title, section in chapters(module, count):
        items = DECL.findall(re.sub(r"/-.*?-/|--[^\n]*", "", "/-!"+section, flags=re.S))
        if not any(kind in ("lemma", "theorem") for kind, _ in items):
            raise ValueError(f"No named proof for {module} {n}")
        if "Scope" not in section:
            raise ValueError(f"Missing scope for {module} {n}")
        listed.extend(name for _, name in items)
    if names != listed:
        raise ValueError(f"Declarations outside chapters in {module}")
    return check_names(module, names)


def check_names(module, names):
    prefix = f"MathBooks.{module}"
    commands = [f"import {prefix}"]
    for name in names:
        commands += [f"#check @{prefix}.{name}", f"#print axioms {prefix}.{name}"]
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                         input="\n".join(commands) + "\n", text=True, encoding="utf-8",
                         capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    results = {}
    for name in names:
        match = re.search(r"^'" + re.escape(f"{prefix}.{name}") +
                          r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                          run.stdout, re.M)
        if not match:
            raise ValueError(f"No axiom report for {prefix}.{name}")
        used = {a.strip() for a in (match[1] or "").split(",") if a.strip()}
        if used - ALLOWED:
            raise ValueError(f"Unexpected dependencies for {name}: {used - ALLOWED}")
        results[name] = sorted(used)
    print(f"{prefix}: {len(results)} declarations checked", flush=True)
    return results


def audit():
    report = {module: check(module) for module in COURSES}
    path = ROOT / ".lake/build/year4-axioms.json"
    path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


def books():
    data = json.loads((SEMESTER / "edition.json").read_text(encoding="utf-8"))
    out = {}
    for mod, (_, count) in COURSES.items():
        book = data[mod]
        pdf = SEMESTER / f"{mod}.pdf"
        if digest(pdf) != book["pdf"] or digest(source(mod)) != book["source"]:
            raise ValueError(f"Print edition is out of sync for {mod}. Regenerate it with tools/print_year4.py.")
        refs = re.findall(rf"books/{mod}\.pdf#page=(\d+)", source(mod).read_text(encoding="utf-8"))
        if list(map(int, refs)) != [1, *book["chapters"], book["verification"]] or len(book["chapters"]) != count:
            raise ValueError(f"Check print destinations in {mod}")
        out[mod] = (pdf.name, book["pages"], count)
    return out


if __name__ == "__main__":
    subprocess.run(["lake", "build", *("MathBooks." + m for m in COURSES)], cwd=ROOT, check=True)
    audit()
