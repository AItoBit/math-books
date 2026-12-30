"""Reproduce the Chapter 16 and seminar dependency report, and the reading guide."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
book = here.parent


def require(test, why):
    if not test:
        raise ValueError(why)


def sync(path, value):
    if sys.argv[1:] == ["--write"]:
        path.write_bytes(value.encode())
    require(path.read_text(encoding="utf-8") == value, "Mismatch in " + path.name)


def audit():
    root = (here/"Seminar.lean").read_text(encoding="utf-8")
    modules = ["Readings", "Paths", "Coins", "Census"]
    require(root == "".join("import Seminar." + name + "\n" for name in modules) +
            "\nset_option warningAsError true\n", "Seminar root changed")
    require(sorted(f.stem for f in (here/"Seminar").glob("*.lean")) == sorted(modules),
            "Module list changed")
    names = []
    header = ["C37 • Lean 4.36.0", "Book SHA256 " +
              hashlib.sha256((book/"C37.lean").read_bytes()).hexdigest()]
    for module in modules:
        path = here/"Seminar"/(module + ".lean")
        code = re.sub(r"(?s)/-.*?-/", "", path.read_text(encoding="utf-8"))
        code = re.sub(r"--.*", "", code)
        require(re.findall(r"^import (.*)$", code, re.M) == ["C37"], "Unexpected import")
        ns = "C37." + module
        require(re.findall(r"^(?:namespace|end) (.*)$", code, re.M) == [ns, ns],
                "Unexpected scope in " + module)
        banned = r"\b(sorry|admit|sorryAx|unsafe|axiom|opaque|native_decide|extern|implemented_by|run_tac)\b"
        require(not re.search(banned, code), "Unexpected declaration in " + module)
        options = ["warningAsError true"] + (["maxRecDepth 4096"] if module == "Census" else [])
        require(re.findall(r"^set_option (.*)$", code, re.M) == options, "Option change")
        entries = re.findall(r"^theorem ([\w']+)", code, re.M)
        require(entries and len(entries) == len(re.findall(r"\b(theorem|lemma)\b", code)),
                "Declaration missing from index")
        header.append(f"{module}.lean  {len(entries)}  {hashlib.sha256(path.read_bytes()).hexdigest()}")
        names.extend(ns + "." + e for e in entries)
    require(len(names) == len(set(names)) == 68, "Companion theorem count changed")
    sync(here/"SeminarAudit.lean", "import Seminar\n\n" +
         "".join("#print axioms " + n + "\n" for n in names))
    r = subprocess.run(["lake", "env", "lean", "SeminarAudit.lean"], cwd=here,
                       text=True, capture_output=True, encoding="utf-8")
    require(r.returncode == 0, r.stdout + r.stderr)
    lines = r.stdout.splitlines()
    require(len(lines) == len(names), "Missing or unexpected Lean output")
    for n, ln in zip(names, lines):
        m = re.fullmatch("'" + re.escape(n) +
                         r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", ln)
        require(m, "Malformed report for " + n)
        if m[1]:
            require(set(m[1].split(", ")) <= {"Classical.choice", "propext", "Quot.sound"},
                    "Unexpected dependency of " + n)
    sync(here/"seminar-axioms.txt", "\n".join(header) + "\n\n" + r.stdout)
    print("Checked", len(names), "companion theorems in", len(modules), "modules.")
    return names
