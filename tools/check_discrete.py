"""Rebuild the downloadable Std project, check each name and replay the compiled module."""
import json
import re
import shutil
import subprocess
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from discrete_book import ROOT, SOURCE, MAP, REPORT, DIR, PDF, TABLES, stream, digest, figure_id

WORK = ROOT / ".lake/build/discrete-standalone"
FILE = WORK.parent / "Discrete.zip"
PACKAGE = """name = "discrete"
version = "4.0.0"
defaultTargets = ["Discrete"]

[[lean_lib]]
name = "Discrete"
"""
README = """# Discrete Mathematics with Lean 4

Install Lean via elan, open this folder and run the following commands.

    lake build
    lake env lean Audit.lean
    lake env leanchecker -v Discrete

The project uses only Lean and Std. Open Discrete.lean at the first theorem, pack.
Proof names are qualified by the lesson namespace. Verification.json maps the source
lines to the print edition. The book, reader and proof index are at
https://aitobit.github.io/math-books/read/discrete/ and
https://aitobit.github.io/math-books/verification/Discrete/ .

The replay checks formal claims under their hypotheses. It makes no claim that
every interpretation of a model follows from the model's arithmetic.
"""


def verify():
    meta = json.loads(MAP.read_text(encoding="utf-8"))
    src = SOURCE.read_text(encoding="utf-8")
    stripped = re.sub(r"/-.*?-/|--[^\n]*", lambda m: "\n"*m[0].count("\n"), src, flags=re.S)
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|opaque|example|lemma)\b", stripped):
        raise ValueError("Check proof placeholders and trust assumptions")
    loc = iter((m[1],1+stripped.count("\n",0,m.start())) for m in re.finditer(r"^theorem (\w+)",stripped,re.M))
    rows, figures, pointers, hints = {}, [], [1], set()
    exercises = {}
    solved = set()
    stated = 0
    pending = None
    cursor = 0
    for kind, body, chapter, lesson, name in stream():
        if kind in {"result", "exercise"}:
            if pending or exercises:
                raise ValueError(f"Unfinished proof before {body}")
            stated += 1
            if kind == "exercise":
                needle = body.split(" · ")[0] + " · "
            elif " · " not in body:
                needle = body.split()[0] + " "
            else:
                needle = body.split()[0] + " · "
            cursor = src.index("\n"+needle, cursor + 1)
            item = dict(statement=1+src.count("\n",0,cursor+1), title=body.split(" · ")[-1],
                        number=body.split()[1] if kind=="exercise" else lesson)
            if kind == "exercise":
                if item["number"] in solved:
                    raise ValueError(f"Duplicate exercise {body}")
                exercises[item["number"]] = item
                hinted = False
            else:
                pending = item
                explained = False
        if kind == "argument":
            if pending is None or explained:
                raise ValueError(f"Unexpected argument {body}")
            explained = True
        if kind == "answer":
            number = body.split()[1].rstrip(".")
            if not exercises or not hinted or number not in exercises:
                raise ValueError(f"Missing question or hint for {number}")
            pending = exercises.pop(number)
            solved.add(number)
            explained = True
        if kind == "chapter":
            pointers.append(meta["chapters"][str(chapter)])
        if kind == "lesson":
            pointers.append(meta["lessons"][lesson])
        if kind == "verify":
            pointers.append(meta["verify"])
        if kind == "table":
            tag = figure_id(body)
            figures.append(tag)
            if body != f'Figure {tag}. {TABLES[tag]["caption"]}':
                raise ValueError(f"Caption mismatch for {tag}")
        if kind == "hint":
            if not exercises or hinted:
                raise ValueError(f"Unexpected hint {body}")
            hinted = True
            hints.add(body)
        if kind in {"result","exercise"}:
            role = body.split()[0].rstrip(".")
        if kind == "answer":
            role = "Exercise"
        if name:
            short, line = next(loc)
            if name in rows or short != name.split(".")[-1]:
                raise ValueError(name)
            if pending is None or not explained or pending["statement"]>=line:
                raise ValueError(f"Missing explanation for {name}")
            rows[name] = dict(**pending, line=line, chapter=chapter, lesson=lesson, role=role, kind=role,
                              page=meta["declarations"][name])
            pending = None
    if exercises or pending:
        raise ValueError("Unmatched English statement")
    links = [int(x) for x in re.findall(r"books/Discrete\.pdf#page=(\d+)",src)]
    if pointers != links or min(links)<1 or max(links)>meta["pages"]:
        raise ValueError("Print and source links disagree")
    expected = {f"{lesson}.{k}" for lesson in meta["lessons"] for k in (1, 2)}
    if solved != expected or solved != set(meta["exercises"]) or solved != set(meta["answers"]):
        raise ValueError("Exercise identifiers disagree with the PDF map")
    if stated != len(rows) or len(figures) != len(TABLES) or set(figures) != set(meta["figures"]):
        raise ValueError("Unmatched statements or figures")
    if len(rows)!=520 or len(hints)!=188 or len(meta["lessons"])!=94 or \
            sum(r["role"]=="Exercise" for r in rows.values())!=188 or \
            next(loc,None) or set(rows)!=set(meta["declarations"]) or set(figures)!=set(TABLES):
        raise ValueError("Incomplete discrete course")
    WORK.mkdir(exist_ok=True,parents=True)
    (WORK/"lakefile.toml").write_text(PACKAGE,encoding="utf-8")
    shutil.copyfile(ROOT/"lean-toolchain",WORK/"lean-toolchain")
    shutil.copyfile(SOURCE,WORK/"Discrete.lean")
    (WORK/"Audit.lean").write_text("import Discrete\n\n"+"".join(
        f"#check {name}\n#print axioms {name}\n" for name in rows),encoding="utf-8")
    (WORK/"README.md").write_text(README,encoding="utf-8")
    def run(*cmd):
        p = subprocess.run(cmd,cwd=WORK,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8")
        if p.returncode:
            print(p.stdout[-5000:])
            p.check_returncode()
        return p.stdout
    print("Checking the standalone Discrete course",flush=True)
    run("lake","build")
    output = run("lake","env","lean","Audit.lean")
    replay = run("lake","env","leanchecker","-v","Discrete")
    if "replaying Discrete" not in replay:
        raise ValueError("Missing replay result")
    seen=set()
    for name,deps in re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",output,re.M):
        axioms=sorted(deps.split(", ")) if deps else []
        if not set(axioms)<={"propext","Quot.sound","Classical.choice"}:
            raise ValueError((name,axioms))
        rows[name]["axioms"]=axioms
        seen.add(name)
    if set(rows)!=seen:
        raise ValueError("Missing dependencies",set(rows)-seen)
    web = ROOT / "web/first-year/Discrete"
    obj=dict(toolchain=(ROOT/"lean-toolchain").read_text().strip(),pages=meta["pages"],
             chapters=len(meta["chapters"]),lessons=len(meta["lessons"]),figures=len(TABLES)+len(meta["chapters"]),
             exercises=len(solved),kernelReplay=True,declarations=rows,
             coverage=dict(englishStatements=stated,matchedProofs=len(rows),
                           exercisesWithHintAndSolution=len(solved)),
             sha256=digest(SOURCE),hashes={p.name:digest(p) for p in (SOURCE,PDF,MAP,DIR/"figures.json",*sorted(DIR.glob("figure-*.svg")),web/"captions.json",*sorted(web.glob("*.svg")))})
    REPORT.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
    shutil.copyfile(REPORT,WORK/"Verification.json")
    with ZipFile(FILE,"w") as archive:
        for path in ["Discrete.lean","Audit.lean","lean-toolchain","lakefile.toml","README.md","Verification.json"]:
            archive.writestr(ZipInfo("Discrete/"+path), (WORK/path).read_bytes(),compress_type=ZIP_DEFLATED)
    print(f"Discrete Mathematics · {len(rows)} declarations checked and replayed")
    return obj


if __name__=="__main__":
    verify()
