"""Publish the same optimization figures and proof locations in all reading modes."""
from hashlib import sha256
from html import escape
import json
import re
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from year2 import HEADING, ROOT, inspect, read
from optimization_figures import CAPTIONS, figure

MODULE = "LinearOptimization"
READER = "read/linear-optimization"
INDEX = "verification/LinearOptimization"
GITHUB = "https://github.com/AItoBit/math-books/blob/main/MathBooks/LinearOptimization.lean"


def stage(out):
    route = json.loads((ROOT / "tools/print-map/LinearOptimization.json").read_text())
    source = read(MODULE)
    entries = inspect(MODULE, source)
    pdf = (out / "books/LinearOptimization.pdf").read_bytes()
    if (sha256(source.encode()).hexdigest() != route["source"] or
            sha256(pdf).hexdigest() != route["pdf"]):
        raise ValueError("Reprint LinearOptimization and review its page map")
    headings = list(HEADING.finditer(source))
    at = route["proofs"]
    if len(headings) != len(route["chapters"]) or set(at) != {e.name for e in entries}:
        raise ValueError("Optimization proof map differs from the book")

    # year2.check has compared this exact table with Lean's transitive axiom reports.
    audit = (ROOT / "Verification.md").read_text(encoding="utf-8")
    deps = dict(re.findall(r"\[\x60(\w+)\x60\]\(MathBooks/LinearOptimization\.lean#L\d+\) \| (.*?) \|", audit))
    if deps.keys() != at.keys():
        raise ValueError("Missing optimization axiom records")

    target = out / INDEX
    target.mkdir(parents=True, exist_ok=True)
    (target / "LinearOptimization.lean").write_text(source, encoding="utf-8")
    with ZipFile(target / "LinearOptimization.zip", "w") as archive:
        for path, data in [("lean-toolchain", (ROOT / "lean-toolchain").read_text()),
                           ("lakefile.toml", 'name = "optimization"\ndefaultTargets = ["LinearOptimization"]\n\n'
                            '[[lean_lib]]\nname = "LinearOptimization"\nleanOptions = {doc.verso = true}\n'),
                           ("LinearOptimization.lean", source),
                           ("README.md", "# Linear Optimization\n\nRun `lake build` in this directory. "
                            "This stand-alone book uses Std from the pinned Lean release.\n")]:
            archive.writestr(ZipInfo(path), data.encode(), compress_type=ZIP_DEFLATED)
    verso = out / "MathBooks/LinearOptimization/index.html"
    markup = verso.read_text(encoding="utf-8")
    markup = re.sub(r'<figure class="opt-figure">.*?</figure>', '', markup, flags=re.S)
    sections = []
    for i, heading in enumerate(headings, 1):
        pg = route["chapters"][i-1]
        stop = headings[i].start() if i < len(headings) else len(source)
        lesson = source[heading.start():stop]
        if f"books/LinearOptimization.pdf#page={pg})" not in lesson:
            raise ValueError(f"Stale optimization page at {i}")
        # Prefixes retain definitions and earlier lemmas, so each download can run on its own.
        start_next = source.rfind("/-!", 0, stop)
        chunk = source if i == len(headings) else source[:start_next].rstrip()+"\n\nend MathBooks.LinearOptimization\n"
        folder = out / READER / str(i)
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "Chapter.lean").write_text(chunk, encoding="utf-8")
        if i in CAPTIONS:
            svg = f"books/optimization-{i}.svg"
            (out / svg).write_text(figure(i), encoding="utf-8")
            art = (f'<figure class="opt-figure"><img src="{svg}" style="width:100%" '
                   f'alt="{escape(CAPTIONS[i])}"/><figcaption>Figure {i}. {escape(CAPTIONS[i])}</figcaption></figure>')
            pattern = rf'<p><a href="books/LinearOptimization\.pdf#page={pg}">Page {pg}</a></p><p>.*?</p>'
            markup, count = re.subn(pattern, lambda m: m[0]+art, markup, flags=re.S)
            if count != 1:
                raise ValueError(f"Missing figure anchor for lesson {i}")

        rows = []
        last = route["chapters"][i] if i < len(headings) else route["pages"]-1
        for e in (e for e in entries if e.lesson == i):
            if not pg <= at[e.name] < last:
                raise ValueError(f"Check the page for {e.name}")
            rows.append(f'<li id="{e.name}"><b>{e.kind}</b> <a href="{GITHUB}#L{e.line}">'
                        f'<code>{e.name}</code></a> · <a href="../../books/LinearOptimization.pdf#page={at[e.name]}">'
                        f'p. {at[e.name]}</a><small>{escape(deps[e.name])}</small></li>')
        sections.append(f'<section id="chapter-{i}"><h2>{i}. {escape(heading[2])}</h2>'
                        f'<a href="../../{READER}/{i}/">Read</a> · '
                        f'<a href="../../MathBooks/{MODULE}/?chapter={i}">Verso</a> · '
                        f'<a href="../../{READER}/{i}/Chapter.lean" download>Lean through lesson {i}</a>'
                        f'<ul>{"".join(rows)}</ul></section>')
    verso.write_text(markup, encoding="utf-8")
    html = f"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Linear Optimization · Proof index</title>
<style>body{{margin:3rem auto;padding:0 1rem;max-width:48rem;color:#173744;font:1.08rem/1.5 system-ui}}
h1,h2{{font-family:Georgia,serif}}a{{color:#106450}}section{{padding:.5rem 0;border-top:1px solid #bbd0d5}}
li{{padding:.35rem 0}}small{{display:block;color:#405968}}code{{overflow-wrap:anywhere}}</style>
<a href="../../{READER}/">Linear Optimization</a>
<h1>Proof index</h1><p>{len(entries)} named results in {len(headings)} lessons.
Select a declaration to see its formal statement and proof, or a page to read its English argument.
The line below each result lists the foundational axioms reported by Lean.</p>
<p><a href="LinearOptimization.zip">Standalone project</a> ·
<a href="LinearOptimization.lean" download>Full source</a></p>
<p>Extract the project and run <code>lake build</code> with Lean 4.36.0.
Each lesson file includes the preceding lessons. The repository checks the transitive dependencies
with <code>python3 tools/year2.py</code>. Mathematical interpretation and diagrams require separate review.</p>
{"".join(sections)}</html>"""
    (target / "index.html").write_text(html, encoding="utf-8")


def check_reader(chapters):
    entries = inspect(MODULE, read(MODULE))
    for e in entries:
        if f"Lean 4 · {e.name}</summary>" not in chapters[e.lesson-1]:
            raise ValueError(f"Missing Lean proof in reader for {e.name}")
    for i, chapter in enumerate(chapters, 1):
        if (chapter.count('<figure class="opt-figure">') != int(i in CAPTIONS)
                or '<details class="hint">' not in chapter
                or '<details class="solution">' not in chapter):
            raise ValueError(f"Check optimization practice and figures in lesson {i}")



def check_source():
    """Run the standalone edition without Mathlib and expose its exact dependencies."""
    import subprocess
    src = read(MODULE)
    entries = inspect(MODULE, src)
    commands = "".join(f"#print axioms MathBooks.{MODULE}.{e.name}\n" for e in entries)
    proc = subprocess.run(["lean", "-Ddoc.verso=true", "--stdin"], input=src+"\n"+commands,
                          encoding="utf-8", cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    print(proc.stdout, flush=True)
    proc.check_returncode()
    expected = sha256(src.encode()).hexdigest()
    if expected not in (ROOT / "Verification.md").read_text(encoding="utf-8"):
        raise ValueError("Refresh the Linear Optimization proof index with python3 tools/year2.py --update")


if __name__ == "__main__":
    check_source()
