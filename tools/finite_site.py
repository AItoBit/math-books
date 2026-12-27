"""Publish the finite probability chapter downloads, shared figures and proof index."""
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
from finite_figures import CAPTIONS, svg
from year2 import ALLOWED, HEADING, ROOT, inspect, read

MODULE = "FiniteProbability"
FILE = ROOT / "Year 2/Semester 1/FiniteProbability.pdf"
MAP = ROOT / "tools/print-map/FiniteProbability.json"
EDITION = json.loads(MAP.read_text(encoding="utf-8"))
BASE = "https://github.com/AItoBit/math-books/blob/main/MathBooks/FiniteProbability.lean"
PACKAGE = """name = "finite-probability"
defaultTargets = ["FiniteProbability"]

[[lean_lib]]
name = "FiniteProbability"
leanOptions = {doc.verso = true}
"""
GUIDE = """# Finite Probability

The book is in FiniteProbability.lean. Install the toolchain named in
lean-toolchain and use the following commands in this directory.

    lake build
    lake env lean Audit.lean
    lake env leanchecker -v FiniteProbability

The source uses only Std. The declarations belong to the namespace
MathBooks.FiniteProbability. The statement and solution for each exercise
are in the documentation block above its proof. Verification.json maps the
names to printed pages, source lines and transitive axiom dependencies.

The chapter downloads include all preceding lessons so that the declarations
they use are available in a single file. Start at the last numbered heading.
"""


def preflight():
    source = read(MODULE)
    entries = inspect(MODULE,source)
    pages = EDITION["declarations"]
    if (set(pages)!={e.name for e in entries} or
        sha256(source.encode()).hexdigest()!=EDITION["sha256"] or
        sha256(FILE.read_bytes()).hexdigest()!=EDITION["pdf"]):
        raise ValueError("Rebuild the Finite Probability print edition")
    if [int(v) for v in re.findall(r"books/FiniteProbability\.pdf#page=(\d+)",source)] != [
            1,3,*EDITION["chapters"],EDITION["pages"]]:
        raise ValueError("Stale Finite Probability layout")
    package = ROOT / ".lake/build/finite-standalone/FiniteProbability.zip"
    work = ROOT / ".lake/build/finite-standalone"
    work.mkdir(parents=True,exist_ok=True)
    check = "import FiniteProbability\n"+"".join(
        f"#check MathBooks.{MODULE}.{e.name}\n#print axioms MathBooks.{MODULE}.{e.name}\n" for e in entries)
    files = {"lakefile.toml":PACKAGE, "lean-toolchain":(ROOT/"lean-toolchain").read_text(),
             "FiniteProbability.lean":source,"Audit.lean":check,"README.md":GUIDE}
    for path,text in files.items():
        (work/path).write_text(text,encoding="utf-8",newline="\n")
    def run(*cmd):
        p = subprocess.run(cmd,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8")
        if p.returncode:
            raise RuntimeError(p.stdout[-4700:])
        return p.stdout
    run("lake","build")
    listing = run("lake","env","lean","Audit.lean")
    if "replaying FiniteProbability" not in run("lake","env","leanchecker","-v",MODULE):
        raise ValueError("Missing Lean replay for Finite Probability")
    pattern = r"^'MathBooks\.FiniteProbability\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
    deps = {name:sorted(raw.split(", ")) if raw else [] for name,raw in re.findall(pattern,listing,re.M)}
    if set(deps)!=set(pages) or any(set(row)-ALLOWED for row in deps.values()):
        raise ValueError("Check dependencies in Finite Probability")
    info = {e.name:dict(lesson=e.lesson,kind=e.kind,line=e.line,page=pages[e.name],axioms=deps[e.name])
            for e in entries}
    report = dict(EDITION,declarations=info,toolchain=files["lean-toolchain"].strip(),kernelReplay=True)
    files["Verification.json"]=json.dumps(report,indent=2,ensure_ascii=False)+"\n"
    with ZipFile(package,"w") as archive:
        for path,text in files.items():
            archive.writestr(ZipInfo(MODULE+"/"+path),text.encode(),compress_type=ZIP_DEFLATED)
    for path in ["FiniteProbability.lean","Verification.json"]:
        (work/path).write_bytes(files[path].encode())
    print(f"Finite Probability · {len(entries)} checked proofs and kernel replay", flush=True)
    # Report the changed chapter rows if a contributor forgot to refresh the index.
    current = (ROOT / "Verification.md").read_text(encoding="utf-8")
    for e in entries:
        axioms = ", ".join(deps[e.name]) or "none"
        row = f"| {e.lesson} | {e.kind} | [`{e.name}`](MathBooks/{MODULE}.lean#L{e.line}) | {axioms} |"
        if row not in current:
            print("Updated proof row", row, flush=True)
    return entries, deps


def stage(out,checked):
    entries,deps = checked
    source = read(MODULE)
    pages = EDITION["declarations"]
    here = out / "verification" / MODULE
    here.mkdir(parents=True,exist_ok=True)
    work = ROOT / ".lake/build/finite-standalone"
    for name in ("FiniteProbability.zip", "FiniteProbability.lean", "Verification.json"):
        (here/name).write_bytes((work/name).read_bytes())
    headings = list(HEADING.finditer(source))
    rendered = out/"MathBooks"/MODULE/"index.html"
    html = rendered.read_text(encoding="utf-8")
    index = [f"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Finite Probability · proof index</title>
<style>body{{color:#163442;background:#fcfbf7;font:17px/1.55 system-ui;max-width:980px;margin:auto;padding:2rem 5%}}
h1,h2{{font:normal 2.4em Georgia,serif}}h2{{font-size:1.55em}}a{{color:#006d67;text-underline-offset:.2em}}
li{{padding:.72rem 0;border-bottom:1px solid #d5e0dc;overflow-wrap:anywhere}}small{{display:block;color:#495f66}}
ul{{list-style:none;padding:0}}input{{font:inherit;padding:.6em;max-width:92%}}nav a{{margin-right:.5rem}}
section{{margin-top:2.4rem}}code{{font-size:.95em}}</style>
<nav><a href="../../read/finite-probability/">Read the book</a> <a href="../../MathBooks/FiniteProbability/">Verso</a>
<a href="FiniteProbability.zip">Lean project</a> <a href="Verification.json">Verification data</a></nav>
<h1>Finite Probability</h1>
<p>All {len(entries)} named results were checked with Lean 4.36.0 and replayed with leanchecker.
Each row lists the dependencies reported by Lean. The English arguments and figures require human review.</p>
<label>Filter by name, topic or kind &nbsp;<input type="search" id="query" placeholder="Try Bayes or workshop"></label>
<p id="status" aria-live="polite"></p>"""]
    for i,h in enumerate(headings,1):
        chapter = out/"read/finite-probability"/str(i)
        chapter.mkdir(parents=True,exist_ok=True)
        if i<len(headings):
            stop=source.rindex("/-!",0,headings[i].start())
            excerpt=source[:stop].rstrip()+"\n\nend MathBooks.FiniteProbability\n"
        else:
            excerpt=source
        (chapter/"Chapter.lean").write_bytes(excerpt.encode())
        if i in CAPTIONS:
            name=f"books/finite-{i}.svg"
            (out/name).write_text(svg(i),encoding="utf-8")
            cap=escape(CAPTIONS[i])
            fig=(f'<figure class="course-plate"><img src="{name}" alt="{cap}" style="width:100%;height:auto">'
                 f'<figcaption>Figure {i}. {cap}</figcaption></figure>')
            # Insert after the chapter's print link in Verso, before reader extraction.
            pg=EDITION["chapters"][i-1]
            pos=html.index("</p>",html.index(f'href="books/FiniteProbability.pdf#page={pg}"'))+4
            html=html[:pos]+fig+html[pos:]
        index.append(f'<section id="chapter-{i}"><h2><a href="../../read/finite-probability/{i}/">{i}. {escape(h[2])}</a></h2>'
                     f'<nav><a href="../../MathBooks/FiniteProbability/?chapter={i}">Verso</a>'
                     f'<a href="../../read/finite-probability/{i}/Chapter.lean" download="Lesson{i}.lean">Lean through lesson {i}</a></nav><ul>')
        for e in entries:
            if e.lesson!=i:continue
            name=e.name
            index.append(f'<li>{e.kind} · <a href="{BASE}#L{e.line}"><code>{name}</code></a>'
                         f' · <a href="../../books/FiniteProbability.pdf#page={pages[name]}">p. {pages[name]}</a>'
                         f'<small>Foundational dependencies · {", ".join(deps[name]) or "none"}</small></li>')
        index.append("</ul></section>")
    index.append("""<script>
const query=document.querySelector('#query');
query.addEventListener('input',()=>{
 let total=0;
 const term=query.value.trim().toLowerCase();
 for(const section of document.querySelectorAll('section')){
   const topic=section.querySelector('h2').textContent.toLowerCase();
   let matches=0;
   for(const li of section.querySelectorAll('li')){
     li.hidden=!(topic+' '+li.textContent.toLowerCase()).includes(term);
     if(!li.hidden) matches++;
   }
   section.hidden=!matches;
   total+=matches;
 }
 document.querySelector('#status').textContent=total+' matching results';
});
</script></html>""")
    rendered.write_text(html,encoding="utf-8")
    (here/"index.html").write_text("\n".join(index),encoding="utf-8")
    print(f"Finite Probability · {len(entries)} checked proofs, {len(headings)} cumulative downloads and kernel replay")
