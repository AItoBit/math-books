"""Publish the illustrated reader and check its correspondence to the pinned course."""
import base64
import csv
from hashlib import sha256
from html import escape
import io
import json
from pathlib import Path
import re
import shutil
from zipfile import ZipFile

NAME = "NonlinearDynamics"
ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "Year 4/Semester 2/NonlinearDynamics_Project.zip"
MANUSCRIPT = ROOT / "MathBooks/NonlinearDynamics.lean"


def course_material():
    with ZipFile(PACKAGE) as z:
        def read(name):
            return z.read(f"{NAME}/{name}").decode("utf-8-sig")
        src = read(NAME + ".lean")
        native = read("Reading.lean")
        captions = json.loads(read("captions.json"))
        record = json.loads(read("verification/check.json"))
        log = read("verification/types-and-axioms.txt")
        rows = list(csv.DictReader(io.StringIO(read("verification/register.csv"))))
        scope = list(csv.DictReader(io.StringIO(read("verification/scope.tsv")), delimiter="\t"))
        raw = read(NAME + "_Study.html").split("const chapters=", 1)[1]
    chapters, end = json.JSONDecoder().raw_decode(raw)
    download, _ = json.JSONDecoder().raw_decode(raw[end:].removeprefix(", source="))
    docs = re.compile(r"/-!\n.*?\n-/", re.S)
    code = docs.sub("", src)
    if code != docs.sub("", native) or download != native:
        raise ValueError("The study download must retain the recorded Lean commands")
    if (sha256(src.encode()).hexdigest() != record["sha256"]
            or record["exit_code"] != 0 or record["status"] != "named-check-passed"
            or re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", code)):
        raise ValueError("Invalid evidence for Nonlinear Dynamics")
    names = [row["Declaration"] for row in rows]
    if (len(set(names)) != 119 or len(rows) != 119 or len(chapters) != 15
            or names != record["targets"] or names != [s["Declaration"] for s in scope]
            or names != ["Dynamics." + n for n in re.findall(r"^(?:theorem|lemma) (\w+)", src, re.M)]):
        raise ValueError("Incorrect declaration inventory")
    reports = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log, re.M)
    if [a for a, _ in reports] != names:
        raise ValueError("Incomplete Lean audit")
    for a, raw in reports:
        deps = sorted(x.strip() for x in raw.split(",") if x.strip())
        if deps != record["axioms"][a] or set(deps) - {"propext", "Quot.sound", "Classical.choice"}:
            raise ValueError("Unexpected dependencies in " + a)
    items = [b for c in chapters for b in c["items"]]
    fence = chr(96) * 3
    verso = MANUSCRIPT.read_text(encoding="utf-8")
    blocks = re.findall("^" + fence + r"\n(.*?)\n" + fence + "$", verso, re.M | re.S)
    for row, item, block, note in zip(rows, items, blocks, scope, strict=True):
        first, last = int(row["Block starts"]), int(row["Block ends"])
        original = "\n".join(src.splitlines()[first - 1:last])
        if (row["Declaration"] != "Dynamics." + item["name"] or row["Heading"] != item["title"]
                or str(item["pg"]) != row["Page"] or item["scope"] != escape(note["Formal scope"])
                or original.strip() != block.strip() or item["code"].strip() != block.strip()
                or f"study/{NAME}/?page={item['pg']}" not in verso
                or f"books/{NAME}.pdf#page={item['pg']}" not in verso):
            raise ValueError(f"Check the print, study and Lean entries for {row['Declaration']}")
    for chapter, caption in zip(chapters, captions, strict=True):
        chapter["tex_caption"] = caption
    return chapters, rows, scope, record, native, log


def stage(out, fragments):
    """Add the same vector diagrams to the web and EPUB versions and build a proof register."""
    chapters, rows, scope, record, native, log = course_material()
    target = out / "verification" / NAME
    target.mkdir(exist_ok=True, parents=True)
    (target / "Reading.lean").write_text(native, encoding="utf-8")
    (target / "types-and-axioms.txt").write_text(log, encoding="utf-8")
    shutil.copyfile(PACKAGE, target / PACKAGE.name)
    index = ['''<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Nonlinear Dynamics · Proof index</title>
<style>
*{box-sizing:border-box}body{max-width:54rem;margin:auto;padding:2rem 5%;font:17px/1.55 system-ui;color:#172f42;background:#fcfbf6}
a{color:#076961;text-underline-offset:.2em}h1,h2{font-family:Georgia,serif;line-height:1.16}
article{border-top:1px solid #becfcd;padding-bottom:1.4rem;scroll-margin:1rem}
code,pre{font-size:.87em;overflow-wrap:anywhere}pre{white-space:pre-wrap;padding:1rem;background:#e8f1ef}
nav{display:flex;flex-wrap:wrap;gap:.5em 1em}summary{cursor:pointer;color:#166964}
article:target{border-top:3px solid #a34a24}input{font:inherit;width:100%;padding:.55rem}
</style><body><a href="../../read/nonlinear-dynamics/">← Nonlinear Dynamics and Chaos</a>
<h1>Proof index</h1>
<p>119 numbered results in 15 chapters. The saved Lean 4.28.0 transcript identifies the formal types and their axiom dependencies. Each entry gives the printed page, the assumptions and the commands in the proof source. A source excerpt uses the definitions and imports that precede it.</p>
<nav><a href="Reading.lean" download>Native Verso manuscript</a>
<a href="NonlinearDynamics_Project.zip">Full project</a><a href="types-and-axioms.txt">Saved transcript</a>
<a href="../../books/NonlinearDynamics.pdf#page=6">Verification guide</a></nav>
<p><label>Find a title, hypothesis or declaration <input id="find" type="search"></label></p>
<nav>''']
    index.extend(f'<a href="#chapter-{i}">{i}</a>' for i in range(1, 16))
    index.append('</nav>')
    citations = {r["Declaration"].split(".")[1]: r["Block starts"] for r in rows}
    notes = {s["Declaration"]: s for s in scope}
    by_name = {r["Declaration"]: r for r in rows}
    result = []
    for c, section in zip(chapters, fragments, strict=True):
        i = c["i"]
        svg = base64.b64decode(c["plot"].split(",", 1)[1], validate=True)
        if b"<svg" not in svg or b"<script" in svg.lower():
            raise ValueError("Unexpected illustration")
        name = f"figure-{i:02}.svg"
        (target / name).write_bytes(svg)
        alt = escape(re.sub(r"<[^>]*>", "", re.sub(r"<annotation.*?</annotation>", "", c["caption"])))
        caption = re.sub(r"\$([^$]+)\$", r'<code class="math inline">\1</code>', escape(c["tex_caption"], quote=False))
        fig = (f'<figure><img src="verification/{NAME}/{name}" alt="{alt}" style="width:100%"/>'
               f'<figcaption>Figure {i}. {caption}</figcaption></figure>')
        # Print the figure after the chapter introduction and before its list of results.
        pos = section.find('<ul')
        result.append(section[:pos] + fig + section[pos:] if pos >= 0 else fig + section)
        index.append(f'<h2 id="chapter-{i}"><a href="../../read/nonlinear-dynamics/{i}/">{i}. {escape(c["title"])}</a></h2>')
        for item in c["items"]:
            decl = "Dynamics." + item["name"]
            row, note = by_name[decl], notes[decl]
            page = row["Page"]
            earlier = [x.strip() for x in row['Earlier results named directly in block'].split(',') if x.strip()]
            links = ", ".join(f'<a href="#line-{citations[t]}">{escape(t)}</a>' for t in earlier)
            refs = f"<p>Earlier named results used here · {links}</p>" if links else ""
            axioms = ", ".join(record["axioms"][decl]) or "none"
            index.append(f'''<article id="line-{row['Block starts']}">
<h3>{row['Category']} {note['ID']} · {escape(row['Heading'])}</h3>
<code>{decl}</code><p>{item['scope']}</p><nav>
<a href="../../books/{NAME}.pdf#page={page}">PDF {page}</a>
<a href="../../study/{NAME}/?page={page}">English argument and Lean proof</a>
<a href="../../MathBooks/{NAME}/?chapter={i}">Verso</a></nav>
{refs}<details><summary>Lean commands and recorded axioms</summary>
<pre>{escape(item['code'])}</pre>Recorded dependencies · {escape(axioms)}</details></article>''')
    index.append('''<script>
const search=document.querySelector('#find');
function filter(){for(const a of document.querySelectorAll('article'))a.hidden=!a.textContent.toLowerCase().includes(search.value.trim().toLowerCase())}
search.oninput=filter;
window.onhashchange=()=>{search.value='';filter();document.querySelector(':target')?.scrollIntoView()}
</script></body></html>''')
    (target / "index.html").write_text("\n".join(index), encoding="utf-8")
    return result

