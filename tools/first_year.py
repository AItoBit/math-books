"""Cross-check the printed Discrete and Calculus proof inventories with Lean."""
from collections import Counter
from html import escape
import json
import re
import shutil
import subprocess

from year4 import ALLOWED, ROOT, digest, source

VOLUMES = {
    "Discrete": ("Discrete Mathematics", "discrete", 212, 376, 188),
    "Calculus": ("Calculus II", "calculus", 216, 194, 73),
    "CalculusPractice": ("Calculus II practice", "calculus-practice", 18, 22, 73),
}


def dependencies():
    return re.findall(r"^public import (Mathlib[\w.]*)", source("Calculus").read_text(encoding="utf-8"), re.M)


def inventory(module):
    _, _, pages, expected, exercises = VOLUMES[module]
    text = source(module).read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", code):
        raise ValueError(f"Unexpected proof shortcut in {module}")
    if len(re.findall(r"^Hint\. ", text, re.M)) != exercises:
        raise ValueError(f"Check exercise hints in {module}")
    results = {}
    ns, chapter, page, label, title = "", 0, 0, "", ""
    for line, s in enumerate(text.splitlines(), 1):
        if s.startswith("namespace "):
            ns = s.split()[1]
        if m := re.match(r"## (\d+)\. (.*)", s):
            chapter, title = int(m[1]), m[2]
        if m := re.match(r"### (\S+) · (.*)", s):
            title = m[2]
        if m := re.match(r"\[(?:Lesson|Print|Booklet) · p\. (\d+)\]", s):
            page = int(m[1])
        if m := re.match(r"(Theorem|Lemma|Example|Exercise) (\d+\.\d+)\. (.*)", s):
            label = m[1] + " " + m[2]
            if module == "Discrete":
                title = m[3]
        if m := re.match(r"^(?:theorem|lemma) ([\w']+)", s):
            name = ns + "." + m[1]
            pg = page + int(module == "Discrete" and label.startswith("Exercise"))
            if not chapter or not 1 <= pg <= pages or name in results:
                raise ValueError(f"Invalid record for {name}")
            if module == "CalculusPractice":
                label = "Workshop"
            results[name] = dict(line=line, chapter=chapter, page=pg, item=label, title=title)
    if len(results) != expected or {v["chapter"] for v in results.values()} != set(range(1, 16)):
        raise ValueError(f"Incomplete proof set in {module}: {len(results)}")
    if module != "CalculusPractice":
        labels = {v["item"] for v in results.values()}
        proofs = len(re.findall(r"^(?:Proof|Solution)\. ", text, re.M))
        if (len(labels) != expected or proofs != expected or
                sum(s.startswith("Exercise") for s in labels) != exercises):
            raise ValueError(f"Missing proof, label or solution in {module}")
    return results


def audit():
    all_results = {m: inventory(m) for m in VOLUMES}
    cmds = [f"import MathBooks.{m}" for m in VOLUMES]
    for results in all_results.values():
        for name in results:
            cmds.extend((f"#check @{name}", f"#print axioms {name}"))
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
                          input="\n".join(cmds) + "\n", capture_output=True, encoding="utf-8")
    if proc.returncode:
        raise RuntimeError(proc.stdout + proc.stderr)
    matches = dict(re.findall(
        r"^'([^']*(?:'\w+)*'?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        proc.stdout, re.M))
    for module, results in all_results.items():
        for name, result in results.items():
            deps = {a.strip() for a in matches[name].split(",") if a.strip()}
            if deps - ALLOWED:
                raise ValueError(f"Unexpected dependencies for {name}: {deps - ALLOWED}")
            result["axioms"] = sorted(deps)
        print(module, len(results), "proofs", Counter(v["item"].split()[0] for v in results.values()))
    return all_results


def illustrations(out, module):
    """Attach the same labeled diagrams to Verso, the web reader and EPUB."""
    folder = ROOT / "web/first-year" / module
    captions = json.loads((folder / "captions.json").read_text(encoding="utf-8"))
    path = out / "MathBooks" / module / "index.html"
    raw = re.sub(r"<!-- diagram:start -->.*?<!-- diagram:end -->", "",
                 path.read_text(encoding="utf-8"), flags=re.S)

    def attach(match):
        n = match[1]
        caption = escape(captions[n])
        name = f"{module}-{n}.svg"
        shutil.copyfile(folder / f"{n}.svg", out / "books" / name)
        # Calculus includes a typeset discussion of the figure in the manuscript.
        legend = f"<figcaption>Figure {n}. {caption}</figcaption>" if module == "Discrete" else ""
        return (match[0] + '<!-- diagram:start --><figure class="study-figure">'
                f'<img src="books/{name}" alt="{caption}">{legend}</figure><!-- diagram:end -->')

    html, count = re.subn(r"<h2\b[^>]*>(\d+)\. [^<]+</h2>", attach, raw)
    if count != len(captions) or count != 15:
        raise ValueError(f"{module} has {count} illustrations")
    path.write_text(html, encoding="utf-8")


def stage(out, reports):
    revs = {p["name"]: p["rev"] for p in json.loads(
        (ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
        if p["name"] in ("mathlib", "verso")}
    for module, results in reports.items():
        title, slug, *_ = VOLUMES[module]
        if module != "CalculusPractice":
            illustrations(out, module)
        dest = out / "verification" / module
        dest.mkdir(exist_ok=True, parents=True)
        pdf = out / "books" / f"{module}.pdf"
        shutil.copyfile(source(module), dest / f"{module}.lean")
        toolchain = (ROOT / "lean-toolchain").read_text().strip()
        meta = dict(toolchain=toolchain, revisions=revs, declarations=results,
                    sha256={source(module).name: digest(source(module)), pdf.name: digest(pdf)})
        (dest / "proofs.json").write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        page = [f"""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} · Proof index</title>
<style>body{{margin:3rem auto;padding:0 1.2rem;max-width:62rem;font:1rem/1.6 system-ui;color:#183346}}
a{{color:#006961;text-underline-offset:.2em}} h1,h2{{font-family:Georgia,serif;line-height:1.15}}
h2{{margin:2em 0 .4em}} article{{border-top:1px solid #c4d6d6;padding:.8em 0}}
code{{overflow-wrap:anywhere}} small{{display:block;color:#40586b}}</style>
<main><a href="../../read/{slug}/">Return to {title}</a>
<h1>{title} · Proof index</h1>
<p>{len(results)} named results checked with {toolchain}. The list reports transitive axiom dependencies
of the formal statements. Applications can require additional modeling steps.</p>
<p><a href="{module}.lean" download>Lean source</a> · <a href="proofs.json">Build data and checksums</a>
 · <a href="../../books/{module}.pdf">Print edition</a></p>"""]
        if module == "CalculusPractice":
            page.append('<p>These are the supplementary workshop proofs. '
                        '<a href="../Calculus/">All 73 exercise solutions are indexed in Calculus II.</a></p>')
        prev = 0
        for name, info in results.items():
            c = info["chapter"]
            if c != prev:
                page.append(f'<h2 id="chapter-{c}"><a href="../../read/{slug}/{c}/">Chapter {c}</a></h2>')
                prev = c
            url = f'https://github.com/AItoBit/math-books/blob/main/MathBooks/{module}.lean#L{info["line"]}'
            pg = info["page"]
            page.append(f'<article><b>{info["item"]}</b> · {escape(info["title"])} · '
                        f'<a href="../../books/{module}.pdf#page={pg}">p. {pg}</a><br>'
                        f'<a href="{url}"><code>{escape(name)}</code></a>'
                        f'<small>Axioms · {", ".join(info["axioms"]) or "none"}</small></article>')
        page.append('</main></html>')
        (dest / "index.html").write_text("\n".join(page), encoding="utf-8")


if __name__ == "__main__":
    audit()
