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
    sources = [source("Calculus"), *(workshop_source(stem) for stem, _, _ in WORKSHOPS.values())]
    return [mod for path in sources for mod in re.findall(
        r"^(?:public )?import (Mathlib[\w.]*)", path.read_text(encoding="utf-8"), re.M)]


def inventory(module):
    _, _, pages, expected, exercises = VOLUMES[module]
    text = source(module).read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", code):
        raise ValueError(f"Unexpected proof shortcut in {module}")
    if len(re.findall(r"^Hint\. ", text, re.M)) != exercises:
        raise ValueError(f"Check exercise hints in {module}")
    results = {}
    statement = 0
    ns, chapter, page, label, title = "", 0, 0, "", ""
    for line, s in enumerate(text.splitlines(), 1):
        if s.startswith("namespace "):
            ns = s.split()[1]
        if m := re.match(r"## (\d+)\. (.*)", s):
            chapter, title = int(m[1]), m[2]
        if m := re.match(r"### (\S+) · (.*)", s):
            title = m[2]
            if module == "CalculusPractice":
                statement = line
        if m := re.match(r"\[(?:Lesson|Print|Booklet) · p\. (\d+)\]", s):
            page = int(m[1])
        if m := re.match(r"(Theorem|Lemma|Example|Exercise) (\d+\.\d+)\. (.*)", s):
            if module != "CalculusPractice":
                statement = line
            label = m[1] + " " + m[2]
            if module == "Discrete":
                title = m[3]
        if m := re.match(r"^(?:theorem|lemma) ([\w']+)", s):
            name = ns + "." + m[1]
            pg = page + int(module == "Discrete" and label.startswith("Exercise"))
            if not chapter or not 0 < statement < line or not 1 <= pg <= pages or name in results:
                raise ValueError(f"Invalid record for {name}")
            if module == "CalculusPractice":
                label = "Workshop"
            results[name] = dict(statement=statement, line=line, chapter=chapter,
                                 page=pg, item=label, title=title)
            if module != "CalculusPractice":
                statement = 0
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


WORKSHOPS = {
    "LinearAlgebra": ("LinearMaps", 17, "How many solutions can five equations have?"),
    "Discrete": ("Sorter", 7, "Why do most flags come from unmarked items?"),
    "Calculus": ("ThirdToss", 13, "When does the first repeat occur?"),
}


def workshop_source(stem):
    return ROOT / "Year 1" / "workshops" / (stem + ".lean")


def check_workshops():
    """Compile the two standalone mathematical models and inspect their assumptions."""
    reports = {}
    for module, (stem, _, _) in WORKSHOPS.items():
        path = workshop_source(stem)
        manuscript = path.read_text(encoding="utf-8")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", manuscript, flags=re.S)
        if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", code):
            raise ValueError(f"Unexpected proof shortcut in {stem}")
        names = [f"Workshop.{stem}.{name}" for name in re.findall(r"^theorem (\w+)", code, re.M)]
        if len(set(names)) != (17 if module == "LinearAlgebra" else 4):
            raise ValueError(f"Check theorem count in {path}")
        cmds = "".join(f"\n#print axioms {name}" for name in names)
        proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, text=True,
                              input=manuscript + cmds + "\n", capture_output=True, encoding="utf-8")
        if proc.returncode:
            raise RuntimeError(proc.stdout + proc.stderr)
        evidence = dict(re.findall(
            r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            proc.stdout, re.M))
        deps = {n: sorted(a.strip() for a in evidence[n].split(",") if a.strip()) for n in names}
        if any(set(axioms) - ALLOWED for axioms in deps.values()):
            raise ValueError(f"Unexpected dependencies in {path}")
        reports[module] = dict(sha256=digest(path), declarations=deps)
        print(stem, len(names), "supplementary proofs")
    return reports


def workshop_page(dest, module, report):
    stem, chapter, title = WORKSHOPS[module]
    path = workshop_source(stem)
    if report["sha256"] != digest(path):
        raise ValueError(f"Recheck the workshop in {stem}")
    shutil.copyfile(path, dest / path.name)
    slug = "linear-algebra" if module == "LinearAlgebra" else VOLUMES[module][1]
    result = ['<!doctype html><html lang="en"><meta charset="utf-8">',
              '<meta name="viewport" content="width=device-width, initial-scale=1">',
              f'<title>{escape(title)}</title>',
              '<style>body{margin:3rem auto;padding:0 1rem;max-width:44rem;color:#173546;'
              'font:1.13rem/1.6 Georgia,serif}h1,h2{line-height:1.2}h2{margin-top:2em}'
              'a,summary{color:#006961}pre{font-size:.92rem;overflow:auto;background:#f3f6f7;'
              'padding:1rem}summary{cursor:pointer}small{overflow-wrap:anywhere}</style><main>',
              f'<a href="../../read/{slug}/{chapter}/">← Chapter {chapter}</a> · '
              f'<a href="./">Proof index</a> · <a href="{path.name}" download>Download Lean</a>']
    (dest / "workshop.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    parts = re.split(r"/-!(.*?)-/", path.read_text(encoding="utf-8"), flags=re.S)
    for i, part in enumerate(parts):
        if i % 2:
            for p in part.strip().split("\n\n"):
                tag = "h2" if p.startswith("### ") else "h1" if p.startswith("## ") else "p"
                if module == "LinearAlgebra" and tag == "h2":
                    part_number = int(p.split()[1].rstrip("."))
                    result.append(f'<h2 id="part-{part_number}">{escape(p.lstrip("# "))}</h2>')
                    figure = {1: 13, 2: 17, 12: 93}.get(part_number)
                    if figure:
                        file = ROOT / "Year 1/Semester 1/linear-algebra" / f"figure-{figure}.svg"
                        caption = re.search(r"<title>(.*?)</title>", file.read_text(encoding="utf-8"))[1]
                        shutil.copyfile(file, dest / file.name)
                        result.append(f'<figure><img style="width:100%" src="{file.name}" alt="{caption}">'
                                      f'<figcaption>{caption}</figcaption></figure>')
                elif p.startswith(("Hint.", "Solution.")):
                    prompt, rest = p.split(".", 1)
                    result.append(f'<details><summary>{prompt}</summary><p>{escape(rest)}</p></details>')
                else:
                    result.append(f'<{tag}>{escape(p.lstrip("# "))}</{tag}>')
        elif i and part.strip():
            code = part.split("\nend Workshop.")[0].strip()
            result.append('<details><summary>Inspect the Lean code</summary>'
                          f'<pre><code>{escape(code)}</code></pre></details>')
    result.append('<h2>Verification</h2><p>Each entry lists the axioms used by its proof.</p>')
    for name, axioms in report["declarations"].items():
        result.append(f'<p><small>{escape(name)} · {", ".join(axioms) or "No axioms"}</small></p>')
    result.append(f'<p><a href="../../read/{slug}/{chapter}/">Return to the chapter</a></p>')
    (dest / "workshop.html").write_text("\n".join(result + ["</main></html>"]), encoding="utf-8")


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
        _, chapter, title = WORKSHOPS[module]
        workshop = (f'<p><a href="verification/{module}/workshop.html">Probability workshop · '
                    f'{escape(title)}</a></p>') if int(n) == chapter else ""
        return (match[0] + '<!-- diagram:start --><figure class="study-figure">'
                f'<img src="books/{name}" alt="{caption}">{legend}</figure>{workshop}<!-- diagram:end -->')

    html, count = re.subn(r"<h2\b[^>]*>(\d+)\. [^<]+</h2>", attach, raw)
    if count != len(captions) or count != 15:
        raise ValueError(f"{module} has {count} illustrations")
    path.write_text(html, encoding="utf-8")


def stage(out, reports, workshops):
    revs = {p["name"]: p["rev"] for p in json.loads(
        (ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
        if p["name"] in ("mathlib", "verso")}
    linear = out / "verification" / "LinearAlgebra"
    linear.mkdir(exist_ok=True, parents=True)
    workshop_page(linear, "LinearAlgebra", workshops["LinearAlgebra"])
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
        if module in WORKSHOPS:
            meta["workshop"] = workshops[module]
            workshop_page(dest, module, workshops[module])
        (dest / "proofs.json").write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if module == "Discrete":
            # Preserve the report address introduced with the statistics volume.
            (dest / "verification.json").write_text(json.dumps(
                dict(toolchain=toolchain, sha256=meta["sha256"][source(module).name],
                     declarations={k: dict(v, kind=v["item"].split()[0], number=v["item"].split()[1])
                                   for k, v in results.items()}), indent=2, ensure_ascii=False) + "\n",
                encoding="utf-8")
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
        if module in WORKSHOPS:
            page.append(f'<p>Four further proofs · <a href="workshop.html">'
                        f'{escape(WORKSHOPS[module][2])}</a></p>')
        if module == "CalculusPractice":
            page.append('<p>These are the supplementary workshop proofs. '
                        '<a href="../Calculus/">All 73 exercise solutions are indexed in Calculus II.</a></p>')
        prev = 0
        for name, info in results.items():
            c = info["chapter"]
            if c != prev:
                page.append(f'<h2 id="chapter-{c}"><a href="../../read/{slug}/{c}/">Chapter {c}</a></h2>')
                prev = c
            url = f"https://github.com/AItoBit/math-books/blob/main/MathBooks/{module}.lean"
            pg = info["page"]
            page.append(f'<article><b><a href="{url}#L{info["statement"]}">{info["item"]}</a></b> · '
                        f'{escape(info["title"])} · '
                        f'<a href="../../books/{module}.pdf#page={pg}">p. {pg}</a><br>'
                        f'<a href="{url}#L{info["line"]}"><code>{escape(name)}</code></a>'
                        f'<small>Axioms · {", ".join(info["axioms"]) or "none"}</small></article>')
        page.append('</main></html>')
        (dest / "index.html").write_text("\n".join(page), encoding="utf-8")


if __name__ == "__main__":
    audit()
    check_workshops()
