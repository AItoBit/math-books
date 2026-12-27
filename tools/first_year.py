"""Index the statistics and discrete mathematics results in the live Verso courses."""
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
# Number of main chapters, mathematical results and solved exercises.
BOOKS = {"Statistics": (17, 265, 142), "Discrete": (15, 385, 188)}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def source(module):
    return ROOT / "MathBooks" / (module + ".lean")


def dependencies():
    return re.findall(r"^import (Mathlib[\w.]*)", source("Statistics").read_text(encoding="utf-8"), re.M)


def inspect(module):
    """Match the English statement, solution and theorem before invoking Lean."""
    text = source(module).read_text(encoding="utf-8")
    stripped = re.sub(r"/-!.*?-/", lambda m: "\n" * m[0].count("\n"), text, flags=re.S)
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|example|lemma|opaque)\b", stripped):
        raise ValueError(f"{module} has an unindexed declaration or a proof gap")
    rows = {}
    headings = {}
    namespace = []
    pending = None
    chapter = 0
    lines = text.splitlines()
    for line, raw in enumerate(lines, 1):
        if h := re.match(r"^## (\d+)\. (.*)", raw):
            chapter = int(h[1])
            headings[chapter] = h[2]
        if h := re.match(r"^(Theorem|Lemma|Exercise|Example) ([A-Z0-9.]+)\. (.+)$", raw):
            if pending:
                raise ValueError(f"Unmatched statement at {line} in {module}")
            pending = dict(chapter=chapter, kind=h[1], number=h[2], title=h[3], statement=line)
        if raw.startswith("namespace "):
            namespace.append(raw.split()[1])
        if raw.startswith("end "):
            assert namespace.pop() == raw.split()[1]
        if h := re.match(r"^theorem ([\w']+)", raw):
            name = ".".join(namespace + [h[1]])
            if not pending or name in rows or not chapter:
                raise ValueError(f"Unexpected declaration {name}")
            key = "Proof" if pending["kind"] in {"Theorem", "Lemma"} else "Solution"
            if not any(s.startswith(key + ". ") for s in lines[pending["statement"]:line-1]):
                raise ValueError(f"Missing English {key} for {name}")
            rows[name] = dict(pending, line=line)
            pending = None
    chapters, results, exercises = BOOKS[module]
    if pending or namespace or list(headings) != list(range(1, chapters+1)):
        raise ValueError(f"Invalid chapters or proof boundaries in {module}")
    if len(rows) != results or sum(r["kind"] == "Exercise" for r in rows.values()) != exercises:
        raise ValueError(f"Incorrect result count in {module}")
    return headings, rows


def verify(module, rows):
    commands = [f"import MathBooks.{module}"]
    for name in rows:
        commands.extend([f"#check @{name}", f"#print axioms {name}"])
    run = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input="\n".join(commands)+"\n",
                         text=True, encoding="utf-8", capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    evidence = dict(re.findall(
        r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", run.stdout, re.M))
    for name, row in rows.items():
        deps = {a.strip() for a in evidence[name].split(",") if a.strip()}
        if deps - ALLOWED:
            raise ValueError(f"Unexpected dependencies for {name}: {deps}")
        row["axioms"] = sorted(deps)
    print(f"MathBooks.{module}: {len(rows)} named proofs checked", flush=True)


def publish(out):
    version = (ROOT / "lean-toolchain").read_text().strip()
    for module in BOOKS:
        headings, rows = inspect(module)
        verify(module, rows)
        dest = out / "verification" / module
        dest.mkdir(exist_ok=True, parents=True)
        manuscript = source(module).read_bytes()
        (dest / f"{module}.lean").write_bytes(manuscript)
        report = dict(toolchain=version, sha256=sha256(manuscript).hexdigest(), declarations=rows)
        (dest / "verification.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
        url = f"https://github.com/AItoBit/math-books/blob/main/MathBooks/{module}.lean"
        title = "Discrete Mathematics" if module == "Discrete" else "Statistics"
        reader = f"../../read/{module.lower()}/"
        page = ['<!doctype html><html lang="en"><meta charset="utf-8">',
                '<meta name="viewport" content="width=device-width,initial-scale=1">',
                f'<title>{title} · Proof index</title><link rel="stylesheet" href="../../books.css">',
                f'<main class="proof-index"><a href="{reader}">← {title}</a><h1>Proof index</h1>',
                f'<p>{len(rows)} named proofs · {BOOKS[module][2]} exercises · {escape(version)}</p>',
                '<p>The build checks each Lean declaration and inspects its transitive axiom dependencies. '
                'Follow the first link for the English claim and the second for the exact proposition. '
                'A proof of a numerical identity leaves the model assumptions to the reader.</p>',
                f'<p><a href="{module}.lean" download>Download the complete Lean source</a> · '
                '<a href="verification.json">Checksums and dependencies</a></p>',
                f'<pre>lake build MathBooks.Discrete MathBooks.Statistics\npython3 tools/first_year.py</pre>']
        for n, label in headings.items():
            page.append(f'<h2 id="chapter-{n}"><a href="{reader}{n}/">{n}. {escape(label)}</a></h2><dl>')
            for name, row in rows.items():
                if row["chapter"] != n:
                    continue
                page.append(f'<dt><a href="{url}#L{row["statement"]}">{row["kind"]} {row["number"]} · '
                            f'{escape(row["title"])}</a></dt><dd><a href="{url}#L{row["line"]}">'
                            f'<code>{escape(name)}</code></a> · {", ".join(row["axioms"]) or "No axioms"}</dd>')
            page.append("</dl>")
        (dest / "index.html").write_text("\n".join(page+["</main></html>"]), encoding="utf-8")


if __name__ == "__main__":
    for module in BOOKS:
        verify(module, inspect(module)[1])
