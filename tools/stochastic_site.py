"""Generate the Stochastic Processes proof index from the current Lean audit."""

from html import escape
import json
from pathlib import Path
import re
import shutil

import year4

MODULE = "StochasticProcesses"


ILLUSTRATIONS = {
    1: ("TailArea", "A fair coin pays"),
    3: ("RenewalEpochs", "Can a count skip"),
    4: ("MarkovRoutes", "From state zero move"),
    6: ("TossForecast", "Start at zero and add"),
    7: ("QueuePath", "Let the successive net inputs"),
    8: ("BridgeProfile", "Where is the bridge"),
    9: ("OrderedTails", "For a zero-one variable"),
    10: ("ParityTrials", "Here is a test of the independence"),
}


def illustrate(prose: str, chapter: int) -> str:
    if chapter not in ILLUSTRATIONS:
        return prose
    name, phrase = ILLUSTRATIONS[chapter]
    svg = (year4.SEMESTER / "figures" / (name + ".svg")).read_text(encoding="utf-8")
    caption = re.search(r"<title>(.*?)</title>", svg)[1]
    figure = f"<figure>{svg}<figcaption>{caption}</figcaption></figure>"
    # Keep the illustration beside its example, outside any folded proof.
    at = prose.find(phrase)
    where = prose.rfind("<p", 0, at) if at >= 0 else 0
    return prose[:max(0, where)] + figure + prose[max(0, where):]


def stage(out: Path, book: dict):
    target = out / "verification" / MODULE
    target.mkdir(parents=True, exist_ok=True)
    source = year4.source(MODULE)
    text = source.read_text(encoding="utf-8")
    proof_data = json.loads((out / "year4-axioms.json").read_text(encoding="utf-8"))[MODULE]
    start = "https://github.com/AItoBit/math-books/blob/main/MathBooks/"
    reader = "../../read/stochastic-processes/"
    rows = []
    names = []
    headings = list(year4.HEADER.finditer(text))
    if len(headings) != len(book["chapters"]):
        raise ValueError("Stochastic Processes reader and manuscript differ")
    for j, header in enumerate(headings):
        n = j + 1
        body = text[header.start():headings[n].start() if n < len(headings) else None]
        scope = re.search(r"^Scope\. (.*?)\n-/", body, re.S | re.M)
        if not scope:
            raise ValueError(f"No scope for chapter {n}")
        rows.append(f'<section id="chapter-{n}"><h2>{n}. {escape(header[2])}</h2>'
                    f'<nav><a href="{reader}{n}/">Read</a> · '
                    f'<a href="../../MathBooks/{MODULE}/?chapter={n}">Verso</a> · '
                    f'<a href="../../books/{MODULE}.pdf#page={book["pages"][j]}">PDF</a></nav>'
                    f'<p>{escape(scope[1])}</p>')
        # Preserve offsets while ignoring declarations mentioned in documentation.
        code = re.sub(r"/-.*?-/|--[^\n]*", lambda m: " " * len(m[0]), body, flags=re.S)
        for item in year4.DECL.finditer(code):
            kind, name = item.groups()
            deps = proof_data[name]
            if set(deps) - year4.ALLOWED:
                raise ValueError(f"Unexpected dependencies for {name}")
            line = text.count("\n", 0, header.start() + item.start()) + 1
            url = f"{start}{MODULE}.lean#L{line}"
            names.append(name)
            uses = ", ".join(deps) or "None"
            rows.append(f'<p class="entry" id="{name}"><a href="{url}"><code>'
                        f'{escape(name)}</code></a><br>{kind.title()} · Line {line} · '
                        f'Axioms: {escape(uses)}</p>')
        rows.append('</section>')
    if names != list(proof_data):
        raise ValueError("Stochastic Processes declaration order differs from Lean audit")
    shutil.copyfile(source, target / source.name)
    (target / "index.html").write_text(f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Stochastic Processes · Proof index</title>
<style>
:root {{color-scheme:light dark}} body {{font:1.04rem/1.6 system-ui;max-width:48rem;margin:auto;padding:2rem 6%}}
a {{color:light-dark(#006560,#87e6dd)}} h1,h2 {{font-family:Georgia,serif;line-height:1.2}}
section {{margin:3rem 0}} .entry {{padding:.65rem 0;border-top:1px solid #7898;margin:0;font-size:.92rem}}
code {{font-size:1rem;overflow-wrap:anywhere}} h2 {{margin-bottom:.5rem}}
</style></head><body><main>
<a href="{reader}">← Stochastic Processes</a>
<h1>Proof index</h1>
<p>Choose a name to open its declaration in the source. Each entry lists the transitive
axiom dependencies reported by Lean. Definitions give the objects used in the proofs.</p>
<nav><a href="{source.name}" download>Download the Lean module</a> ·
<a href="../../year4-axioms.json">Axiom report</a></nav>
<p>Use the project’s pinned toolchain and run <code>python tools/year4.py</code>
from the repository root to reproduce these checks.</p>
{''.join(rows)}</main></body></html>
""", encoding="utf-8")
    return target / "index.html"

