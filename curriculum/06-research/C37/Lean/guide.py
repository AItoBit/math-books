"""Build the offline statement and proof comparison from the audited source."""
from pathlib import Path
from html import escape as h
import re
import json
from companion import here, book, require, sync

front = """<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Proof guide · Reinforcement Learning</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f9f8f3;color:#132e41;font:17px/1.58 Georgia,serif}
header{background:#0c2939;color:#fffaf0;padding:36px 0 30px;border-bottom:4px solid #f4b476}
main,header div,footer{max-width:1040px;margin:auto;padding:0 5vw}
h1{font-size:clamp(2rem,5vw,3.1rem);line-height:1.1;margin:12px 0}
header a,header small{color:#b4e7de}small,nav,label,aside,footer,output,span,summary b,h3{font:600 .83rem/1.45 system-ui,sans-serif}
small,h3{text-transform:uppercase;letter-spacing:.09em}nav{margin-top:18px;display:flex;flex-wrap:wrap;gap:1.25rem}a{color:#00695f;text-underline-offset:3px}
header p{margin:8px 0;color:#eaf5f3}form{display:flex;flex-wrap:wrap;gap:1rem;align-items:end;margin:2rem 0 1rem}
label{flex:1 1 145px}label:first-child{flex:2 1 220px}input,select,button{display:block;width:100%;font:1rem system-ui;color:#132e41;border:1px solid #65838a;border-radius:4px;background:white;min-height:44px;margin-top:6px;padding:.6rem}
button{width:auto;background:#00695f;color:white;cursor:pointer}h2{border-bottom:2px solid #00695f;padding:0 0 .55rem;margin-top:2.2rem;font-size:1.35rem}output{color:#00695f}
details{border-bottom:1px solid #ced9d7;padding:.2rem 0;scroll-margin-top:1rem}
details[open]{background:white;padding:0 1rem 1rem;border-left:3px solid #00695f}
summary{cursor:pointer;line-height:1.4;padding:1rem 0;overflow-wrap:anywhere}summary b{color:#9a401d;margin-right:.8rem}
summary span{display:block;color:#405a6d;overflow-wrap:anywhere;margin:.3rem 1rem 0;font-weight:400}
summary::marker{color:#00695f}aside{padding:.85rem 1rem;background:#eaf5f3;color:#154949;font-weight:450}
h3{color:#00695f;font-size:.75rem}pre{padding:1rem;background:#102e3e;color:#eaf5f3;overflow:auto;font:14px/1.55 Consolas,monospace}
footer{margin:3rem auto 5rem}button:focus-visible,summary:focus-visible,a:focus-visible{outline:3px solid #de9443}
@media(max-width:550px){form{gap:.5rem}label{flex-basis:100%}h2{font-size:1.2rem}pre{font-size:12px}}
</style>
<header id="top"><div><small>C37 &nbsp; / &nbsp; Research mathematics &nbsp; / &nbsp; Lean 4.36</small>
<h1>Reinforcement Learning</h1>
<p>Compare the argument on the page with the theorem Lean checks.</p>
<nav><a href="../C37.pdf">400-page PDF</a><a href="../C37.epub">EPUB</a><a href="../C37.html">Read offline</a>
<a href="../C37.lean">Verso source</a><a href="README.md">Reproduce the checks</a></nav></div></header>
<main><form id="filters"><label>Search proofs<input id="query" type="search" placeholder="Try 8.2, occupancy or offMinimax"></label>
<label>Section<select id="part"><option value="">All sections</option><option value="1">1–15 · Planning</option>
<option value="2">16–30 · Policies</option><option value="3">31–45 · Learning</option>
<option value="4">46–65 · Deployment</option><option value="5">Companions</option></select></label>
<label>Show<select id="kind"><option value="">All proofs</option><option value="E">Solved exercises</option>
<option value="R">Other numbered results</option><option value="S">Supplemental results</option></select></label>
<button type="reset">Reset</button></form>
<output id="count" aria-live="polite">328 proofs</output>
"""
end = r"""</main>
<footer><a href="#top">Return to search</a> · <a href="../axioms.txt">Book dependencies</a> ·
<a href="seminar-axioms.txt">Companion dependencies</a><p>The checks cover the specified rational models.
The experiments run separately. Research questions and external papers are outside the formal claims.</p></footer>
<script>
const find = x => document.getElementById(x), form = find("filters");
const entries = Array.from(document.querySelectorAll("details"), d => [d,d.textContent.toLowerCase()]);
function refresh(){
  const words = find("query").value.toLowerCase().trim().split(/\s+/), kind = find("kind").value, part = find("part").value;
  let visible = 0;
  for(const [d,key] of entries){
    d.hidden = (kind && d.dataset.kind!==kind) || (part && d.parentElement.dataset.part!==part) || !words.every(w=>/^\d+\.\d+$/.test(w) ? d.id===('item-'+w) : key.includes(w));
    if(!d.hidden) visible++;
  }
  document.querySelectorAll("main section").forEach(s=>s.hidden=!s.querySelector("details:not([hidden])"));
  find("count").textContent=visible ? visible + (visible===1?" proof":" proofs") : "No matches. Try another term or reset the filters.";
}
function focusResult(){
  const el=find(location.hash.slice(1));
  if(el && el.tagName==="DETAILS"){el.open=true;el.scrollIntoView();}
}
form.addEventListener("input",refresh);form.addEventListener("submit",e=>e.preventDefault());
form.addEventListener("reset",()=>{for(const [d] of entries)d.open=false;setTimeout(refresh,0)});
window.addEventListener("hashchange",focusResult);refresh();focusResult();
</script></html>
"""


def excerpt(lines, offset, name):
    code = [lines[offset]]
    require(code[0].startswith("theorem " + name), name)
    for line in lines[offset+1:]:
        if line and not line.startswith(" "):
            break
        code.append(line)
    return h("\n".join(code).rstrip())


def render(rows, companions):
    src = (book/"C37.lean").read_text(encoding="utf-8").splitlines()
    data = (here/"scope.tsv").read_text(encoding="utf-8").splitlines()
    info = json.loads((book/"edition.json").read_text(encoding="utf-8"))
    starts = list(info["starts"].items())
    require(len(rows) == len(data) == 260, "Scope row count changed")
    body = [front]
    for i, (r,line) in enumerate(zip(rows,data)):
        n, short, page, note = line.split("\t")
        require(n == r["result"] and "C37."+short == r["declaration"] and note, n)
        ch = int(n.split(".")[0])
        require(starts[ch][1] <= int(page) < starts[ch+1][1], "Page mismatch " + n)
        if i % 4 == 0:
            if i:
                body.append("</section>")
            part = 1 + sum(ch >= k for k in [16,31,46])
            body.append(f'<section data-part="{part}"><h2>{h(starts[ch][0])}</h2>')
        label = r["kind"]
        kind = "E" if label == "Exercise" else "R"
        argument = src[r["argument_line"]-1].split("** ",1)[1]
        decl = excerpt(src, r["theorem_line"]-1, short)
        deps = ", ".join(r["axioms"]) or "None"
        body.append(f"""<details id="item-{n}" data-kind="{kind}"><summary><b>{label} {n}</b>{h(r['title'])}
<span>C37.{short} &nbsp; · &nbsp; p. {page}</span></summary>
<p>{h(r['statement'])}</p><aside>{h(note)}</aside>
<h3>{'Solution' if kind=='E' else 'Proof'}</h3><p>{h(argument)}</p>
<h3>Lean 4</h3><pre>{decl}</pre>
<aside>Dependencies &nbsp; {h(deps)}</aside>
<nav><a href="../C37.pdf#page={page}">PDF p. {page}</a><a href="../C37.html#part{ch}">Chapter {ch}</a>
<a href="../C37.lean#L{r['theorem_line']}">Source line {r['theorem_line']}</a><a href="#item-{n}">Permalink</a></nav></details>""")
    titles = {"Readings":"Recovering a finite transition law", "Paths":"Trajectories and replay",
              "Coins":"A finite menu of deployment probabilities", "Census":"The exact interval census"}
    order = []
    for mod,title in titles.items():
        path = "Seminar/" + mod
        code = (here/(path+".lean")).read_text(encoding="utf-8").splitlines()
        body.append(f'</section><section data-part="5"><h2>{title}</h2><a href="{path}.md">Worked explanation</a>')
        for index,line in enumerate(code):
            if not line.startswith("theorem "):
                continue
            short = line.split()[1]
            name = f"C37.{mod}.{short}"
            order.append(name)
            body.append(f"""<details data-kind="S" id="{mod}-{short}"><summary><b>Companion</b>{name}</summary>
<pre>{excerpt(code,index,short)}</pre><nav><a href="{path}.lean#L{index+1}">Source line {index+1}</a>
<a href="#{mod}-{short}">Permalink</a></nav></details>""")
    require(order == companions, "Guide differs from companion audit")
    body.extend(["</section>",end])
    sync(here/"Guide.html", "\n".join(body))
