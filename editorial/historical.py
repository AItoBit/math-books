"""Build the parallel reader, pdfLaTeX package and EPUB from one aligned text."""
from __future__ import annotations

import argparse
import hashlib
import html
import json
import os
import re
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

import check_proofs

ROOT = Path(__file__).resolve().parent
EDITION = ROOT / "historical/cantor1891"
TEMPLATES = ROOT / "templates"
OUTPUT = EDITION / "formats"
LANG = {"de": "Deutsch", "es": "Español", "en": "English"}
FORMULA = re.compile(r"\$\$.*?\$\$|\$[^$]+\$", re.S)
FILES = ["Cantor.pdf", "Cantor.epub", "index.html", "Cantor-pdfLaTeX.zip",
         "Cantor.bib", "deposit.json"]


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read(p):
    return json.loads(p.read_text(encoding="utf-8"))


def save(p, obj):
    p.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def validate(d, results):
    ids, counts = set(), Counter()
    if [*dict.fromkeys(b["page"] for b in d["blocks"])] != d["pages"]:
        raise ValueError("Folio coverage or order")
    for b in d["blocks"]:
        key = b["id"]
        counts[b["page"]] += 1
        if key in ids or key != f'C{b["page"]}.{counts[b["page"]]:02d}':
            raise ValueError("Missing or duplicate segment " + key)
        ids.add(key)
        for lang in LANG:
            s = b[lang]
            if not s.strip() or "$" in FORMULA.sub("", s):
                raise ValueError("Empty segment or unmatched dollar in " + key)
            if FORMULA.findall(s) != FORMULA.findall(b["de"]):
                raise ValueError("Formula drift in " + key + " " + lang)
    if sorted(b["page"] for b in d["commentary"]) != d["pages"]:
        raise ValueError("Commentary coverage")
    if not d["rights"] or not d["credits"] or not all(s["url"].startswith("https://") for s in d["sources"]):
        raise ValueError("Incomplete provenance")
    if [r[0] for r in results] != check_proofs.declarations(check_proofs.SOURCE.read_text(encoding="utf-8")):
        raise ValueError("Historical statements and Lean declarations disagree")
    known = set()
    for name, kind, page, deps, en, es in results:
        if set(deps) - known or page not in counts or not en or not es:
            raise ValueError("Invalid formal reference: " + name)
        known.add(name)
    return {"segments": len(ids), "folios": d["pages"],
            "formulas_per_language": sum(len(FORMULA.findall(b["de"])) for b in d["blocks"]),
            "declarations": len(known)}


def tex(s):
    """Preserve shared math verbatim. Quote special characters only in prose."""
    chars = {"&": r"\&", "%": r"\%", "#": r"\#", "_": r"\_", "{": r"\{", "}": r"\}",
             "\\": r"\textbackslash{}", "…": r"\ldots{}", "’": "'", "„": ",,", "“": "''"}
    parts = []
    for piece in re.split("(" + FORMULA.pattern + ")", s, flags=re.S):
        if piece.startswith("$$"):
            parts.append("\\[" + piece[2:-2] + "\\]")
        elif piece.startswith("$"):
            parts.append(piece)
        else:
            parts.append("".join(chars.get(c, c) for c in piece))
    return "".join(parts)


def make_tex(d, results):
    t = []
    for lang, label in LANG.items():
        start = rf"\sectionstart{{{lang}75}}{{{label}}}{{{tex(d['title'][lang])}}}"
        t.append(start + "\n" + tex(d["byline"] if lang == "de" else "Georg Cantor"))
        for page in d["pages"]:
            if page != d["pages"][0]:
                t.append(rf"\hypertarget{{{lang}{page}}}{{}}")
            t.append(rf"\folio{{{page}}}")
            for b in d["blocks"]:
                if b["page"] == page:
                    t.append(tex(b[lang]))
    t.append(r"\sectionstart{guide}{Reading notes}{Comentario matemático / Mathematical notes}")
    for b in d["commentary"]:
        p = b["page"]
        t.append(rf"\hypertarget{{note{p}}}{{}}\eyebrow{{\hyperlink{{es{p}}}{{ES}} \quad "
                 rf"\hyperlink{{de{p}}}{{DE}} \quad \hyperlink{{en{p}}}{{EN}} \qquad {p}}}")
        t.extend([tex(b["es"]), tex(b["en"])])
    t.append(r"\sectionstart{gloss}{Glossary}{De las palabras a las fórmulas}")
    t.append(r"""{\small\renewcommand{\arraystretch}{1.3}
\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}lll@{}}
\toprule Deutsch & Español & English \\ \midrule""")
    for g in d["glossary"]:
        t.append(" & ".join(tex(g[k]) for k in ("de", "es", "en")) + r" \\")
    t.append(r"\bottomrule\end{tabular*}}\par\medskip\eyebrow{Criterios de edición / Editorial practice}")
    for g in d["editorial"]:
        t.extend([tex(g["es"]), tex(g["en"])])
    t.append(r"\sectionstart{formal}{Lean 4}{El argumento formal / A formal reading}")
    t.append(r"Las referencias remiten a \texttt{Diagonal.lean}. Las notas históricas de la página 78 quedan fuera de la formalización.")
    t.append(r"Names refer to \texttt{Diagonal.lean}. The historical remarks on page 78 lie outside this formalization.")
    for i, (name, kind, p, deps, en, es) in enumerate(results):
        if i == 5:
            t.append(r"\clearpage\heading{Indicadores / Indicators}")
        t.append(rf"\textcolor{{sea}}{{\texttt{{\bfseries {name}}}}}\quad \hyperlink{{de{p}}}{{p.\,{p}}}\nopagebreak")
        t.extend([tex(es), tex(en)])
    t.append(r"\sectionstart{sources}{Sources}{Fuentes y créditos / Sources and credits}")
    t.append(tex(d["author"] + ". " + d["title"]["de"] + ". " + d["journal"] + ", vol. 1, pp. 75–78. " + d["imprint"] + ". " + d["date_note"]))
    for b in d["sources"]:
        t.append(rf"\href{{{b['url']}}}{{\textbf{{{tex(b['label'])}}}}}. " + tex(b["note"]))
    t += [tex(d["rights"]), tex(d["credits"])]
    return (TEMPLATES / "cantor.tex").read_text(encoding="utf-8").replace("%CONTENT%", "\n\n".join(t))


def pandoc(md, *opts):
    p = subprocess.run(["pandoc", "--from=markdown-raw_html-raw_tex-smart", "--fail-if-warnings",
                        "--wrap=none", "--mathml", *opts], input=md, encoding="utf-8",
                       stdout=subprocess.PIPE, check=True)
    return p.stdout


def make_html(d, results):
    esc = html.escape
    template = (TEMPLATES / "parallel.html").read_text(encoding="utf-8")
    html_blocks = {}
    for lang in LANG:
        joined = "\n\n---\n\n".join(b[lang] for b in d["blocks"])
        segments = re.split(r"<hr\s*/?>", pandoc(joined, "-t", "html5"))
        html_blocks[lang] = dict(zip([b["id"] for b in d["blocks"]], segments, strict=True))
    def pair(de, es, en, key=""):
        anchor = f' id="{key}"' if key else ""
        return (f'<div class="pair"{anchor}><div lang="de">{de}</div>'
                f'<div class="reading" lang="es">{es}</div><div class="reading" lang="en">{en}</div></div>')
    rows = [pair(*[f'<h3>{esc(d["title"][k])}</h3>' for k in ("de", "es", "en")])]
    for p in d["pages"]:
        rows.append(f'<section id="p{p}"><h2><a href="#p{p}">{p}</a> &nbsp; <a class="small" href="#note{p}">Comentario / Notes ↓</a></h2>')
        for b in d["blocks"]:
            if b["page"] != p:
                continue
            key = b["id"]
            if b["de"].startswith("$$"):
                rows.append(f'<div id="{key}">{html_blocks["de"][key]}</div>')
            else:
                rows.append(pair(*(html_blocks[k][key] for k in ("de", "es", "en")), key))
        rows.append("</section>")
    rows.append('<section id="notes"><h2>Comentario · Notes</h2>')
    for b in d["commentary"]:
        p = b["page"]
        rows.append(pair(f'<a href="#p{p}">↑ {p}</a>', esc(b["es"]), esc(b["en"]), f"note{p}"))
    rows.append('<h3>Glosario · Glossary</h3><table><tr><th>Deutsch</th><th>Español</th><th>English</th></tr>')
    rows += ['<tr>' + ''.join('<td>' + esc(g[k]) + '</td>' for k in ('de','es','en')) + '</tr>' for g in d['glossary']]
    rows.append('</table></section><section id="proofs"><h2>Lean 4</h2>')
    src = check_proofs.SOURCE.read_text(encoding="utf-8")
    for name, kind, page, deps, en, es in results:
        rows.append(f'<div id="{name}">' + pair(f'<a href="#p{page}">{name} · {page}</a>', esc(es), esc(en)) + '</div>')
    rows.append('<details><summary>Diagonal.lean</summary><pre>' + esc(src) + '</pre></details></section>')
    rows.append('<h2>Edición · Edition</h2>')
    rows += [pair(str(i),esc(b["es"]),esc(b["en"])) for i,b in enumerate(d["editorial"],1)]
    refs = [f'<p><a href="{esc(x["url"])}">{esc(x["label"])}</a> · {esc(x["note"])}</p>' for x in d["sources"]]
    refs += ['<p>' + esc(d[k]) + '</p>' for k in ["date_note", "credits", "rights"]]
    return (template.replace("__ES__", esc(d["abstract"]["es"])).replace("__EN__", esc(d["abstract"]["en"]))
            .replace("__BODY__", "\n".join(rows)).replace("__SOURCES__", "\n".join(refs)))


def make_epub(d, results, path):
    md = ['# La fila ausente', d['abstract']['es'], d['abstract']['en'], d['date_note'], d['credits']]
    for k, lang in LANG.items():
        md += ["# " + d["title"][k], d["byline"] if k == "de" else d["author"]]
        for p in d["pages"]:
            md += [f"## {lang} · {p}"]
            md.extend(b[k] for b in d["blocks"] if b["page"] == p)
    md.append("# Notas / Notes")
    for b in d["commentary"]:
        md.extend([f"## {b['page']}", b["es"], b["en"]])
    md.append("# Glosario / Glossary")
    for g in d["glossary"]:
        md.append(f'**{g["de"]}** · {g["es"]} · {g["en"]}')
    for b in d["editorial"]:
        md.extend([b["es"], b["en"]])
    md.append("# Lean 4")
    for name, _, p, _, en, es in results:
        md.extend([f"## {name} · {p}", es, en])
    md.extend(["~~~lean\n" + check_proofs.SOURCE.read_text(encoding="utf-8") + "\n~~~",
               "# Fuentes / Sources", d["rights"]])
    md += [f'[{s["label"]}]({s["url"]}) · {s["note"]}' for s in d["sources"]]
    pandoc("\n\n".join(md), "-t", "epub3", "--toc", "-M", "title=La fila ausente · The missing row",
           "-M", "author=Georg Cantor", "-M", "lang=es", "-M", "identifier=urn:aitobit:cantor1891",
           "-o", str(path))


def fingerprint():
    files = [EDITION / "edition.json", EDITION / "results.json", check_proofs.SOURCE,
             TEMPLATES / "cantor.tex", TEMPLATES / "parallel.html", Path(__file__).resolve()]
    return {str(f.relative_to(ROOT)):digest(f) for f in files}


def build(dest):
    os.environ.setdefault("SOURCE_DATE_EPOCH", "1798416000")
    d, records = read(EDITION / "edition.json"), read(EDITION / "results.json")
    report = validate(d, records)
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        (work / "main.tex").write_text(make_tex(d, records), encoding="utf-8")
        for i in range(2):
            p = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "main.tex"],
                               cwd=work, capture_output=True, encoding="utf-8", errors="replace")
            if p.returncode:
                raise RuntimeError(p.stdout[-2000:])
        log = (work / "main.log").read_text(errors="replace")
        if re.search(r"Overfull \\[hv]box|Missing character|undefined references|destination with the same|referenced but does not exist", log):
            raise ValueError("\n".join(l for l in log.splitlines() if "Overfull" in l or "Warning" in l or "Missing" in l))
        report["pages"] = int(re.search(r"Output written on main.pdf \((\d+) pages", log)[1])
        shutil.copyfile(work / "main.pdf", dest / "Cantor.pdf")
        with ZipFile(dest / "Cantor-pdfLaTeX.zip", "w") as z:
            for name, file in [("main.tex", work / "main.tex"), ("anc/Diagonal.lean", check_proofs.SOURCE)]:
                z.writestr(ZipInfo(name), file.read_bytes(), compress_type=ZIP_DEFLATED)
    (dest / "index.html").write_text(make_html(d, records), encoding="utf-8")
    make_epub(d, records, dest / "Cantor.epub")
    (dest / "Cantor.bib").write_text("@article{Cantor1891,\n  author = {Cantor, Georg},\n  title = {" +
        d["title"]["de"] + "},\n  journal = {" + d["journal"] + "},\n  volume = {1},\n  year = {1892},\n"
        "  pages = {75--78},\n  note = {Halle meeting, 1891},\n  url = {" + d["sources"][0]["url"] +
        "}\n}\n", encoding="utf-8")
    save(dest / "deposit.json", dict(status="Draft for contributor review", category="math.HO",
         historical_author=d["author"], title=d["title"]["de"] + " · German text with English and Spanish AI translations and a Lean 4 companion",
         abstract=d["abstract"]["en"] + " Parallel folio references link the three readings. A glossary, critical notes and a Lean 4 treatment distinguish the original argument from its modern extensions.",
         sources=d["sources"], AI_disclosure=d["credits"], contributors=[], distribution_license=None,
         source="Cantor-pdfLaTeX.zip", review_before_deposit=["Check the proofs, translations and attribution",
         "Confirm contributors, reuse rights and distribution license", "Sign in with the submitting contributor's ORCID"],
         guidance="https://hexagonmath.org/about"))
    report["inputs"] = fingerprint()
    report["outputs"] = {name:digest(dest / name) for name in FILES}
    save(dest / "audit.json", report)
    print(f"Historical reader: {report['pages']} pages, {report['segments']} aligned segments, "
          f"{report['formulas_per_language']} formulas in each language.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, default=OUTPUT)
    build(cli.parse_args().out)
