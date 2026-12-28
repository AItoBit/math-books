"""Stage the same Discrete Mathematics source for browser reading, EPUB and Verso."""
from html import escape, unescape
import json
import re
import shutil
from check_discrete import FILE
from discrete_book import DIR, SOURCE, stream, chapter_file, REPORT, MAP, TABLES, figure_id
from reader_text import _listing
from discrete_figures import PREREQUISITES


def table(lesson, *, verso=False):
    data = TABLES[lesson]
    title = f'Figure {lesson}. {escape(data["caption"])}'
    file = f"figure-{lesson}.svg"
    if (DIR/file).exists():
        caption = "" if verso else f"<figcaption>{title}</figcaption>"
        return (f'<figure class="study-figure"><img src="books/discrete-{file}" alt="{title}"/>'
                f'{caption}</figure>')
    caption = "" if verso else f"<caption>{title}</caption>"
    rows = []
    for i, row in enumerate(data["cells"]):
        cells = []
        for j, text in enumerate(row):
            tag = "th" if i==0 or j==0 else "td"
            scope = ' scope="col"' if i==0 else (' scope="row"' if j==0 else '')
            cells.append(f'<{tag}{scope}>{escape(text)}</{tag}>')
        rows.append("<tr>"+"".join(cells)+"</tr>")
    return (f'<div class="discrete-table" role="region" aria-label="{title}" tabindex="0">'
            f'<table>{caption}<thead>{rows[0]}</thead><tbody>'
            + "".join(rows[1:]) + "</tbody></table></div>")


def reader_sections(folder):
    meta = json.loads(MAP.read_text(encoding="utf-8"))
    sections = [[] for _ in range(1+len(meta["chapters"]))]
    captions = json.loads((SOURCE.parents[1] / "web/first-year/Discrete/captions.json").read_text(encoding="utf-8"))
    for number, caption in captions.items():
        caption = escape(caption)
        sections[int(number)].append(f'<figure class="study-figure"><img src="books/Discrete-{number}.svg" '
                                     f'alt="{caption}"/><figcaption>{caption}</figcaption></figure>')
    sections[7].append('<p><a href="verification/Discrete/workshop.html">Probability workshop · '
                       'Where do the flags come from?</a></p>')
    for tag, title, prior in PREREQUISITES:
        chapter = int(prior.split(".")[0])
        sections[15].append(f'<p class="note"><a href="read/discrete/15/#lesson-{tag}">{tag} · {title}</a>'
                            f' · <a href="read/discrete/{chapter}/#lesson-{prior}">Review §{prior}</a></p>')
    for k,p,n,lesson,name in stream():
        out = sections[n]
        t = escape(p)
        if k=="chapter":
            continue
        if k in {"guide","verify","lesson"}:
            if k=="lesson":
                pg=meta["lessons"][lesson]
                out.append(f'<h2 id="lesson-{lesson}">{t}</h2><p class="note">'
                           f'<a href="books/Discrete.pdf#page={pg}">Print p. {pg}</a> · '
                           f'<a href="verification/Discrete/#lesson-{lesson}">Check this lesson</a></p>')
            else:
                out.append(f"<h2>{t}</h2>")
        elif k=="table":
            out.append(table(figure_id(p)))
        elif k=="code":
            out.append(_listing(p))
            if name:
                pg=meta["declarations"][name]
                out.append(f'<p class="note"><a href="verification/Discrete/#{name}">Check {name.split(".")[-1]}</a>'
                           f' · <a href="books/Discrete.pdf#page={pg}">Proof in print, p. {pg}</a></p>')
        elif k in {"result","exercise","workshop"}:
            role=k if k!="result" else p.split()[0].strip(".").lower()
            anchor = ""
            if k=="exercise":
                number = p.split()[1]
                anchor = f' id="exercise-{number}"'
            out.append(f'<p class="{role}"{anchor}><strong>{t}</strong></p>')
        elif k in {"argument","hint","answer"}:
            label, body=t.split(". ",1)
            role={"answer":"solution","hint":"hint","argument":"proof"}[k]
            if k=="answer":
                pg=meta["answers"][number]
                body += f' <a href="books/Discrete.pdf#page={pg}">Solution in print, p. {pg}</a>'
            out.append(f'<details class="{role}"><summary>{label}</summary><p>{body}</p></details>')
        else:
            out.append(f'<p class="{k}">{t}</p>')
    for i in range(1,len(sections)):
        target = folder / str(i) / "Chapter.lean"
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_text(chapter_file(i),encoding="utf-8")
    return ["\n".join(items) for items in sections]


def stage(out, report):
    dest = out / "verification/Discrete"
    dest.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(SOURCE,dest/"Discrete.lean")
    shutil.copyfile(REPORT,dest/"verification.json")
    shutil.copyfile(FILE,dest/"Discrete.zip")
    index = ['<!doctype html><html lang="en"><meta charset="utf-8">',
             '<meta name="viewport" content="width=device-width,initial-scale=1">',
             '<title>Proof index · Discrete Mathematics</title><link rel="stylesheet" href="../../books.css">',
             '<main class="proof-index"><a href="../../read/discrete/">← Discrete Mathematics</a>',
             '<h1>Proof index</h1>',
             '<p>Fourth edition · Every numbered exercise, theorem, lemma and worked example has an English '
             'argument and a named proof. Select the name for Lean or the title for the corresponding text. '
             'For example, <a href="#MathBooks.Discrete.S13_1.exactScan">exactScan</a> proves both directions '
             'of recognition for every word. A test on a few inputs would establish less.</p>',
             '<p><a href="workshop.html">Additional proof workshop on conditional probability</a></p>',
             f'<p>{report["lessons"]} lessons · {report["exercises"]} exercises · '
             f'{len(report["declarations"])} checked declarations · {escape(report["toolchain"])}</p>',
             '<p><a href="Discrete.zip">Complete Lean project</a> · '
             '<a href="Discrete.lean">Source</a> · <a href="verification.json">Axiom report and checksums</a> · '
             '<a href="../../books/Discrete.pdf">PDF</a> · <a href="../../read/discrete/Discrete.epub">EPUB</a></p>',
             '<p>Extract the project, open the Discrete folder and run</p>',
             '<pre>lake build\nlake env lean Audit.lean\nlake env leanchecker -v Discrete</pre>',
             '<p>The standalone project imports Std. Each row links to a source line and the start of the '
             'printed proof. The listed dependencies are the axioms reported by Lean. The kernel checks '
             'the precise statements under their hypotheses. Modeling choices need separate justification.</p>']
    src="https://github.com/AItoBit/math-books/blob/main/MathBooks/Discrete.lean"
    ch = {i:p for k,p,i,_,_ in stream() if k=="chapter"}
    lessons = {s:p for k,p,_,s,_ in stream() if k=="lesson"}
    index.append("<ol>"+"".join(f'<li><a href="#chapter-{i}">{escape(t)}</a></li>' for i,t in ch.items())+"</ol>")
    current = ""
    last = 0
    for name,row in report["declarations"].items():
        n,lesson,pg=row["chapter"],row["lesson"],row["page"]
        if lesson!=current:
            if current:
                index.append("</dl>")
            if last!=n:
                index.append(f'<h2 id="chapter-{n}">{n}. {escape(ch[n])}</h2>')
                last=n
            index.append(f'<h3 id="lesson-{lesson}"><a href="../../read/discrete/{n}/#lesson-{lesson}">'
                         f'{escape(lessons[lesson])}</a></h3><dl>')
            current=lesson
        index.append(f'<dt id="{name}"><a href="{src}#L{row["line"]}"><code>{escape(name)}</code></a></dt>'
                     f'<dd><a href="{src}#L{row["statement"]}">{row["role"]} · {escape(row["title"])}</a> · <a href="../../books/Discrete.pdf#page={pg}">p. {pg}</a>'
                     f' · {", ".join(row["axioms"]) or "No axioms"}</dd>')
    (dest/"index.html").write_text("\n".join(index+["</dl></main></html>"]),encoding="utf-8")
    verso=out/"MathBooks/Discrete/index.html"
    raw=verso.read_text(encoding="utf-8")
    raw=re.sub(r"<!-- discrete:start -->.*?<!-- discrete:end -->","",raw,flags=re.S)
    for file in DIR.glob("figure-*.svg"):
        shutil.copyfile(file,out/"books"/("discrete-"+file.name))
    verso.write_text(illustrate(raw),encoding="utf-8")


def illustrate(raw):
    """Attach each figure once. Verso can line-wrap or mark up a caption."""
    seen = set()

    def render(match):
        paragraph = match[0]
        if "Figure" not in paragraph:
            return paragraph
        visible = unescape(re.sub(r"<[^>]+>", "", paragraph))
        caption = " ".join(visible.split())
        if not caption.startswith("Figure "):
            return paragraph
        tag = figure_id(caption)
        if tag not in TABLES or tag in seen:
            raise ValueError(f"Unexpected or repeated Verso figure {tag}")
        seen.add(tag)
        return (paragraph + "<!-- discrete:start -->" + table(tag, verso=True)
                + "<!-- discrete:end -->")

    html = re.sub(r"<p\b[^>]*>.*?</p\s*>", render, raw, flags=re.S)
    if seen != TABLES.keys():
        raise ValueError(f"Missing Verso figures: {sorted(TABLES.keys() - seen)}")
    return html
