"""Build the research reading copies from the actual Lean + Verso modules.

Run at the repo root with LEAN=/path/to/lean python tools/research_editions.py.
Requires Lean 4.36.0, Python 3.11, ReportLab, PyMuPDF and DejaVu fonts.
F15 reuses the historical print and EPUB editions. F16 uses its audited authoring draft. F18, F20 and F21 use their own XeLaTeX renderers.
"""
from pathlib import Path
from research_proofs import proof_index
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED, ZIP_STORED
import csv
import hashlib
import io
import json
import math
import os
import re
import subprocess
import sys
import unicodedata
import fitz
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

ROOT = Path(__file__).resolve().parents[1]
DIR = ROOT / "curriculum/06-research"
LIB = ROOT / "library/06-research/foundations"
FONT = Path(os.environ.get("DEJAVU", "/usr/share/fonts/truetype/dejavu"))
LEAN = os.environ.get("LEAN", "lean")
with (DIR / "volumes.csv").open(encoding="utf-8") as f:
    catalog = {r["code"]: r for r in csv.DictReader(f)}
for key, font in {"Text":"Serif", "Heavy":"Serif-Bold", "UI":"Sans",
                  "Label":"Sans-Bold", "Code":"SansMono"}.items():
    pdfmetrics.registerFont(TTFont(key, str(FONT / f"DejaVu{font}.ttf")))
pdfmetrics.registerFontFamily("Text", normal="Text", bold="Heavy")

notes = {
    "F16": "From intersections and diagonal closure to ultrapowers, constructibility and the argument for Scott’s theorem.",
    "F17": "How changing one coordinate separates ordinary coloring from coloring by Borel sets.",
    "F18": "How convex pieces constrain observations and how rational points accumulate on a parabola.",
    "F19": "How a relation records order, which samples it can shatter and what changes under transposition.",
    "F20": "How to pass between binary trees, finite tests and uniform bounds while keeping track of the assumptions.",
    "F21": "Tests, bets and description lengths, from finite alarms through van Lambalgen’s theorem and effective dimension.",
}
themes = {"F16":"234659", "F17":"104945", "F18":"543856",
          "F19":"234264", "F20":"673528", "F21":"273B4B"}


def verify(code, target, src):
    toolchain = subprocess.check_output([LEAN, "--version"], text=True).splitlines()[0]
    required = (Path(__file__).resolve().parents[1] / "lean-toolchain").read_text().strip().rsplit(":", 1)[1].removeprefix("v")
    if f"version {required}," not in toolchain:
        raise ValueError(toolchain)
    body = re.sub(r"/-!.*?-/", "", src, flags=re.S)
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b", body):
        raise ValueError(f"Trust check failed in {code}")
    stack, names = [], []
    for cmd, name in re.findall(r"^(namespace|end|theorem|lemma)\s+(\S+)",body,re.M):
        if cmd=="namespace":
            stack.append(name)
        elif cmd=="end":
            assert stack.pop()==name
        else:
            names.append(".".join(stack+[name]))
    queries = "".join(f"#print axioms {name}\n" for name in names)
    command = [LEAN, "-Ddoc.verso=true", "-DwarningAsError=true"]
    subprocess.run(command + [str(target)], check=True)
    proc = subprocess.run(command+["--stdin"], input=src+"\n"+queries, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise ValueError(proc.stdout[-1200:])
    result = proc.stdout.strip()
    used = set()
    records = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: "
                         r"\[([^\]]*)\])$", result, re.M)
    if [r[0] for r in records] != names or not names:
        raise ValueError((code, len(names), result[:250]))
    for _, axioms in records:
        if axioms:
            used.update(a.strip() for a in axioms.split(","))
    if used - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(used)
    digest = hashlib.sha256(target.read_bytes()).hexdigest()
    report = (f"{toolchain}\n{target.name}   SHA256 {digest}\n"
              f"Lean documentation mode: Verso\nChecked declarations: {len(names)}\n"
              f"Observed dependencies: {', '.join(sorted(used)) or 'none'}\n\n{result}\n")
    (target.parent/"axioms.txt").write_text(report, encoding="utf-8")
    return len(names)


def source(code):
    dest = DIR / code
    dest.mkdir(exist_ok=True)
    target = dest / (code+".lean")
    canonical = ROOT / "MathBooks/Research" / target.name
    if code == "F16":
        draft = LIB / code / "draft"
        record = json.loads((draft / "edition.json").read_text(encoding="utf-8"))
        for path in ("proofs/F16.lean", "print/F16.pdf", "F16.epub"):
            if hashlib.sha256((draft / path).read_bytes()).hexdigest() != record["sha256"][path]:
                raise ValueError(f"Rebuild the F16 authoring draft before copying {path}")
        canonical = draft / "proofs" / target.name
    if canonical.exists():
        target.write_bytes(canonical.read_bytes())
    src = target.read_text(encoding="utf-8")
    return dest, src, verify(code, target, src)


def parse(code, src):
    parts = [{"title":"Opening question", "text":[], "lean":[], "flow":[]}]
    title = catalog[code]["title"]
    for i, block in enumerate(re.split(r"/-!(.*?)-/", src, flags=re.S)):
        if i % 2 == 0:
            if block.strip():
                parts[-1]["lean"].append(block.strip("\n"))
                parts[-1]["flow"].append(("code",block.strip("\n")))
            continue
        for p in re.split(r"\n\s*\n", block.strip()):
            line = " ".join(p.split())
            if not line:
                continue
            if line == "# "+title:
                continue
            if re.match(r"^#{1,2} [0-9]+\. ",line):
                parts.append(dict(title=line.split(" ",1)[1],text=[],lean=[],flow=[]))
            elif line.startswith("#"):
                parts[-1]["text"].append(("heading",line.lstrip("# ")))
                parts[-1]["flow"].append(parts[-1]["text"][-1])
            else:
                parts[-1]["text"].append(("p",line))
                parts[-1]["flow"].append(parts[-1]["text"][-1])
    assert all(part["text"] for part in parts) and len(parts)>1
    return parts

W, H, M = 504, 702, 53
WIDTH = W - 2*M
ink = colors.HexColor("#1B2B39")
sea = colors.HexColor("#09645F")
muted = colors.HexColor("#475E6E")
rule = colors.HexColor("#C6D6D6")
gold = colors.HexColor("#F2C880")
cream = colors.HexColor("#FFFAED")


def inline(text, web=False):
    s = escape(text)
    s = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", s)
    s = re.sub(r"^(Proof|Solution|Hint|Example|Exercise|Scope)\. ", r"<b>\1.</b> ", s)
    if not web:
        s = re.sub(r"([⋯⦃⦄⟦⟧])", r'<font name="UI">\1</font>',s)
    return s


def para(s, size, line, font="Text", color=ink):
    return Paragraph(s, ParagraphStyle("P", fontName=font, fontSize=size, leading=line,
                     textColor=color, allowWidows=0, allowOrphans=0, splitLongWords=1))


def label(c,x,y,text,size=9,font="UI",color=ink,right=False):
    c.setFont(font,size)
    c.setFillColor(color)
    (c.drawRightString if right else c.drawString)(x,y,text)


def art(c,code):
    c.saveState()
    c.translate(W/2,260)
    c.setStrokeColor(gold)
    c.setFillColor(cream)
    c.setLineWidth(1)
    if code=="F16":
        for k in range(9):
            c.ellipse(-43-15*k,-27-9*k,43+15*k,27+9*k)
            c.circle(43+15*k,0,2,stroke=0,fill=1)
    if code=="F17":
        for level in range(6):
            n=2**level
            for j in range(n):
                x=(j+.5)*350/n-175
                if level:
                    parent=(j//2+.5)*700/n-175
                    c.line(parent,92-(level-1)*37,x,92-level*37)
                c.circle(x,92-level*37,2.6,stroke=0,fill=1)
    if code=="F18":
        c.line(-184,-89,184,-89)
        c.line(0,-96,0,109)
        for i in range(-175,175):
            c.line(i,-85+i*i/165,i+1,-85+(i+1)**2/165)
        for q in range(1,11):
            for p in range(-q,q+1):
                if math.gcd(p,q)==1:
                    x=175*p/q
                    c.circle(x,-85+x*x/165,1+7/q,stroke=0,fill=1)
    if code=="F19":
        for j in range(10):
            for i in range(10):
                c.setFillColor(gold if i<=j else cream)
                c.circle(24*j-108,90-20*i,6 if i<=j else 1.6,stroke=0,fill=1)
    if code=="F20":
        for n in range(7):
            for j in range(2**n):
                c.setLineWidth(4 if j==int(0.34*(2**n)) else 1)
                x=336*j/(2**n)-168
                c.line(x,90-30*n,x+336/(2**n)-2,90-30*n)
    if code=="F21":
        for k in range(10):
            c.setLineWidth(1.6 if k==0 else .65)
            c.setStrokeColor(gold if k==0 else colors.HexColor("#87B5BB"))
            y=-40
            for j in range(24):
                z=y+14*(1 if ((j+3)*(k+5)+k*k+j*j*2)%17 < 9 else -1)
                z=max(-95,min(88,z))
                c.line(j*14-168,y,(j+1)*14-168,z)
                y=z
        c.setStrokeColor(cream)
        c.setDash([4,3]); c.line(-174,52,174,52)
    c.restoreState()


def cover(c,code,title):
    c.setFillColor(colors.HexColor("#"+themes[code]))
    c.rect(0,0,W,H,fill=1,stroke=0)
    label(c,M,H-58,"MATHEMATICS    /    RESEARCH",10,"Label",cream)
    label(c,W-M,H-58,code,15,"Label",gold,True)
    c.setStrokeColor(gold);c.line(M,H-76,W-M,H-76)
    p=para(escape(title),31,39,"Text",cream)
    ph=p.wrap(WIDTH,250)[1]
    p.drawOn(c,M,H-112-ph)
    art(c,code)
    c.setStrokeColor(gold);c.line(M,105,W-M,105)
    label(c,M,76,"FOUNDATIONS     /     LEAN 4",10,"Label",cream)
    label(c,M,50,"English working edition",10,"UI",cream)
    label(c,W-M,50,"DECEMBER 2026",9,"UI",gold,True)


def normalized(text):
    return re.sub(r"\s+", "", unicodedata.normalize("NFKC",text.replace("**","")))


def print_book(code,parts,n,out):
    title=catalog[code]["title"]
    positions={}
    for final in (False,True):
        c=Canvas(str(out) if final else io.BytesIO(),pagesize=(W,H),
                 pageCompression=1,invariant=True)
        c.setTitle(title);c.setAuthor("AItoBit")
        cover(c,code,title);c.showPage()

        def head(section):
            label(c,M,H-31,code+"   /   "+section,8.3,"Label",sea)
            label(c,W-M,H-31,"MATHEMATICS    •    RESEARCH",8,"UI",muted,True)
            c.setStrokeColor(rule);c.setLineWidth(.6);c.line(M,H-41,W-M,H-41)
            c.line(M,42,W-M,42)
            label(c,M,25,"Working edition    /    Lean 4.36.0",8,"UI",muted)
            label(c,W-M,24,str(c.getPageNumber()),10,"Label",sea,True)
            return H-64

        def mark(key,name):
            positions[key]=c.getPageNumber()
            c.bookmarkPage(key,fit="FitH",top=y+8)
            c.addOutlineEntry(name,key,0,False)

        y=head("CONTENTS")
        mark("guide","Contents")
        label(c,M,y-25,"Reading guide",25,"Text",ink)
        p=para(notes[code],11.4,16.6)
        h=p.wrap(WIDTH,120)[1]
        p.drawOn(c,M,y-46-h)
        y-=h+88
        label(c,M,y,"CHAPTER",8.6,"Label",sea)
        label(c,W-M-54,y,"TEXT",8.6,"Label",sea,True)
        label(c,W-M,y,"LEAN",8.6,"Label",sea,True)
        y-=30
        for i,part in enumerate(parts):
            label(c,M,y,part["title"],min(9.8,290*10/pdfmetrics.stringWidth(part["title"],"UI",10)),"UI",ink)
            for section,x in (("r",W-M-54),("c",W-M)):
                dest=(section if part["lean"] else "r")+str(i)
                if final:
                    label(c,x,y,str(positions[dest]),10,"Label",sea,True)
                    c.linkRect("",dest,(x-24,y-5,x+5,y+13),relative=0,thickness=0)
            c.setStrokeColor(rule);c.line(M,y-6,W-M,y-6)
            y-=18 if len(parts)>10 else 32
        y-=13
        for s in [
            "The first column opens the text and the second jumps to its first Lean block. Proofs appear in reading order, as in the checked source file.",
            f"This draft contains {n} checked theorem and lemma declarations. The separate axiom report records their dependencies. The checks concern the displayed formal statements. The text identifies any broader mathematical context.",
            f"The complete edition is planned for {catalog[code]['pages']} pages. This working copy contains the chapters listed above."]:
            p=para(s,9.6,13.1,"Text",muted)
            ph=p.wrap(WIDTH,600)[1];y-=ph
            p.drawOn(c,M,y);y-=10
        assert y>44
        c.showPage()
        section="READING"
        y=head(section)

        def nextpage():
            c.showPage()
            return head(section)

        def write(p,y,keep=0):
            ph=p.wrap(WIDTH,900)[1]
            if y-keep-ph<55:
                pieces=p.split(WIDTH,y-55) if not keep and y>113 else []
                if len(pieces)==2:
                    h=pieces[0].wrap(WIDTH,900)[1]
                    pieces[0].drawOn(c,M,y-h)
                    p=pieces[1]
                    ph=p.wrap(WIDTH,900)[1]
                y=nextpage()
            if y-ph<52:
                raise ValueError("Paragraph exceeds the page")
            p.drawOn(c,M,y-ph)
            return y-ph-8

        for i,part in enumerate(parts):
            if i and y<232:
                y=nextpage()
            elif i:
                y-=22
            mark("r"+str(i),part["title"])
            y=write(para(escape(part["title"]),19,24,"Text",sea),y,100)
            font=7.8
            dx=pdfmetrics.stringWidth("a","Code",font)
            first=True
            for kind,t in part["flow"]:
                if kind=="heading":
                    if y<155:
                        y=nextpage()
                    y=write(para(inline(t),12,16,"Label",ink),y-6,62)
                    continue
                if kind=="p":
                    y=write(para(inline(t),11.15,16.3),y)
                    continue
                block=t
                for chunk in block.split("\n\n"):
                    lines=chunk.splitlines()
                    if not lines:
                        continue
                    if y-11.3*len(lines)<53 and (len(lines)<32 or y<155):
                        y=nextpage()
                    if first:
                        if y<66:
                            y=nextpage()
                        mark("c"+str(i),"Lean · "+part["title"])
                        first=False
                    for line in lines:
                        if y<66:
                            y=nextpage()
                        y-=11.3
                        assert len(line)*dx < WIDTH+2,(code,line)
                        tag=line.startswith(("theorem ","lemma ","def ","inductive "))
                        if tag:
                            c.setFillColor(colors.HexColor("#E6F2EF"))
                            c.rect(M-3,y-2,WIDTH+6,11,fill=1,stroke=0)
                        for token in re.finditer(r"[^⦃⦄]+|[⦃⦄]",line):
                            f="UI" if token[0] in ("⦃","⦄") else "Code"
                            label(c,M+token.start()*dx,y,token[0],font,f,sea if tag else ink)
                    y-=6
            if first:
                # A reading-only chapter has no Lean destination.
                assert not part["lean"]
                positions["c"+str(i)]=positions["r"+str(i)]
        c.showPage();c.save()
    with fitz.open(out) as pdf:
        assert len(pdf[1].get_links())==len(parts)*2
        full=normalized("".join(p.get_text(clip=fitz.Rect(40,43,W-40,H-42)) for p in list(pdf)[2:]))
        expected=normalized("".join(part["title"]+"".join(t for _,t in part["flow"]) for part in parts))
        assert full==expected,(code,"Print order/content mismatch",len(full),len(expected))
        for p in pdf:
            for w in p.get_text("words"):
                assert w[2] <= W-24 and w[0]>=24,(code,p.number,w)
        return len(pdf)


def digital(code,parts,n,pdf,target):
    title = escape(catalog[code]["title"])
    with fitz.open(pdf) as book:
        cover_image = book[0].get_pixmap(matrix=fitz.Matrix(1.55,1.55)).tobytes("png")
    entries = {}
    def page(key,heading,html):
        entries[key] = (heading, f"""<?xml version="1.0" encoding="UTF-8"?>
<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops"
 lang="en" xml:lang="en"><head><title>{escape(heading)}</title>
<link rel="stylesheet" type="text/css" href="book.css"/></head>
<body>{html}</body></html>""")
    page("front","Cover",f'<div><img class="cover" src="cover.png" alt="{title}"/></div>')
    links=[]
    for idx,part in enumerate(parts):
        name=escape(part["title"])
        links.append(f'<li><a href="r{idx}.xhtml">{name}</a></li>')
    page("toc","Contents",f"""<h1>{title}</h1>
<p>{code} · Working edition · {n} checked declarations</p>
<p>{escape(notes[code])}</p>
<nav epub:type="toc" id="contents"><h2>Contents</h2><ol>{''.join(links)}</ol></nav>
<p>The English arguments and Lean proofs follow the same order as in the source file.
The formal results have the scope of their stated hypotheses.</p>""")
    for i,part in enumerate(parts):
        name=escape(part["title"])
        article="".join(f"<h2>{inline(t,True)}</h2>" if k=="heading"
            else "<pre><code>"+escape(t)+"</code></pre>" if k=="code"
            else f"<p>{inline(t,True)}</p>" for k,t in part["flow"])
        page("r"+str(i),part["title"],f"""<p class="mark">{code} · Reading with Lean 4</p>
<h1>{name}</h1>{article}<p><a href="toc.xhtml">Contents</a></p>""")
    manifest=[]
    for k in entries:
        nav=' properties="nav"' if k=="toc" else ""
        manifest.append(f'<item id="{k}" href="{k}.xhtml" media-type="application/xhtml+xml"{nav}/>')
    spine="".join(f'<itemref idref="{k}"/>' for k in entries)
    opf=f"""<?xml version="1.0" encoding="UTF-8"?>
<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="uid">
<metadata xmlns:dc="http://purl.org/dc/elements/1.1/">
<dc:identifier id="uid">urn:aitobit:math-books:{code}:draft</dc:identifier>
<dc:language>en</dc:language><dc:title>{title}</dc:title><dc:creator>AItoBit</dc:creator>
<meta property="dcterms:modified">2026-12-28T00:00:00Z</meta>
</metadata><manifest><item id="image" properties="cover-image" href="cover.png" media-type="image/png"/>
<item id="styles" href="book.css" media-type="text/css"/>{"".join(manifest)}</manifest>
<spine>{spine}</spine></package>"""
    css="""body{font-family:serif;line-height:1.55;margin:5%}h1{font-size:1.75em}h2{font-size:1.2em}
h1,h2{line-height:1.2;break-after:avoid}.mark,nav{font-family:sans-serif}
.cover{width:100%;height:auto;max-height:95vh;object-fit:contain}
pre{white-space:pre-wrap;overflow-wrap:anywhere;border-left:.15em solid #43847e;
padding-left:.6em;line-height:1.4;font-size:.85em}li{margin-bottom:.6em}"""
    with ZipFile(target,"w") as z:
        def put(path,content):
            item=ZipInfo(path,(2026,12,28,0,0,0))
            item.compress_type=ZIP_STORED if path=="mimetype" else ZIP_DEFLATED
            z.writestr(item,content)
        put("mimetype","application/epub+zip")
        put("META-INF/container.xml",'''<?xml version="1.0"?>
<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">
<rootfiles><rootfile full-path="EPUB/content.opf" media-type="application/oebps-package+xml"/>
</rootfiles></container>''')
        put("EPUB/content.opf",opf)
        put("EPUB/cover.png",cover_image)
        put("EPUB/book.css",css)
        for k,(_,body) in entries.items():
            put("EPUB/"+k+".xhtml",body)
    with ZipFile(target) as z:
        for key in z.namelist():
            if key.endswith((".xhtml",".opf",".xml")):
                xml=ET.fromstring(z.read(key))
                for el in xml.iter():
                    ref=el.get("href") or el.get("src")
                    if ref:
                        assert "EPUB/"+ref in z.namelist(),(code,ref)
        for i,part in enumerate(parts):
            article=ET.fromstring(z.read(f"EPUB/r{i}.xhtml"))
            contents=normalized("".join(article.itertext()))
            assert all(normalized(t) in contents for _,t in part["text"])
            assert [e.text for e in article.findall(".//{*}code")]==part["lean"]
            nodes=list(article.find("{*}body"))[2:-1]
            assert [normalized("".join(e.itertext())) for e in nodes]==[normalized(t) for _,t in part["flow"]]


def index():
    summary=[]
    for code in catalog:
        dest=DIR/code
        if not (dest/(code+".pdf")).exists():
            continue
        paths=[dest/(code+ext) for ext in (".pdf",".epub",".lean")]
        if not all(p.is_file() for p in paths):
            continue
        with fitz.open(paths[0]) as pdf:
            pages=len(pdf)
        with ZipFile(paths[1]) as z:
            assert z.testzip() is None and z.read("mimetype")==b"application/epub+zip"
            for key in z.namelist():
                if key.endswith((".xhtml",".opf",".xml")):
                    ET.fromstring(z.read(key))
        report=dest/"axioms.txt"
        n="—"
        if report.is_file():
            t=report.read_text(encoding="utf-8")
            assert hashlib.sha256(paths[2].read_bytes()).hexdigest() in t
            n=re.search(r"Checked declarations: (\d+)",t)[1]
        summary.append((code,pages,n))
    bycode={code:(pages,n) for code,pages,n in summary}
    records=[f"[{p.stem.removesuffix('-progress')} working notes]({p.name})"
             for p in sorted(DIR.glob("*-progress.md"))]
    rows=["# Research mathematics", "",
          "[Source catalogue](volumes.csv) · [Reading paths](../../library/PATHS.md) · "
          "[Rebuild the working editions](../../tools/research_editions.py)", "",
          *([" · ".join(records),""] if records else []),
          f"The catalogue lists {len(catalog)} subjects in reading order. "
          f"{len(summary)} have English working copies in this directory. "
          "PDF page counts are measured from the files. The target column is the planned length. "
          "A working copy may be shorter or still undergoing review.", "",
          "Open the title for its scope and provenance. The Verso column opens the literate Lean source. "
          "The check column counts theorems and lemmas checked in that source. "
          "A dash indicates that this directory has no corresponding file yet.", "",
          "| Code | Subject | Target | PDF pages | PDF | EPUB | Verso | Checks |",
          "| --- | --- | ---: | ---: | --- | --- | --- | ---: |"]
    for code,v in catalog.items():
        title=v["title"]
        if code not in bycode:
            rows.append(f"| {code} | {title} | {v['pages']} | — | — | — | — | — |")
            continue
        pages,n=bycode[code]
        checks=f"[{n}]({code}/axioms.txt)" if n!="—" else n
        rows.append(f"| {code} | [{title}]({code}/) | {v['pages']} | {pages} | "
                    f"[PDF]({code}/{code}.pdf) | [EPUB]({code}/{code}.epub) | "
                    f"[Lean 4]({code}/{code}.lean) | {checks} |")
    (DIR/"README.md").write_text("\n".join(rows)+"\n",encoding="utf-8")
    print(summary)


def build(code):
    dest,src,n=source(code)
    pdf=dest/(code+".pdf")
    epub=dest/(code+".epub")
    if code in {"F18", "F20", "F21"}:
        subprocess.run([sys.executable, str(dest/"publish.py")], cwd=ROOT, check=True)
        return
    if code=="F15":
        pdf.write_bytes((LIB/"F15/draft/print/F15.pdf").read_bytes())
        epub.write_bytes((LIB/"F15/draft/F15.epub").read_bytes())
        origin=("The historical sourcebook has 33 paired readings and laboratories. "
                "The Verso text covers the mathematical laboratories. Historical attributions "
                "are outside the scope of the Lean checks. "
                "[Editorial and source notes](../../../library/06-research/foundations/F15/draft/README.md).")
    elif code=="F16":
        draft = LIB / code / "draft"
        pdf.write_bytes((draft / "print" / pdf.name).read_bytes())
        epub.write_bytes((draft / epub.name).read_bytes())
        origin=(notes[code]+" The remaining parts develop fine measures, direct limits, "
                "generic ultrapowers, finite partitions, extenders, elementary hulls and ideal games.\n\n"
                "The expanded working edition in [#58](https://github.com/AItoBit/math-books/pull/58) "
                "has reached its PDF target. Some arguments about classes, forcing and ordinal "
                "arithmetic still have partial formalizations.\n\n"
                "[Authoring source and build](../../../library/06-research/foundations/F16/draft/) · "
                "[Solved exercises](../../../library/06-research/foundations/F16/draft/practice.md) · "
                "[Argument coverage](../../../library/06-research/foundations/F16/draft/proof-index.md) · "
                "[Page map and digests](../../../library/06-research/foundations/F16/draft/edition.json)")
        titles = re.findall(r"^# (.+)$", src, re.M)
        origin+="\n\n## Inside this edition\n\n- Opening question\n"
        origin+="\n".join("- "+title for title in titles[1:])
    else:
        parts=parse(code,src)
        print_book(code,parts,n,pdf)
        digital(code,parts,n,pdf,epub)
        origin=notes[code]+"\n\n"
        origin+=f"[Authoring source](../../../MathBooks/Research/{code}.lean). "
        origin+="The PDF and EPUB interleave the explanation and the full Lean listings in source order."
        origin+="\n\n## Inside this edition\n\n"+"\n".join("- "+p["title"] for p in parts)
    with fitz.open(pdf) as doc:
        count=len(doc)
    assert proof_index(dest,write=True)==n
    page=f"""# {code} · {catalog[code]['title']}

[PDF]({code}.pdf) · [EPUB]({code}.epub) · [Lean 4 with Verso]({code}.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · {count} PDF pages · {catalog[code]['pages']} planned pages · {n} checked declarations

{origin}

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true {code}.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.
"""
    (dest/"README.md").write_text(page,encoding="utf-8")
    print(code,count,n,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run edition checks without Python optimization")
    for code in (sys.argv[1:] or ["F15",*notes]):
        if code not in {"F15", *notes}:
            raise ValueError(f"Use the volume's own authoring build for {code}")
        build(code)
    index()
