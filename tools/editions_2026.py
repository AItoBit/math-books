"""Export and stage the 2026 working editions.

Run with --export to regenerate PDF, EPUB and HTML from the Lean manuscripts.
Run with --stage OUTPUT to copy the committed editions into the Pages build.
Export requires Pandoc 3, ReportLab and DejaVu/Noto fonts.
"""
from pathlib import Path
import argparse
import html
import re
import shutil
import subprocess
import textwrap

ROOT = Path(__file__).resolve().parents[1]
CODES = (1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14)
SOURCE = ROOT / "MathBooks" / "Editions2026"
ASSETS = ROOT / "editions" / "2026"
APPENDICES = {1: ("Proofs",), 2: ("UndergraduateLogic",),
              8: ("ModelTheory", "ModelTheoryCourse"), 9: ("Forcing",)}


def manuscript(code):
    return SOURCE / f"F{code}.lean"


def markdown(source):
    parts = re.split(r"(/-!.*?-\/)", source, flags=re.S)
    blocks = []
    for part in parts:
        if part.startswith("/-!"):
            blocks.append(part[3:-2].strip())
        elif part.strip():
            blocks.append("~~~lean\n" + part.strip("\n") + "\n~~~")
    # Put the title before the Lean imports.
    if len(blocks) > 1 and blocks[0].startswith("~~~"):
        blocks[0], blocks[1] = blocks[1], blocks[0]
    return "\n\n".join(blocks) + "\n"


def pdf(md, title, path):
    from reportlab.lib import colors
    from reportlab.lib.enums import TA_LEFT
    from reportlab.lib.styles import ParagraphStyle
    from reportlab.lib.pagesizes import A4
    from reportlab.pdfbase import pdfmetrics
    from reportlab.pdfbase.ttfonts import TTFont
    from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer
    from fontTools.ttLib import TTFont as Font

    fonts = Path("/usr/share/fonts/truetype")
    names = {
        "Book": fonts / "dejavu/DejaVuSans.ttf",
        "BookBold": fonts / "dejavu/DejaVuSans-Bold.ttf",
        "Code": fonts / "dejavu/DejaVuSansMono.ttf",
        "MathFallback": fonts / "noto/NotoSansMath-Regular.ttf",
    }
    for name, file in names.items():
        pdfmetrics.registerFont(TTFont(name, str(file)))
    cmap = Font(str(names["Code"])).getBestCmap()
    def safe_code(s):
        return "".join(
            html.escape(c).replace(" ", "&#160;") if ord(c) in cmap else
            '<font name="MathFallback">' + html.escape(c) + "</font>"
            for c in s
        ) or "&#160;"
    def prose(s):
        s = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", r"\1 (\2)", s)
        return html.escape(s.replace("**", "").replace("*", "").replace(chr(96), ""))
    styles = {
        "body": ParagraphStyle("body", fontName="Book", fontSize=10, leading=15,
                               spaceAfter=8, alignment=TA_LEFT),
        "h1": ParagraphStyle("h1", fontName="BookBold", fontSize=22, leading=28,
                             spaceBefore=12, spaceAfter=15, keepWithNext=True),
        "h2": ParagraphStyle("h2", fontName="BookBold", fontSize=15, leading=20,
                             spaceBefore=13, spaceAfter=8, keepWithNext=True),
        "code": ParagraphStyle("code", fontName="Code", fontSize=8, leading=11,
                               textColor=colors.HexColor("#18354a"), spaceAfter=0),
    }
    story = []
    in_code = False
    for line in md.splitlines():
        if line.startswith("~~~"):
            in_code = not in_code
            story.append(Spacer(1, 5))
        elif in_code:
            for segment in textwrap.wrap(line, width=88, replace_whitespace=False,
                                         drop_whitespace=False, break_long_words=True,
                                         break_on_hyphens=False) or [""]:
                story.append(Paragraph(safe_code(segment), styles["code"]))
        elif line.startswith("# "):
            story.append(Paragraph(prose(line[2:]), styles["h1"]))
        elif line.startswith("## "):
            story.append(Paragraph(prose(line[3:]), styles["h2"]))
        elif line.strip():
            story.append(Paragraph(prose(line), styles["body"]))
        else:
            story.append(Spacer(1, 3))
    def footer(canvas, doc):
        canvas.setFont("Book", 8)
        canvas.setFillColor(colors.HexColor("#496174"))
        canvas.drawString(48, 28, title)
        canvas.drawRightString(A4[0] - 48, 28, str(doc.page))
    doc = SimpleDocTemplate(str(path), pagesize=A4, leftMargin=48, rightMargin=48,
                            topMargin=46, bottomMargin=48, title=title,
                            author="AItoBit Mathematics Series")
    doc.build(story, onFirstPage=footer, onLaterPages=footer)


def export():
    for code in CODES:
        src = manuscript(code).read_text(encoding="utf-8")
        md = markdown(src)
        for name in APPENDICES.get(code, ()):
            existing = (ROOT / "MathBooks" / f"{name}.lean").read_text(encoding="utf-8")
            md += f"\n## Appendix · {name}\n\n"
            md += "Existing repository material, included for reference under GPL-3.0.\n\n"
            md += markdown(existing)
        title = re.search(r"^# (.+)$", md, re.M)[1]
        dest = ASSETS / f"F{code}"
        dest.mkdir(parents=True, exist_ok=True)
        stem = f"F{code}"
        (dest / f"{stem}.md").write_text(md, encoding="utf-8")
        pdf(md, title, dest / f"{stem}.pdf")
        common = ["pandoc", str(dest / f"{stem}.md"), "--standalone",
                  "--metadata", f"title={title}", "--metadata", "lang=en",
                  "--metadata", "date=2026", "--no-highlight", "--toc"]
        subprocess.run(common + ["-o", str(dest / f"{stem}.epub")], check=True)
        nav = dest / "navigation.html"
        nav.write_text(
            f'<nav><a href="../index.html">All editions</a> · '
            f'<a href="{stem}.pdf">PDF</a> · <a href="{stem}.epub">EPUB</a> · '
            f'<a href="{stem}.lean">Lean source</a> · '
            f'<a href="../../../MathBooks/Editions2026/{stem}/">Verso</a></nav>',
            encoding="utf-8")
        subprocess.run(common + ["--to=html5", "--include-before-body", str(nav),
                                 "-o", str(dest / "index.html")], check=True)
        nav.unlink()
        print(stem, title, flush=True)


def stage(output):
    dest = Path(output) / "read" / "editions-2026"
    dest.mkdir(parents=True, exist_ok=True)
    links = []
    for code in CODES:
        stem = f"F{code}"
        src = ASSETS / stem
        target = dest / stem
        target.mkdir(parents=True, exist_ok=True)
        for name in ("index.html", f"{stem}.pdf", f"{stem}.epub"):
            shutil.copyfile(src / name, target / name)
        shutil.copyfile(manuscript(code), target / f"{stem}.lean")
        source = manuscript(code).read_text(encoding="utf-8")
        title = html.escape(re.search(r"^# (.+)$", source, re.M)[1])
        links.append(f'<li><a href="{stem}/">{stem} · {title}</a> '
                     f'(<a href="{stem}/{stem}.pdf">PDF</a>, '
                     f'<a href="{stem}/{stem}.epub">EPUB</a>)</li>')
    (dest / "index.html").write_text(
        '<!doctype html><html lang="en"><meta charset="utf-8">'
        '<title>2026 formal study editions</title><h1>2026 formal study editions</h1>'
        '<p>Working editions with selected checked results. Each volume states its scope.</p>'
        '<ul>' + "\n".join(links) + '</ul></html>', encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--export", action="store_true")
    group.add_argument("--stage", type=Path)
    args = parser.parse_args()
    export() if args.export else stage(args.stage)
