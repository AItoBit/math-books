"""Render the three literate Lean manuscripts with Pandoc and WeasyPrint."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
BOOKS = {
    "ElementaryNumberStudy": "Elementary Number Theory",
    "AlgebraicNumberStudy": "Algebraic Number Theory",
    "AnalyticNumberStudy": "Analytic Number Theory",
    "EllipticCurvesStudy": "Elliptic Curves",
    "LocalFieldsStudy": "Local Fields",
    "RationalApproximation": "Rational Approximation",
    "ArithmeticTranscendence": "Arithmetic of Transcendence",
    "DiophantineMethods": "Diophantine Methods",
}

def markdown(source):
    text = source.read_text(encoding="utf-8")
    parts = re.split(
        r"(/-!.*?-\/)", text, flags=re.S)
    result = []
    for part in parts:
        if part.startswith("/-!"):
            result.append(part[3:-2].strip())
        else:
            part = re.sub(r"^import .*\n|^set_option .*\n|^namespace .*\n|^end \w+\s*$",
                          "", part, flags=re.M).strip()
            if part:
                result.append("```lean\n" + part + "\n```")
    return "\n\n".join(result) + "\n"

def main():
    with tempfile.TemporaryDirectory() as temp:
        temp = Path(temp)
        for book in BOOKS:
            source = ROOT / "MathBooks" / (book + ".lean")
            md = temp / (book + ".md")
            md.write_text(markdown(source), encoding="utf-8")
            common = ["pandoc", str(md), "--standalone", "--from=markdown", "--toc",
                      "--metadata", "lang=en", "--metadata", "author=AItoBit Mathematics",
                      "--metadata", "title=" + BOOKS[book]]
            subprocess.run(common + ["--to=html5", "-o", str(OUT / (book + ".html"))], check=True)
            subprocess.run(common + ["--to=epub3", "-o", str(OUT / (book + ".epub"))], check=True)
            from weasyprint import HTML, CSS
            style = CSS(string="""
              @page { size: A4; margin: 20mm 18mm;
                @bottom-center { content: counter(page); font-size: 9pt; } }
              body { font-family: "DejaVu Serif", serif; font-size: 10pt;
                line-height: 1.48; max-width: none; margin: 0; color: #172332; }
              h1, h2, h3 { font-family: "DejaVu Sans", sans-serif;
                color: #183c5b; break-after: avoid; }
              h2 { margin-top: 1.3em; }
              pre { font-family: "DejaVu Sans Mono", monospace; font-size: 7.5pt;
                line-height: 1.35; white-space: pre-wrap; overflow-wrap: anywhere;
                background: #f0f3f5; padding: 8pt; }
              code { font-family: "DejaVu Sans Mono", monospace; }
            """)
            HTML(filename=str(OUT / (book + ".html"))).write_pdf(
                str(OUT / (book + ".pdf")), stylesheets=[style])

    subprocess.run(["pandoc", str(OUT / "README.md"), "--standalone",
                    "--metadata", "title=Number theory study editions",
                    "--from=markdown", "--to=html5", "-o", str(OUT / "index.html")],
                   check=True)


if __name__ == "__main__":
    main()
