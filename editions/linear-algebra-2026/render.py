"""Render the study edition from its literate Lean source."""
from pathlib import Path
import re, subprocess, tempfile
ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
src = (ROOT / "MathBooks/LinearAlgebraStudy2026.lean").read_text()
parts = re.split(r"(/-!.*?-/)", src, flags=re.S)
out = ["---\ntitle: 'Linear algebra through checked problems'\nauthor: 'AItoBit Mathematics Series'\nlang: en-US\n---\n"]
for i, part in enumerate(parts):
    if part.startswith("/-!"):
        out.append(part[3:-2].strip() + "\n")
    else:
        code = part.strip()
        code = re.sub(r"^import .*$", "", code, flags=re.M)
        code = re.sub(r"^(?:namespace|end) AItoBit\.LinearAlgebraStudy2026$", "", code, flags=re.M).strip()
        if code:
            out.append("~~~lean\n" + code + "\n~~~\n")
md = "\n\n".join(out) + "\n"
(HERE / "LinearAlgebraStudy2026.md").write_text(md)
base = ["pandoc", str(HERE / "LinearAlgebraStudy2026.md"), "--toc"]
subprocess.run(base + ["-o", str(HERE / "LinearAlgebraStudy2026.epub")], check=True)
css = """<style>
body { max-width: 56rem; margin: 2rem auto; font-family: serif; line-height: 1.5; color: #172f39; }
h1,h2 { color: #12645c; } pre { white-space: pre-wrap; overflow-wrap: anywhere;
font-family: 'DejaVu Sans Mono', monospace; font-size: 8pt; background: #f1f5f4; padding: 8pt; }
@page { size: A4; margin: 20mm; @bottom-center { content: counter(page); } }
@media print { h1,h2,h3 { break-after: avoid; } pre { break-inside: auto; } }
</style>"""
subprocess.run(base + ["-s", "--metadata", "pagetitle=Linear algebra study companion",
    "-o", str(HERE / "index.html")], check=True)
html = (HERE / "index.html").read_text().replace("</head>", css + "</head>")
(HERE / "index.html").write_text(html)
subprocess.run(["weasyprint", str(HERE / "index.html"), str(HERE / "LinearAlgebraStudy2026.pdf")], check=True)
