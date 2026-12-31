"""Generate PDF and EPUB from a literate Lean module.

Run from the repository root with Pandoc, WeasyPrint, and DejaVu fonts.
"""

import argparse
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from weasyprint import CSS, HTML


PRINT_STYLE = """
@page {
    size: A4;
    margin: 22mm 24mm;
    @bottom-center { content: counter(page); color: #475569; }
}
body { font: 10.5pt/1.53 "DejaVu Serif", serif; color: #182332; }
header { border-bottom: 1px solid #617692; margin-bottom: 1.4em; }
h1, h2 { font-family: "DejaVu Sans", sans-serif; break-after: avoid; }
h1 { font-size: 15pt; }
header h1 { font-size: 23pt; line-height: 1.2; margin-bottom: 0.6em; }
p { orphans: 3; widows: 3; }
pre {
    font: 8pt/1.4 "DejaVu Sans Mono", monospace;
    padding: 8pt;
    background: #eef2f6;
    white-space: pre-wrap;
    break-inside: avoid;
}
code { font-family: "DejaVu Sans Mono", monospace; }
a { color: #204f79; text-decoration: none; }
"""


def manuscript(source: Path) -> tuple[str, str]:
    chunks = re.split(r"(?ms)^/-!\n(.*?)^-/\s*\n", source.read_text(encoding="utf-8"))
    title = re.search(r"^# (.+)$", chunks[1], re.MULTILINE).group(1)
    output = []
    for index, chunk in enumerate(chunks):
        if index % 2:
            prose = re.sub(r"^# .+\n", "", chunk, count=1) if index == 1 else chunk
            prose = re.sub(r"\{lit\}(?=`)", "", prose)
            output.append(re.sub(r"^## ", "# ", prose, flags=re.MULTILINE).strip())
            continue

        code = "\n".join(
            line for line in chunk.strip().splitlines()
            if not line.startswith(("namespace ", "end "))
        ).strip()
        if code:
            output.append(f"```lean\n{code}\n```")
    return title, "\n\n".join(part for part in output if part) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path, help="Common output path without extension")
    args = parser.parse_args()
    title, text = manuscript(args.source)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as temp:
        markdown = Path(temp) / "book.md"
        markdown.write_text(text, encoding="utf-8")
        command = [
            "pandoc", str(markdown), "--standalone", "--toc", "--toc-depth=1",
            "--metadata", f"title={title}", "--metadata", "author=AItoBit Mathematics Series",
            "--metadata", "lang=en", "--metadata", "date=2026-12-31",
        ]
        html = subprocess.run(
            command + ["-t", "html5"], check=True, capture_output=True, text=True,
        ).stdout
        HTML(string=html).write_pdf(
            args.output.with_suffix(".pdf"), stylesheets=[CSS(string=PRINT_STYLE)]
        )
        subprocess.run(
            command + ["-t", "epub3", "-o", str(args.output.with_suffix(".epub"))],
            check=True,
        )


if __name__ == "__main__":
    main()
