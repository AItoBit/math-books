"""Rebuild the D24 study draft from its literate Lean source."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
SOURCE = Path("D24.lean")
source = SOURCE.read_text(encoding="utf-8")
env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT.parents[2] / "lean-toolchain").read_text(encoding="utf-8").strip())
def run(args, **kw):
    return subprocess.run(args, check=True, text=True, env=env, **kw)

run(["lean", str(SOURCE)])
names = []
namespace = []
for number, line in enumerate(source.splitlines(), 1):
    if m := re.match(r"namespace (\w+)", line):
        namespace.append(m[1])
    elif re.match(r"end \w+", line):
        namespace.pop()
    elif m := re.match(r"theorem (\w+)", line):
        names.append((".".join(namespace + [m[1]]), number))

with tempfile.TemporaryDirectory() as temp:
    audit = Path(temp) / "Audit.lean"
    audit.write_text(source + "\n" + "\n".join("#print axioms " + n for n, _ in names), encoding="utf-8")
    out = run(["lean", str(audit)], capture_output=True).stdout
    if "error:" in out or "warning:" in out:
        raise RuntimeError(out)
    for line in out.splitlines():
        if "depends on axioms:" in line:
            axioms = re.findall(r"[\w.]+", line.split("depends on axioms:", 1)[1])
            if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(line)
    if len(out.splitlines()) != len(names):
        raise RuntimeError("Unexpected axiom report length")
digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
Path("axioms.txt").write_text(f"Checked declarations: {len(names)}\nSource SHA256: {digest}\n" + out, encoding="utf-8")
Path("proofs.md").write_text("# D24 · Proof index\n\n| Declaration | Source line |\n| --- | ---: |\n" +
    "".join(f"| {name} | [L{line}](D24.lean#L{line}) |\n" for name, line in names), encoding="utf-8")

parts = []
for i, block in enumerate(re.split(r"/-!\s*(.*?)\s*-/", source, flags=re.S)):
    if not block.strip():
        continue
    if i % 2:
        parts.append(block.strip())
    else:
        parts.append("```lean\n" + block.strip() + "\n```")
Path("D24.md").write_text("\n\n".join(parts) + "\n", encoding="utf-8")
Path("style.css").write_text("""
@page { size: A4; margin: 22mm 21mm 22mm;
  @bottom-center { content: counter(page); font: 9pt sans-serif; color: #42636b; } }
body { font: 11pt/1.48 "DejaVu Serif", serif; color: #17323c; max-width: 46em; margin: auto; }
h1,h2 { font-family: "DejaVu Sans", sans-serif; color: #175a60; line-height: 1.2; }
h1 { break-before: page; font-size: 19pt; }
h2 { font-size: 14pt; break-after: avoid; }
p { orphans: 3; widows: 3; }
pre { font: 8pt/1.35 "DejaVu Sans Mono", monospace; white-space: pre-wrap;
 overflow-wrap: anywhere; background: #edf4f3; padding: 8pt; }
a { color: #175a60; overflow-wrap: anywhere; }
""", encoding="utf-8")
common = ["pandoc", "D24.md", "--standalone", "--toc", "--metadata", "title=Circuit and Proof Complexity",
          "--metadata", "lang=en", "--metadata", "author=AItoBit Mathematics Series",
          "--no-highlight"]
run(common + ["-t", "html5", "--css=style.css", "--embed-resources", "-o", "D24.html"])
run(common + ["-t", "epub3", "--css=style.css", "-o", "D24.epub"])
from weasyprint import HTML
HTML(filename="D24.html").write_pdf("D24.pdf")
pages = int(re.search(r"^Pages:\s+(\d+)", run(["pdfinfo", "D24.pdf"], capture_output=True).stdout, re.M)[1])
files = ["D24.lean", "D24.pdf", "D24.epub", "D24.html"]
manifest = dict(code="D24", status="draft", target_pdf_pages=400, pdf_pages=pages,
                chapters=len(re.findall(r"^# \d+\.", source, re.M)), checked_declarations=len(names), formal_declarations=len(names),
                sha256={f: hashlib.sha256(Path(f).read_bytes()).hexdigest() for f in files})
Path("edition.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
with __import__("zipfile").ZipFile("D24.epub") as z:
    assert z.testzip() is None and z.read("mimetype") == b"application/epub+zip"
print(json.dumps(manifest, indent=2))
