"""Publish the indexed chapter-linked Lean declarations with source links."""
import csv
import json
import shutil
from html import escape
from pathlib import Path


def stage(root: Path, out: Path) -> None:
    source = root / "editions/formal-algebra-2026"
    target = out / "read/formal-algebra-2026"
    manifest = json.loads((source / "manifest.json").read_text(encoding="utf-8"))
    revision = manifest["revision"]
    with (source / "declarations.csv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    expected = sum(c["statements"] for v in manifest["volumes"] for c in v["chapters"])
    if len(rows) != expected:
        raise ValueError(f"Declaration index has {len(rows)} rows, expected {expected}")
    if len({(r["module"], r["line"]) for r in rows}) != len(rows):
        raise ValueError("Duplicate declaration location")
    shutil.copyfile(source / "declarations.csv", target / "declarations.csv")
    entries = []
    for row in rows:
        volume = escape(row["volume"], quote=True)
        path = escape(row["source_path"], quote=True)
        line = int(row["line"])
        url = f"https://github.com/tamnd/math3-lean/blob/{revision}/{path}#L{line}"
        entries.append(
            f'<tr><td><a href="{volume}/">{volume}</a></td>'
            f'<td>{escape(row["module"])}</td><td>{escape(row["label"])}</td>'
            f'<td>{escape(row["kind"])}</td><td><a href="{url}">'
            f'{escape(row["declaration"])}</a></td></tr>'
        )
    page = """<!doctype html><html lang="en"><meta charset="utf-8">
<title>Lean declaration index</title>
<style>body{font:16px system-ui;max-width:90rem;margin:2rem auto;padding:0 1rem}
table{border-collapse:collapse;width:100%}td,th{border-bottom:1px solid #ccc;padding:.4rem;text-align:left}
input{padding:.5rem;width:min(36rem,90%)}a{color:#1762a1}</style>
<p><a href="index.html">Formal algebra editions</a> · <a href="declarations.csv">CSV</a></p>
<h1>Lean declaration index</h1>
<p>Chapter-linked declarations in the pinned upstream source. Multiple declarations may share a book label.</p>
<label>Filter <input id="filter" type="search"></label>
<table><thead><tr><th>Volume</th><th>Module</th><th>Book label</th><th>Kind</th><th>Declaration</th></tr></thead><tbody>""" + "".join(entries) + """</tbody></table>
<script>document.getElementById('filter').addEventListener('input',e=>{
const q=e.target.value.toLowerCase(); document.querySelectorAll('tbody tr').forEach(r=>{
r.hidden=!r.textContent.toLowerCase().includes(q);});});</script></html>"""
    (target / "declarations.html").write_text(page, encoding="utf-8")
    index = target / "index.html"
    html = index.read_text(encoding="utf-8")
    if "<ol>" not in html:
        raise ValueError("Formal algebra index list missing")
    index.write_text(html.replace("<ol>", '<p><a href="declarations.html">Declaration index</a> · <a href="declarations.csv">CSV</a></p><ol>', 1), encoding="utf-8")
