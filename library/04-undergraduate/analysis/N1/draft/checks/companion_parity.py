"""Audit the complete numerical proof bodies in the rendered Calculus companion."""
import argparse
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit
from zipfile import ZipFile

from newton_editions import DRAFT, declarations


class Listings(HTMLParser):
    def __init__(self, html):
        super().__init__(convert_charrefs=True)
        self.in_pre = False
        self.text = []
        self.ids = Counter()
        self.links = []
        self.base = ""
        self.images = []
        self.feed(html)

    def handle_starttag(self, tag, attrs):
        attributes = dict(attrs)
        if "id" in attributes:
            self.ids[attributes["id"]] += 1
        if tag == "a" and "href" in attributes:
            self.links.append(attributes["href"])
        if tag == "base":
            self.base = attributes.get("href", "")
        if tag == "img" and "src" in attributes:
            self.images.append(attributes["src"])
        if tag == "pre":
            self.in_pre = True

    def handle_endtag(self, tag):
        if tag == "pre":
            self.in_pre = False
            self.text.append("\n")

    def handle_data(self, data):
        if self.in_pre:
            self.text.append(data)


def require_proofs(label, text, proofs):
    compact = "".join(text.split())
    missing = [name for name, body in proofs.items() if "".join(body.split()) not in compact]
    if missing:
        raise ValueError(f"{label} lacks full bodies for {', '.join(missing)}")
    print(f"{label}: matched all {len(proofs)} declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edition", type=Path)
    parser.add_argument("--verso", type=Path, help="Project-generated Verso module HTML")
    args = parser.parse_args()
    proofs = declarations()
    reader = Listings((args.edition / "index.html").read_text())
    bad_ids = {name for name, count in reader.ids.items() if count > 1}
    missing = {href for href in reader.links if href.startswith("#") and href[1:] not in reader.ids}
    if bad_ids or missing:
        raise ValueError(f"Reader anchors: duplicate {sorted(bad_ids)}, missing {sorted(missing)}")
    require_proofs("Reader", "".join(reader.text), proofs)

    with ZipFile(args.edition / "Calculus.epub") as ebook:
        parts = [Listings(ebook.read(name).decode()).text for name in ebook.namelist()
                 if name.endswith(".xhtml")]
    require_proofs("EPUB", "\n".join("".join(part) for part in parts), proofs)
    pdf = subprocess.check_output(
        ["pdftotext", "-layout", args.edition / "Calculus.pdf", "-"], text=True
    )
    pdf = re.sub(r"(?m)^[ \t]*↪[ \t]+", "", pdf)
    content = "\n".join(re.sub(r"\n[ \t]*\d+[ \t]*\s*\Z", "", page)
                        for page in pdf.split("\f"))
    require_proofs("PDF", content, proofs)
    if args.verso:
        verso = Listings(args.verso.read_text())
        require_proofs("Verso", "".join(verso.text), proofs)
        site = (args.verso.parent / verso.base).resolve()
        expected = "MathBooks/Studies/CalculusProofCompanion/index.html"
        fragments = [urlsplit(href).fragment for href in verso.links
                     if urlsplit(href).path == expected and urlsplit(href).fragment]
        broken = sorted(set(fragments) - verso.ids.keys())
        if not fragments or broken:
            raise ValueError(f"Verso companion fragment links missing or broken: {broken}")
        expected_figures = {figure.name for figure in (DRAFT / "figures").glob("*.svg")}
        found_figures = set()
        for src in verso.images:
            image = site / unquote(urlsplit(src).path)
            prefix = "MathBooks-Studies-CalculusProofCompanion--"
            if image.name.startswith(prefix):
                name = image.name.removeprefix(prefix)
                original = DRAFT / "figures" / name
                if image.read_bytes() != original.read_bytes():
                    raise ValueError(f"Verso image differs from source: {name}")
                found_figures.add(name)
        if found_figures != expected_figures:
            raise ValueError(f"Verso figure inventory differs: {found_figures ^ expected_figures}")
        print(f"Verso: {len(fragments)} companion links and {len(found_figures)} figures verified")


if __name__ == "__main__":
    main()
