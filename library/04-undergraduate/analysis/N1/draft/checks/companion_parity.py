"""Audit the complete Newton proof bodies in the rendered Calculus companion."""
import argparse
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
import re
import subprocess
from zipfile import ZipFile

from newton_editions import declarations


class Listings(HTMLParser):
    def __init__(self, html):
        super().__init__(convert_charrefs=True)
        self.in_pre = False
        self.text = []
        self.ids = Counter()
        self.links = []
        self.feed(html)

    def handle_starttag(self, tag, attrs):
        attributes = dict(attrs)
        if "id" in attributes:
            self.ids[attributes["id"]] += 1
        if tag == "a" and "href" in attributes:
            self.links.append(attributes["href"])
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
    print(f"{label}: matched all {len(proofs)} Newton declarations")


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
        require_proofs("Verso", "".join(Listings(args.verso.read_text()).text), proofs)


if __name__ == "__main__":
    main()
