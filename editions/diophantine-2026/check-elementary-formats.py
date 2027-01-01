"""Check the elementary edition's PDF and EPUB containers."""
from pathlib import Path
import re
import zipfile
import xml.etree.ElementTree as ET

root = Path(__file__).resolve().parent
pdf = (root / "ElementaryNumberStudy.pdf").read_bytes()
assert pdf.startswith(b"%PDF-1.7") and pdf.rstrip().endswith(b"%%EOF")
xref = int(re.search(rb"startxref\n(\d+)\n%%EOF", pdf)[1])
assert pdf[xref:xref+4] == b"xref"
with zipfile.ZipFile(root / "ElementaryNumberStudy.epub") as book:
    assert book.infolist()[0].filename == "mimetype"
    assert book.read("mimetype") == b"application/epub+zip"
    assert book.testzip() is None
    for name in book.namelist():
        if name.endswith((".xml", ".xhtml", ".opf")):
            ET.fromstring(book.read(name))
print("Elementary PDF and EPUB containers checked.")
