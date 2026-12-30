"""Check the complete typeset edition against the primary reference PDF."""
from pathlib import Path
import fitz
import json
import sys
import re
import unicodedata

def without_space(s):
    return re.sub(r"\s+", "", unicodedata.normalize("NFC", s))

def links(page):
    return sorted(("page", d["page"] if isinstance(d["page"], str) else str(d["page"]+1)) if "page" in d else ("uri", d.get("uri","")) for d in page.get_links())

with fitz.open(sys.argv[1]) as ref, fitz.open(sys.argv[2]) as tex:
    assert len(ref)==len(tex)>0, (len(ref),len(tex))
    manifest = Path(sys.argv[1]).with_name("edition.json")
    if manifest.is_file():
        edition = json.loads(manifest.read_text(encoding="utf-8"))
        assert len(tex)==edition["pdf_pages"]
        if edition["status"] != "draft":
            assert len(tex)==edition["target_pdf_pages"]
    print(len(tex),len(tex.get_toc()),len(ref.get_toc()))
    text_errors=[]
    link_errors=[]
    for x,y in zip(ref,tex):
        assert all(y.rect.contains(link["from"]) for link in y.get_links())
        a,b=[without_space(p.get_text()) for p in (x,y)]
        if a!=b:
            i=next((k for k,(c,d) in enumerate(zip(a,b)) if c!=d),min(len(a),len(b)))
            text_errors.append([x.number+1,a[max(0,i-8):i+24],b[max(0,i-8):i+24]])
        if links(x)!=links(y):link_errors.append([x.number+1,links(x)[:2],links(y)[:2]])
        if y.number in [0,1,17,73,80] and len(sys.argv)>3:
            y.get_pixmap(matrix=fitz.Matrix(1.1,1.1)).save(Path(sys.argv[3])/f"typeset{y.number+1}.png")
    print(len(text_errors),"text",text_errors[:3])
    print(len(link_errors),"links",link_errors[:3])
    assert not text_errors and not link_errors and tex.get_toc()==ref.get_toc()
