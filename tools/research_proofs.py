"""Find every compiled declaration, including its proof, in the two reading formats.

This checks text identity, source order, the digest in the Lean audit, and links.
It cannot certify equivalence of informal prose to a Lean proposition.
"""
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from html import escape
import hashlib
import re
import unicodedata
from bisect import bisect_right
from itertools import accumulate
import fitz


def compact(t):
    return "".join(unicodedata.normalize("NFC",t).split())


def declarations(src):
    # Keep offsets into the actual Lean module, including module documentation.
    masked = re.sub(r"/-!.*?-/",lambda m: re.sub(r"[^\n]"," ",m[0]),src,flags=re.S)
    scope = []
    for m in re.finditer(r"^(namespace|end|theorem|lemma) (\S+)",masked,re.M):
        k, name = m.groups()
        if k == "namespace":
            scope.append(name)
        elif k == "end":
            assert scope.pop() == name
        else:
            start = m.start()
            cut = re.search(r"\n(?=[^\s|])",src[start:])
            stop = start+cut.start() if cut else len(src)
            yield ".".join(scope+[name]), src.count("\n",0,start)+1, src[start:stop].strip()
    assert not scope


def proof_index(dest, *, write=False):
    code=dest.name
    path=dest/(code+".lean")
    src=path.read_text(encoding="utf-8")
    report=(dest/"axioms.txt").read_text(encoding="utf-8")
    assert hashlib.sha256(path.read_bytes()).hexdigest() in report
    audited=re.findall("^'([^']+)' (?:depends on axioms|does not depend on any axioms)",report,re.M)
    with fitz.open(path.with_suffix(".pdf")) as pdf:
        pdf_pages=[compact(p.get_text(clip=fitz.Rect(0,45,p.rect.width,p.rect.height-44)))
                   for p in pdf]
    with ZipFile(path.with_suffix(".epub")) as z:
        opf=ET.fromstring(z.read(next(n for n in z.namelist() if n.endswith(".opf"))))
        manifest={e.get("id"):e.get("href") for e in opf.findall(".//{*}item")}
        folder=Path(next(n for n in z.namelist() if n.endswith(".opf"))).parent
        chapters=[manifest[e.get("idref")] for e in opf.findall(".//{*}itemref")]
        digital=[compact("".join(ET.fromstring(z.read(str(folder / f))).itertext()))
                 for f in chapters]
    rows=[]
    full,ep="".join(pdf_pages),"".join(digital)
    printed=list(accumulate(map(len,pdf_pages)))
    spine=list(accumulate(map(len,digital)))
    a=b=0
    for name,line,block in declarations(src):
        needle=compact(block)
        i=full.find(needle,a)
        j=ep.find(needle,b)
        if i<0 or j<0:
            raise ValueError((code,name,"PDF",i,"EPUB",j,block[:100]))
        a,b=i+len(needle),j+len(needle)
        page=bisect_right(printed,i)+1
        part=chapters[bisect_right(spine,j)]
        signature=block.rsplit(" := by",1)[0] if " := by" in block else block.partition(" :=\n")[0]
        signature=" ".join(signature.split())
        rows.append((name,line,page,part,signature))
    assert audited and audited==[r[0] for r in rows]
    out=[f"# {code} · Proof index","",
         f"All {len(rows)} named theorem and lemma bodies below occur in full in both reading editions, in Lean source order. "
         "Select a name for the code or the page number for the printed proof. "
         "The last column gives the file in the EPUB spine.","",
         "Signatures use the local notation and variables of the linked section. "
         "The [Lean audit](axioms.txt) records the dependencies of each declaration. "
         "Text identity checks do not establish that all informal arguments have been formalized.","",
         "| Lean 4 declaration and local hypotheses | PDF | EPUB |","| --- | ---: | --- |"]
    for name,line,page,part,sig in rows:
        cell=escape(sig).replace("|","&#124;")
        out.append(f"| [{name}]({path.name}#L{line})<br><code>{cell}</code> | "
                   f"[{page}]({code}.pdf#page={page}) | `{part}` |")
    index = dest / "proofs.md"
    generated = "\n".join(out)+"\n"
    if write:
        index.write_text(generated,encoding="utf-8")
    elif index.is_file() and index.read_text(encoding="utf-8").startswith(f"# {code} · Proof index\n"):
        assert index.read_text(encoding="utf-8")==generated, f"Stale proof index in {code}"
    return len(rows)


if __name__=="__main__":
    # Editions with their own editorial index can use the same checks without
    # losing the English statements and explanatory notes in that index.
    if not __debug__:
        raise RuntimeError("Run proof checks without Python optimization")
    for dest in sorted((Path(__file__).resolve().parents[1]/"curriculum/06-research").glob("*/axioms.txt")):
        print(dest.parent.name,proof_index(dest.parent))
