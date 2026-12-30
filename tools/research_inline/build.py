"""Generate all editions from Lean module documentation and check their contents."""
from pathlib import Path
import subprocess
import sys

# Edition 2 of F22 keeps its renderer and verifier with the book.
if __name__ == "__main__" and sys.argv[1:] == ["F22"]:
    root = Path(__file__).resolve().parents[2]
    folder = root / "curriculum/06-research/F22"
    (folder / "F22.lean").write_bytes((root / "MathBooks/Research/F22.lean").read_bytes())
    for step in (["check.py", "--write"], ["publish.py"], ["review.py"]):
        subprocess.run([sys.executable, str(folder / step[0]), *step[1:]], cwd=root, check=True)
    raise SystemExit(0)

import re, html, json, zipfile, hashlib
import xml.etree.ElementTree as ET
import fitz
import audit, printbook, proof_index, uuid
from printbook import diagrams
from config import code, title, target, src

source=src.read_text()
Path(code+".lean").write_bytes(src.read_bytes())
esc=html.escape

def parse():
    chunks=re.split(r'(?s)/-!\s*(.*?)\s*-/',source)
    chapters=[]
    for i,raw in enumerate(chunks[1:],1):
        if not raw.strip():continue
        if i%2==0:
            chapters[-1][1].append(("code",raw.strip()))
        else:
            for para in re.split(r'\n\s*\n',raw):
                if para.startswith("# "):
                    chapters.append((para[2:],[]))
                elif para.startswith("## "):
                    chapters[-1][1].append(("head",para[3:]))
                else:
                    assert "\n" not in para and para.count('**')%2==0, para
                    chapters[-1][1].append(("text",para))
    chapters[0][1].extend([("head","Lean preamble"),("code",chunks[0].strip())])
    assert chapters[0][0]==title
    assert [int(t.split(".")[0]) for t,_ in chapters[1:]]==list(range(1,len(chapters)))
    for i,(_,blocks) in enumerate(chapters):
        opened=False
        for k,t in blocks:
            if t.startswith("**Exercise "):
                assert not opened and t.startswith(f"**Exercise {i}.")
                opened=True
            if t.startswith("**Solution."):
                assert opened
                opened=False
        assert not opened
    return chapters

chapters=parse()

css="""
body{font:1.13em/1.65 Georgia,serif;max-width:42em;margin:0 auto;padding:1em 4% 3em;color:#142e41;background:#fffcf6}
h1{font-size:2em;line-height:1.15;letter-spacing:-.02em;margin:1.6em 0 .9em}
h2,nav,summary,.meta{font-family:system-ui,sans-serif;color:#00685e}
h2{margin:2em 0 .4em;font-size:1.2em;line-height:1.3}
h1,h2,summary{break-after:avoid}
a{color:#00685e;text-underline-offset:.18em}
p{margin:.76em 0;orphans:2;widows:2}
strong{color:#943b20}
nav ol{padding:0;list-style:none}
nav li{border-bottom:1px solid #cadbd7;padding:.46em 0}
pre{font:.81em/1.5 monospace;padding:.95em;background:#eaf5f3;color:#112e40;white-space:pre-wrap;overflow-wrap:anywhere;word-break:break-word}
.meta,summary{font-size:.75em;letter-spacing:.065em;font-weight:bold}
section{padding-top:1em;border-top:1px solid #adcac8}
summary{cursor:pointer}
details{margin:1em 0;padding:.5em .8em;border-left:.25em solid #88bdb5;background:#eaf5f3}
details pre{padding:0}
.end{margin:3em 0 1em;border-top:1px solid #adcac8;padding-top:.6em;font:.9em/1.4 system-ui,sans-serif}
@media(prefers-color-scheme:dark){body{background:#132e41;color:#edf5f6}h2,a,.meta,summary{color:#89dbce}strong{color:#f4b476}details,pre{color:#edf5f6;background:#203f54}}
"""
uid=uuid.uuid5(uuid.NAMESPACE_URL, "https://github.com/AItoBit/math-books/research/"+code).urn
xns="http://www.w3.org/1999/xhtml"
def markup(t):
    text=re.sub(r"\*\*(.+?)\*\*",r"<strong>\1</strong>",esc(t))
    return re.sub(r'\[([^]]+)\]\((https://[^)]+)\)',r'<a href="\2">\1</a>',text)

def content(i,web=False):
    t,blocks=chapters[i]
    parts=[f'<section id="part{i}"><p class="meta">{code} &#183; RESEARCH MATHEMATICS &#183; WORKING DRAFT</p><h1>{esc(t)}</h1>']
    for k,para in blocks:
        if k=='code':
            listing='<pre><code>'+esc(para)+'</code></pre>'

            parts.append(listing)
        elif k=='text':parts.append(diagrams.svg(para)+f'<p>{markup(para)}</p>')
        else:parts.append(f'<h2>{esc(para)}</h2>')
    back="#contents" if web else "nav.xhtml"
    end=f'<a href="{back}">Contents</a>'
    if i+1<len(chapters):
        href=f"#part{i+1}" if web else f"c{i+1}.xhtml"
        end+=f' &#183; <a href="{href}">Next &#8594;</a>'
    parts.append(f'<div class="end">{end}</div></section>')
    return "\n".join(parts)

def navigation(web=False):
    tag='id="contents"' if web else 'epub:type="toc" id="contents"'
    out=[f'<p class="meta">{code} &#183; RESEARCH MATHEMATICS &#183; WORKING DRAFT</p><nav {tag}><h1>{title}</h1><ol>']
    for i,(t,_) in enumerate(chapters):
        href=f"#part{i}" if web else f"c{i}.xhtml"
        out.append(f'<li><a href="{href}">{esc(t) if i else "Introduction"}</a></li>')
    return "".join(out)+"</ol></nav>"

def xhtml(t,body):
    return (f'<?xml version="1.0" encoding="utf-8"?>\n<html xmlns="{xns}" xmlns:epub="http://www.idpf.org/2007/ops" xml:lang="en" lang="en">'
            f'<head><title>{esc(t)}</title><link rel="stylesheet" type="text/css" href="book.css"/></head><body>{body}</body></html>')

def publish_draft():
    Path(code+".html").write_text('<!doctype html><html lang="en"><head><meta charset="utf-8"/>'
         '<meta name="viewport" content="width=device-width,initial-scale=1"/>'
         f'<title>{code} &#183; {title} &#183; Draft</title><style>{css}</style></head><body>'+navigation(True)+
         ''.join(content(i,True) for i in range(len(chapters)))+'</body></html>', newline='\n')
    files={"mimetype":"application/epub+zip",
        "META-INF/container.xml":'<?xml version="1.0"?><container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles><rootfile full-path="EPUB/book.opf" media-type="application/oebps-package+xml"/></rootfiles></container>',
        "EPUB/nav.xhtml":xhtml(title,navigation()),"EPUB/book.css":css}
    items=['<item id="contents" href="nav.xhtml" properties="nav" media-type="application/xhtml+xml"/>',
           '<item id="css" href="book.css" media-type="text/css"/>']
    if printbook.long_book:
        with fitz.open(code+".pdf") as pdf:
            files['EPUB/cover.png']=pdf[0].get_pixmap(matrix=fitz.Matrix(2,2)).tobytes("png")
        items.append('<item id="cover" href="cover.png" properties="cover-image" media-type="image/png"/>')
    spine=['<itemref idref="contents"/>']
    for i,(t,_) in enumerate(chapters):
        files[f'EPUB/c{i}.xhtml']=xhtml(t,content(i))
        props=' properties="svg"' if '<svg ' in files[f'EPUB/c{i}.xhtml'] else ''
        items.append(f'<item id="c{i}" href="c{i}.xhtml" media-type="application/xhtml+xml"{props}/>')
        spine.append(f'<itemref idref="c{i}"/>')
    files['EPUB/book.opf']=f'''<?xml version="1.0" encoding="utf-8"?>
<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="bookid" xml:lang="en">
<metadata xmlns:dc="http://purl.org/dc/elements/1.1/">
<dc:identifier id="bookid">{uid}</dc:identifier><dc:title>{title} ({code}, working draft)</dc:title>
<dc:creator>AItoBit / Mathematics Library</dc:creator><dc:language>en</dc:language>
<meta property="dcterms:modified">2026-12-28T00:00:00Z</meta></metadata>
<manifest>{''.join(items)}</manifest><spine>{''.join(spine)}</spine></package>'''
    with zipfile.ZipFile(code+".epub","w") as z:
        for name,data in files.items():
            info=zipfile.ZipInfo(name,(2026,12,28,0,0,0))
            info.create_system=3
            z.writestr(info,data if isinstance(data,bytes) else data.encode(),compress_type=zipfile.ZIP_STORED if name=='mimetype' else zipfile.ZIP_DEFLATED)

def plain(t):
    return re.sub(r'\[([^]]+)\]\((https://[^)]+)\)',r'\1',t).replace("**","")

def check_digital():
    web=ET.fromstring(Path(code+".html").read_text().split('>',1)[1])
    ids={n.get("id") for n in web.iter() if n.get("id")}
    assert all(a.get("href")[1:] in ids for a in web.iter("a") if a.get("href").startswith("#"))
    with zipfile.ZipFile(code+".epub") as z:
        assert not z.testzip() and z.namelist()[0]=="mimetype"
        assert z.read("mimetype")==b"application/epub+zip" and z.getinfo("mimetype").compress_type==0
        trees={name:ET.fromstring(z.read(name)) for name in z.namelist() if name.endswith((".xhtml",".xml",".opf"))}
        for node in trees.values():
            for tag in node.iter():
                ref=tag.get("href")
                if ref and not ref.startswith("https://"):assert "EPUB/"+ref in z.namelist()
        opf=trees["EPUB/book.opf"]
        manifest={n.attrib['id']:n.attrib['href'] for n in opf.findall('.//{*}item')}
        assert all("EPUB/"+href in z.namelist() for href in manifest.values())
        assert [manifest[node.get("idref")] for node in opf.findall('.//{*}itemref')]==['nav.xhtml']+[f'c{i}.xhtml' for i in range(len(chapters))]
        for i,(t,blocks) in enumerate(chapters):
            for section in (web.find(f'.//section[@id="part{i}"]'),trees[f'EPUB/c{i}.xhtml'].find('.//{*}section')):
                expected=[t]+[plain(x) if k!='code' else x for k,x in blocks]
                actual=[''.join(n.itertext()) for n in section.iter() if n.tag.split('}')[-1] in ('p','h1','h2','code') and n.get('class')!='meta']
                assert actual==expected,(t,len(actual),len(expected))

def check_print(starts,count):
    def clean(t):return re.sub(r'\s','',t)
    with fitz.open(code+".pdf") as pdf:
        assert len(pdf)==count and [x[2] for x in pdf.get_toc()]==list(range(1,starts[0]))+starts
        links=0
        for p in pdf:
            assert p.get_text().strip()
            for w in p.get_text("words"):
                assert p.rect.contains(fitz.Rect(*w[:4])),(p.number,w)
            for link in p.get_links():
                if link.get("uri"):continue
                dest=link["page"]
                dest=int(dest) if isinstance(dest,str) else dest+1
                assert 1<=dest<=count
                if p.number+1 >= starts[0]:
                    chapter=max(i for i,n in enumerate(starts) if n<=p.number+1)
                    assert dest==2+chapter//printbook.contents_size
                elif p.number:
                    assert 2<=dest<starts[0] or dest in starts
                links+=1
        toc_pages=starts[0]-2
        assert links==len(starts)+count-1+toc_pages*(toc_pages-1)
        for (t,blocks),a,b in zip(chapters,starts,starts[1:]+[count+1]):
            # Compare above the footer at the same inset for each print size.
            text_area=fitz.Rect(33,48,printbook.W-32.93,printbook.H-53.35)*printbook.scale
            body=''.join(pdf[i].get_text(clip=text_area) for i in range(a-1,b-1))
            expected=t
            for k,x in blocks:
                figure=diagrams.drawing(x)
                if figure:
                    expected+=''.join(label for _,_,label in figure[0])
                expected+=plain(x)+''.join(re.findall(r'\]\((https?://.*?)\)',x))
            assert clean(body)==clean(expected), (t,len(clean(body)),len(clean(expected)))
    return links

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

if __name__=="__main__":
    assert __debug__, "Run without Python optimization"
    a=audit.check(source)
    starts,n=printbook.render(chapters)
    publish_draft()
    check_digital()
    links=check_print(starts,n)
    exercise_count=proof_index.index(source,a,chapters)
    report={"code":code,"status":"draft","target_pdf_pages":target,"pdf_pages":n,
       "chapters":len(chapters)-1, "starts":{t:i for (t,_),i in zip(chapters,starts)},
       "pdf_internal_links":links,"solved_exercises":exercise_count,
       "lean_theorems":a["theorems"], "sha256":{f:sha(f) for f in
          (code+".lean","audit.json",code+".pdf",code+".epub",code+".html")}}
    Path('edition.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n', newline='\n')
    print(n,"PDF pages;",links,"internal links; EPUB/HTML and PDF contents matched")

