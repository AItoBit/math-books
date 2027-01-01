"""Build the English algebra study readers, PDF and EPUB from Lean sources.

The published status is intentionally selective. Lean compilation is performed
by the normal project build before this staging step.
"""
from pathlib import Path
from html import escape
from zipfile import ZipFile, ZIP_STORED, ZIP_DEFLATED
import re
import struct
import textwrap

BOOKS = [
    ("A1", "LinearAlgebraVectors2026", "Linear algebra · Vectors, systems and matrices, chapters 1–3 draft"),
    ("A2", "AdvancedLinearStudy2026", "Advanced linear algebra"),
    ("A4", "RingsStudy2026", "Rings and quotients"),
    ("A5", "GaloisStudy2026", "Galois theory through fixed fields"),
    ("A6", "ModulesStudy2026", "Modules, maps and presentations"),
    ("A7", "CommutativeAlgebraStudy2026", "Ideals and radical membership"),
    ("A8", "RepresentationsStudy2026", "Representations of finite groups"),
    ("A9", "LieStudy2026", "Lie algebras and brackets"),
    ("A10", "HomologicalStudy2026", "Exact sequences and homology"),
    ("A15", "FiniteGroupsStudy2026", "Finite group theory · selected chapters"),
]

def sections(source):
    parts = re.split(r"(/-!.*?-\/)", source, flags=re.S)
    result = []
    for part in parts:
        if part.startswith("/-!"):
            result.append([part[3:-2].strip(), ""])
        elif part.strip():
            code = re.sub(r"^import .*$", "", part, flags=re.M).strip()
            if code:
                if not result:
                    result.append(["", ""])
                result[-1][1] += code + "\n"
    return result

def xhtml(title, body):
    return ('<?xml version="1.0" encoding="utf-8"?>'
            '<html xmlns="http://www.w3.org/1999/xhtml" '
            'xmlns:epub="http://www.idpf.org/2007/ops"><head><title>'
            + escape(title) + '</title><link rel="stylesheet" href="style.css"/>'
            '</head><body>' + body + '</body></html>')

STYLE = """body{font-family:serif;line-height:1.55;max-width:60rem;margin:2em auto;padding:0 1em;color:#17333a}
h1,h2{color:#12645c} pre{white-space:pre-wrap;overflow-wrap:anywhere;font-size:.86em;background:#eef4f3;padding:1em}
a{color:#12645c} .note{font-size:.9em}"""

def prose(text):
    blocks = []
    for p in re.split(r"\n\s*\n", text):
        p = p.strip()
        if not p:
            continue
        if p.startswith("# "):
            blocks.append("<h1>" + escape(p[2:].strip()) + "</h1>")
        elif p.startswith("## "):
            blocks.append("<h2>" + escape(p[3:].strip()) + "</h2>")
        else:
            blocks.append("<p>" + escape(" ".join(p.splitlines())) + "</p>")
    return "\n".join(blocks)

def body_for(parts):
    return "\n".join(prose(p) + ("<pre><code>" + escape(c) + "</code></pre>" if c else "")
                     for p, c in parts)

def write_epub(path, title, parts, code_name):
    chapters = []
    for p, c in parts:
        if p.startswith("## ") or p.startswith("# "):
            chapters.append([])
        if not chapters:
            chapters.append([])
        chapters[-1].append((p, c))
    with ZipFile(path, "w") as z:
        z.writestr("mimetype", "application/epub+zip", compress_type=ZIP_STORED)
        def put(name, data):
            z.writestr(name, data, compress_type=ZIP_DEFLATED)
        put("META-INF/container.xml", '<?xml version="1.0"?>'
            '<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">'
            '<rootfiles><rootfile full-path="OEBPS/content.opf" '
            'media-type="application/oebps-package+xml"/></rootfiles></container>')
        put("OEBPS/style.css", STYLE)
        nav, manifest, spine = [], [], []
        for i, chapter in enumerate(chapters):
            name = f"chapter-{i}.xhtml"
            heading = chapter[0][0].splitlines()[0].lstrip("# ").strip() or title
            put("OEBPS/" + name, xhtml(heading, body_for(chapter)))
            nav.append('<li><a href="' + name + '">' + escape(heading) + '</a></li>')
            manifest.append(f'<item id="c{i}" href="{name}" media-type="application/xhtml+xml"/>')
            spine.append(f'<itemref idref="c{i}"/>')
        put("OEBPS/nav.xhtml", xhtml("Contents", '<nav epub:type="toc" id="toc"><h1>Contents</h1><ol>'
                                     + "".join(nav) + '</ol></nav>'))
        put("OEBPS/content.opf", '<?xml version="1.0" encoding="utf-8"?>'
            '<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="id">'
            '<metadata xmlns:dc="http://purl.org/dc/elements/1.1/">'
            '<dc:identifier id="id">urn:aitobit:' + code_name + '</dc:identifier>'
            '<dc:title>' + escape(title) + '</dc:title><dc:language>en</dc:language>'
            '<dc:creator>AItoBit Mathematics Series</dc:creator>'
            '<meta property="dcterms:modified">2026-12-31T00:00:00Z</meta></metadata>'
            '<manifest><item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/>'
            '<item id="css" href="style.css" media-type="text/css"/>'
            + "".join(manifest) + '</manifest><spine>' + "".join(spine) + '</spine></package>')

def font_cmap(data):
    u16 = lambda i: struct.unpack_from(">H", data, i)[0]
    u32 = lambda i: struct.unpack_from(">I", data, i)[0]
    tables = {}
    for i in range(u16(4)):
        off = 12 + i*16
        tables[data[off:off+4]] = u32(off+8)
    base = tables[b"cmap"]
    candidates = []
    for i in range(u16(base+2)):
        off = base+4+i*8
        pos = base+u32(off+4)
        if u16(pos) in (4, 12):
            candidates.append((u16(pos), pos))
    fmt, pos = max(candidates)
    if fmt == 12:
        groups = [struct.unpack_from(">III", data, pos+16+i*12)
                  for i in range(u32(pos+12))]
        return lambda c: next((g+c-a for a,b,g in groups if a <= c <= b), 0)
    count = u16(pos+6)//2
    ends = pos+14
    starts = ends+2*count+2
    deltas = starts+2*count
    offsets = deltas+2*count
    def glyph(c):
        if c > 65535:
            return 0
        for i in range(count):
            if u16(starts+2*i) <= c <= u16(ends+2*i):
                d = u16(deltas+2*i)
                o = u16(offsets+2*i)
                if not o:
                    return (c+d) & 65535
                g = u16(offsets+2*i+o+2*(c-u16(starts+2*i)))
                return ((g+d) & 65535) if g else 0
        return 0
    return glyph

def write_pdf(path, title, parts):
    fonts = [Path("/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"),
             Path("/usr/local/share/fonts/DejaVuSansMono.ttf")]
    font = next((p for p in fonts if p.exists()), None)
    if font is None:
        raise RuntimeError("DejaVuSansMono.ttf is required for Unicode PDF output")
    data = font.read_bytes()
    glyph = font_cmap(data)
    lines = [title, ""]
    for p, c in parts:
        for para in p.splitlines():
            para = para.lstrip("# ").strip()
            lines.extend(textwrap.wrap(para, 92) if para else [""])
        lines.append("")
        if c:
            for line in c.splitlines():
                lines.extend(textwrap.wrap(line, 92, replace_whitespace=False,
                                           drop_whitespace=False) or [""])
            lines.append("")
    chars = sorted(set("".join(lines)))
    if len(chars) >= 65535:
        raise ValueError("Too many distinct PDF characters")
    codes = {c: i+1 for i,c in enumerate(chars)}
    objects = []
    def add(b):
        objects.append(b if isinstance(b, bytes) else b.encode("ascii"))
        return len(objects)
    def stream(b, extra=""):
        return (f"<< /Length {len(b)} {extra} >>\nstream\n".encode("ascii")
                + b + b"\nendstream")
    add("<< /Type /Catalog /Pages 2 0 R >>")
    add("")
    add("<< /Type /Font /Subtype /Type0 /BaseFont /DejaVuSansMono /Encoding /Identity-H "
        "/DescendantFonts [4 0 R] /ToUnicode 8 0 R >>")
    add("<< /Type /Font /Subtype /CIDFontType2 /BaseFont /DejaVuSansMono "
        "/CIDSystemInfo << /Registry (Adobe) /Ordering (Identity) /Supplement 0 >> "
        "/FontDescriptor 5 0 R /DW 602 /CIDToGIDMap 7 0 R >>")
    add("<< /Type /FontDescriptor /FontName /DejaVuSansMono /Flags 33 "
        "/FontBBox [-1100 -500 2200 1400] /ItalicAngle 0 /Ascent 928 /Descent -236 "
        "/CapHeight 729 /StemV 80 /FontFile2 6 0 R >>")
    add(stream(data, f"/Length1 {len(data)}"))
    gids = [0] + [glyph(ord(c)) for c in chars]
    add(stream(b"".join(struct.pack(">H", g) for g in gids)))
    cmap = ["/CIDInit /ProcSet findresource begin 12 dict begin begincmap",
            "/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def",
            "/CMapName /Unicode def /CMapType 2 def",
            "1 begincodespacerange <0000> <FFFF> endcodespacerange"]
    for start in range(0, len(chars), 100):
        batch = chars[start:start+100]
        cmap.append(f"{len(batch)} beginbfchar")
        for c in batch:
            cmap.append(f"<{codes[c]:04X}> <{c.encode('utf-16-be').hex().upper()}>")
        cmap.append("endbfchar")
    cmap.append("endcmap CMapName currentdict /CMap defineresource pop end end")
    add(stream("\n".join(cmap).encode("ascii")))
    pages = []
    for start in range(0, len(lines), 54):
        page_lines = lines[start:start+54]
        cmds = ["BT /F1 9 Tf 12 TL 48 790 Td"]
        for line in page_lines:
            encoded = "".join(f"{codes[c]:04X}" for c in line)
            cmds.append("<" + encoded + "> Tj T*")
        cmds.append("ET")
        content = add(stream("\n".join(cmds).encode("ascii")))
        page = add(f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 595 842] "
                   f"/Resources << /Font << /F1 3 0 R >> >> /Contents {content} 0 R >>")
        pages.append(page)
    objects[1] = (f"<< /Type /Pages /Count {len(pages)} /Kids ["
                  + " ".join(f"{n} 0 R" for n in pages) + "] >>").encode("ascii")
    out = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
    offsets = [0]
    for i, obj in enumerate(objects, 1):
        offsets.append(len(out))
        out.extend(f"{i} 0 obj\n".encode("ascii") + obj + b"\nendobj\n")
    xref = len(out)
    out.extend(f"xref\n0 {len(offsets)}\n0000000000 65535 f \n".encode("ascii"))
    for offset in offsets[1:]:
        out.extend(f"{offset:010d} 00000 n \n".encode("ascii"))
    out.extend(f"trailer << /Size {len(offsets)} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF\n".encode("ascii"))
    path.write_bytes(out)

def stage(root, out):
    target = out / "read" / "algebra-2026"
    target.mkdir(parents=True, exist_ok=True)
    links = []
    for volume, module, title in BOOKS:
        source = (root / "MathBooks" / (module + ".lean")).read_text(encoding="utf-8")
        parts = sections(source)
        folder = target / volume
        folder.mkdir(exist_ok=True)
        (folder / (module + ".lean")).write_text(source, encoding="utf-8")
        write_epub(folder / (module + ".epub"), title, parts, module)
        write_pdf(folder / (module + ".pdf"), title, parts)
        body = ('<p><a href="../../../MathBooks/' + module + '/">Verso</a> · '
                '<a href="' + module + '.pdf">PDF</a> · <a href="' + module + '.epub">EPUB</a> · '
                '<a href="' + module + '.lean">Lean 4</a></p>' + body_for(parts))
        (folder / "index.html").write_text('<!doctype html><meta charset="utf-8"><style>'
            + STYLE + '</style><body>' + body + '</body>', encoding="utf-8")
        links.append('<li><a href="' + volume + '/">' + volume + ' · ' + escape(title) + '</a></li>')
    (target / "index.html").write_text('<!doctype html><meta charset="utf-8"><style>'
        + STYLE + '</style><h1>Algebra study editions</h1><p>Selective editions with Lean 4 proofs.</p><ul>'
        + "".join(links) + '</ul>', encoding="utf-8")
