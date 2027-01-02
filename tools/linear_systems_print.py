"""Typeset the Lean listing using the embedded-font method in algebra_study.py."""
from pathlib import Path
import csv
import struct
import textwrap


def print_book(path, parts, font_cmap):
    fonts = [Path("/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"),
             Path("/usr/local/share/fonts/DejaVuSansMono.ttf")]
    font = next((p for p in fonts if p.exists()), None)
    if font is None:
        raise RuntimeError("DejaVuSansMono.ttf is required for Unicode PDF output")
    data = font.read_bytes()
    glyph = font_cmap(data)
    # Each tuple carries its style, baseline and original text.
    sheets = [[]]
    y = 767
    code_lines = []
    landmarks = []
    proof_pages = {}
    jumps = {}
    def room(height):
        nonlocal y
        if y - height < 55:
            sheets.append([])
            y = 767
    def line(style, value, leading):
        nonlocal y
        room(leading)
        sheets[-1].append((style, y, value))
        y -= leading

    for p, code in parts:
        for para in p.split("\n\n"):
            para = " ".join(para.split())
            if not para:
                continue
            if para.startswith("# "):
                line("label", "G R A D U A T E   /   P R O O F   C O M P A N I O N", 28)
                line("title", para[2:], 54)
            elif para.startswith("## "):
                lines = textwrap.wrap(para[3:], 47)
                room(130 + 23*len(lines))
                if sheets[-1]:
                    y -= 13
                landmarks.append((para[3:], len(sheets) - 1, y + 24))
                for title in lines:
                    line("section", title, 23)
                y -= 5
            else:
                lines = textwrap.wrap(para, 84, break_long_words=False)
                room(16*len(lines))
                for row in lines:
                    line("text", row, 15)
                y -= 8
        for block in code.strip().split("\n\n"):
            if not block:
                continue
            lines = block.splitlines()
            room(min(650, 11.6*len(lines)+15))
            for row in lines:
                if len(row) > 102:
                    raise ValueError(f"Oversized Lean line: {row}")
                code_lines.append(row)
                line("code", row, 11.6)
                if row.startswith(("theorem ", "lemma ")):
                    proof_pages[row.split()[1]] = len(sheets) - 1
            y -= 7
        y -= 7
    # Resolve each entry after pagination so that edits can move the proofs.
    expected = [l.strip() for _, c in parts for l in c.splitlines() if l.strip()]
    if expected != [l.strip() for l in code_lines if l.strip()]:
        raise ValueError("A Lean line did not reach the PDF")
    with path.with_name("targets.csv").open(encoding="utf-8", newline="") as src:
        exercises = [r for r in csv.DictReader(src) if r["kind"] == "Exercise"
                     and r["status"] in {"solution", "partial"}]
    for i, row in enumerate(exercises):
        if i % 28 == 0:
            sheets.append([])
            y = 752
            label = "Worked exercise index" if i == 0 else "Worked exercise index (continued)"
            landmarks.append((label, len(sheets)-1, y + 24))
            line("section", label, 30)
            line("text", "Select an entry to open its first proof. Page numbers refer to this edition.", 32)
        name = row["declarations"].split()[0]
        dest = proof_pages[name]
        entry = "Exercise " + row["number"] + ("   (partial)" if row["status"] == "partial" else "")
        jumps.setdefault(len(sheets)-1, []).append((y, dest))
        line("index", (entry, name, dest+1), 22)
    chars = sorted(set("".join(code_lines)))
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
    # Preserve mathematical symbols in ToUnicode. Draw a raised perpendicular
    # for the orthogonal-complement glyph if the font has no Canadian syllabics.
    gids = [0] + [glyph(ord(c)) or (glyph(ord("⊥")) if c == "ᗮ" else 0) for c in chars]
    missing = [c for c, gid in zip(chars, gids[1:]) if not gid]
    if missing:
        raise ValueError(f"PDF code font needs alternate glyphs: {missing}")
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
    regular = add("<< /Type /Font /Subtype /Type1 /BaseFont /Times-Roman /Encoding /WinAnsiEncoding >>")
    bold = add("<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>")
    pages = []
    ink, sea, muted = "0.07 0.18 0.24", "0.02 0.36 0.35", "0.29 0.40 0.44"
    def words(value, x, y, size, face, color):
        token = value.replace("−", "-").encode("cp1252").hex()
        return f"BT {color} rg /{face} {size} Tf {x} {y:.2f} Td <{token}> Tj ET"
    for number, sheet in enumerate(sheets, 1):
        cmds = [words("AItoBit   /   MATHEMATICS", 46, 801, 8, "B", sea),
                words("LINEAR SYSTEMS IN LEAN", 440, 801, 8, "B", muted),
                f"{sea} rg 46 790 503 1 re f",
                words("STUDY EDITION     /     SELECTED RESULTS", 46, 32, 8, "B", muted),
                words(str(number), 528, 32, 9, "B", sea)]
        for kind, at, value in sheet:
            if kind == "index":
                entry, name, dest = value
                cmds.extend([words(entry, 46, at, 10, "B", sea), words(name, 208, at, 10, "R", ink),
                             words(str(dest), 522, at, 10, "B", muted)])
            elif kind == "code":
                encoded = "".join(f"{codes[c]:04X}" for c in value)
                cmds.append(f"0.94 0.97 0.97 rg 46 {at-3:.2f} 503 11.8 re f")
                color = sea if value.startswith(("theorem ", "def ", "noncomputable def ")) else ink
                cmds.append(f"BT {color} rg /F1 7.9 Tf 53 {at:.2f} Td <{encoded}> Tj ET")
            else:
                size, face, color = {"title": (33, "B", ink), "section": (17, "B", sea),
                                     "label": (9, "B", sea), "text": (11.8, "R", ink)}[kind]
                cmds.append(words(value, 46, at, size, face, color))
        content = add(stream("\n".join(cmds).encode("ascii")))
        links = " ".join(
            f"<< /Type /Annot /Subtype /Link /Rect [45 {at-4} 548 {at+12}] /Border [0 0 0] "
            f"/Dest [{pages[dest]} 0 R /Fit] >>" for at, dest in jumps.get(number-1, [])
        )
        page = add(f"<< /Type /Page /Annots [{links}] /Parent 2 0 R /MediaBox [0 0 595 842] "
                   f"/Resources << /Font << /F1 3 0 R /R {regular} 0 R /B {bold} 0 R >> >> "
                   f"/Contents {content} 0 R >>")
        pages.append(page)
    root = add("")
    for index, (title, dest, y) in enumerate(landmarks):
        label = ("\ufeff" + title).encode("utf-16-be").hex()
        ref = root + index + 1
        prev = f"/Prev {ref-1} 0 R " if index else ""
        nxt = f"/Next {ref+1} 0 R " if index+1 < len(landmarks) else ""
        add(f"<< /Title <{label}> /Parent {root} 0 R {prev}{nxt}"
            f"/Dest [{pages[dest]} 0 R /XYZ null {y:.2f} null] >>")
    objects[root-1] = (f"<< /Type /Outlines /First {root+1} 0 R /Last {root+len(landmarks)} 0 R "
                       f"/Count {len(landmarks)} >>").encode("ascii")
    objects[0] = (f"<< /Type /Catalog /Pages 2 0 R /Outlines {root} 0 R >>").encode("ascii")
    print(f"PDF bookmarks: {len(landmarks)}, indexed exercises: {len(exercises)}")
    print(f"Linear Systems PDF: {len(pages)} pages and {len(code_lines)} code lines")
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

