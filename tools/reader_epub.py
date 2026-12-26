"""Reflowable EPUB 3 from the same chapter fragments as the browser reader."""
from html import escape
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urljoin, urlsplit
from uuid import NAMESPACE_URL, uuid5
import warnings
from xml.etree import ElementTree as ET
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile, ZipInfo

SITE = "https://aitobit.github.io/math-books/"
XML = '<?xml version="1.0" encoding="UTF-8"?>\n'
CONTAINER = XML + """<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">
<rootfiles><rootfile full-path="EPUB/package.opf" media-type="application/oebps-package+xml"/></rootfiles>
</container>"""
CSS = """
body {font:1em/1.5 serif; margin:4%}
h1,h2,h3,h4,.label,.eyebrow {font-family:sans-serif; line-height:1.24}
h1,h2,h3,h4,.label,.eyebrow {page-break-after:avoid}
h1 {font-size:1.65em; margin:0 0 1.15em}
h2 {font-size:1.35em}
h3 {font-size:1.15em}
.eyebrow {font-size:.82em; text-transform:uppercase; letter-spacing:.08em}
a {text-decoration:underline}
nav ol {list-style:none; padding-left:0}
nav li {margin:.45em 0}
figure {text-align:center; margin:1.3em 0; page-break-inside:avoid}
img {max-width:100%; height:auto}
figure img {width:100%}
figcaption {font-size:.9em; font-style:italic; margin-top:.5em}
.cover {text-align:center; margin:0}
.cover img {width:100%; max-height:96vh; object-fit:contain}
.panel {margin:1em 0; padding-left:.8em; border-left:.13em solid #598985}
.label {font-weight:bold; margin:0 0 .45em}
.panel p {margin:.4em 0}
code,pre {font-family:monospace; overflow-wrap:anywhere; word-wrap:break-word}
pre {white-space:pre-wrap; font-size:.82em; line-height:1.4; margin:.6em 0; tab-size:2}
math[display="block"] {display:block; text-align:center; margin:1em auto}
table {border-collapse:collapse; font-size:.9em}
th,td {border-bottom:1px solid #999; padding:.3em}
"""

# Render offline at build time. Keep KaTeX's TeX annotation for accessible source.
RENDER = """
const katex = require(process.argv[1]);
const items = JSON.parse(require("fs").readFileSync(0, "utf8"));
process.stdout.write(JSON.stringify(items.map(([tex, displayMode]) => {
  try {
    const result = katex.renderToString(tex, {output:"mathml", displayMode, throwOnError:false});
    return result.includes("<math ") ? result : null;
  } catch { return null; }
})));
"""

# KaTeX can emit a row of letters inside <mo> for a word operator such
# as \bmod. MathML operator tokens require text, not a nested expression.
_WORD_OPERATOR = re.compile(
    r'(<mo\b[^>]*>)<mrow>((?:<mi mathvariant="normal">[a-zA-Z]</mi>)+)</mrow></mo>'
)


def _typeset(root, items):
    if not items:
        return {}
    try:
        result = subprocess.run(
            ["node", "-e", RENDER, str((root / "katex/katex.js").resolve())],
            input=json.dumps(items), capture_output=True, check=True, encoding="utf-8",
        )
        values = json.loads(result.stdout)
    except (OSError, subprocess.CalledProcessError, ValueError) as err:
        warnings.warn(f"KaTeX unavailable, keeping TeX source ({err})")
        values = [None] * len(items)
    rendered = {}
    for key, value in zip(items, values, strict=True):
        if value:
            value = _WORD_OPERATOR.sub(
                lambda m: m[1] + re.sub(r"<[^>]*>", "", m[2]) + "</mo>", value
            )
            try:
                ET.fromstring(value)
            except ET.ParseError:
                value = None
        rendered[key] = value or f"<code>{escape(key[0])}</code>"
    return rendered


class _Fragment(HTMLParser):
    """Keep reading order and meaningful XHTML, without Verso's controls or script hooks."""

    tags = set(("p a strong em b i blockquote ol ul li code pre h2 h3 h4 h5 h6 "
                "dl dt dd sup sub figure figcaption div section aside table thead "
                "tbody tr th td caption kbd samp small mark abbr cite q var").split())
    void = set("area base br col embed hr img input link meta param source track wbr".split())

    def __init__(self, source, root, module, images):
        super().__init__(convert_charrefs=True)
        self.root, self.module, self.images = root, module, images
        self.parts, self.stack = [], []
        self.formula = None
        self.skip = 0
        self.feed(source)
        self.close()
        if self.stack or self.formula is not None or self.skip:
            raise ValueError(f"{module}: unbalanced HTML in reading fragment")

    def _image(self, attrs):
        path = unquote(urlsplit(attrs["src"]).path)
        src = (self.root / path).resolve()
        if src.suffix.lower() != ".svg" or not src.is_relative_to(self.root.resolve()):
            raise ValueError(f"{self.module}: unexpected illustration path {path}")
        if src not in self.images:
            self.images[src] = f"figure-{len(self.images) + 1}.svg"
        alt = escape(attrs.get("alt", "Illustration"))
        self.parts.append(f'<img src="{self.images[src]}" alt="{alt}"/>')

    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        if self.skip or tag in {"script", "style", "button", "svg", "template"}:
            if tag not in self.void:
                self.skip += 1
            return
        if tag in self.void:
            if tag == "img":
                self._image(attrs)
            elif tag in {"br", "hr", "wbr"}:
                self.parts.append(f"<{tag}/>")
            return
        classes = attrs.get("class", "").split()
        opening = closing = ""
        if tag == "code" and "math" in classes:
            self.formula = []
            self.display = "display" in classes
        elif tag == "details":
            opening, closing = '<div class="panel">', "</div>"
        elif tag == "summary":
            opening, closing = '<div class="label">', "</div>"
        elif tag == "a":
            raw = attrs.get("href", "")
            base = f"{SITE}MathBooks/{self.module}/" if raw.startswith(("#", "?")) else SITE
            url = urljoin(base, raw)
            if raw and urlsplit(url).scheme in {"http", "https", "mailto"}:
                opening, closing = f'<a href="{escape(url)}">', "</a>"
        elif tag in self.tags:
            extra = ""
            if tag in {"td", "th", "ol"}:
                for key in ("colspan", "rowspan") if tag != "ol" else ("start",):
                    if attrs.get(key, "").isdigit():
                        extra += f' {key}="{attrs[key]}"'
            opening, closing = f"<{tag}{extra}>", f"</{tag}>"
        self.stack.append((tag, closing))
        if opening:
            self.parts.append(opening)

    def handle_endtag(self, tag):
        if tag in self.void:
            return
        if self.skip:
            self.skip -= 1
            return
        if not self.stack or self.stack[-1][0] != tag:
            raise ValueError(f"{self.module}: mismatched </{tag}> in reading fragment")
        if tag == "code" and self.formula is not None:
            self.parts.append(("".join(self.formula), self.display))
            self.formula = None
        _, close = self.stack.pop()
        if close:
            self.parts.append(close)

    def handle_data(self, data):
        if self.skip:
            return
        if self.formula is not None:
            self.formula.append(data)
        else:
            self.parts.append(escape(data, quote=False))


def _page(title, body):
    return XML + f"""<!DOCTYPE html>
<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops"
      xml:lang="en" lang="en"><head><title>{escape(title)}</title>
<link rel="stylesheet" type="text/css" href="book.css"/></head><body>{body}</body></html>"""


def write_epub(dest: Path, root: Path, module: str, title: str, intro: str,
               chapters: list[tuple[str, str]], cover: str):
    """Package one English volume with a cover, navigation, figures and all proofs."""
    images = {}
    sections = [("Introduction", intro), *chapters]
    pages = [_Fragment(fragment, root, module, images).parts for _, fragment in sections]
    keys = list(dict.fromkeys(t for page in pages for t in page if isinstance(t, tuple)))
    typeset = _typeset(root, keys)
    uid = uuid5(NAMESPACE_URL, SITE + f"MathBooks/{module}/").urn
    files = {}
    manifest, spine = [], []

    def add(name, content, media="application/xhtml+xml", properties=""):
        if media != "text/css":
            ET.fromstring(content)
        if media == "application/xhtml+xml" and "<math " in content:
            properties = (properties + " mathml").strip()
        attr = f' properties="{properties}"' if properties else ""
        ident = name.replace(".", "-")
        manifest.append(f'<item id="{ident}" href="{name}" media-type="{media}"{attr}/>')
        if media == "application/xhtml+xml":
            spine.append(f'<itemref idref="{ident}"/>')
        files["EPUB/" + name] = content

    add("book.css", CSS, "text/css")
    add("cover.svg", cover, "image/svg+xml", "cover-image")
    for path, name in images.items():
        add(name, path.read_bytes(), "image/svg+xml")
    add("cover.xhtml", _page(title, '<div class="cover" epub:type="cover">'
                            f'<img src="cover.svg" alt="{escape(title)}"/></div>'))
    toc = "".join(f'<li><a href="part-{i}.xhtml">'
                  f'{str(i) + ". " if i else ""}{escape(heading)}</a></li>'
                  for i, (heading, _) in enumerate(sections))
    add("nav.xhtml", _page(title, f'<nav epub:type="toc" id="toc"><h1>{escape(title)}</h1>'
                           f'<ol>{toc}</ol></nav>'), properties="nav")
    for i, ((heading, _), page) in enumerate(zip(sections, pages)):
        body = "".join(typeset[t] if isinstance(t, tuple) else t for t in page)
        label = f"Chapter {i}" if i else "Introduction"
        headline = heading if i else title
        add(f"part-{i}.xhtml", _page(headline, f'<p class="eyebrow">{label}</p>'
                                   f'<h1>{escape(headline)}</h1>{body}'))

    files["EPUB/package.opf"] = XML + f"""<package xmlns="http://www.idpf.org/2007/opf"
    version="3.0" unique-identifier="book-id" xml:lang="en">
<metadata xmlns:dc="http://purl.org/dc/elements/1.1/">
<dc:identifier id="book-id">{uid}</dc:identifier><dc:title>{escape(title)}</dc:title>
<dc:language>en</dc:language><meta property="dcterms:modified">2026-01-01T00:00:00Z</meta>
</metadata><manifest>{''.join(manifest)}</manifest><spine>{''.join(spine)}</spine></package>"""
    dest.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(dest, "w") as archive:
        # ZipInfo's fixed timestamp keeps rebuilds independent of the host clock.
        for path, data in [("mimetype", "application/epub+zip"),
                           ("META-INF/container.xml", CONTAINER), *files.items()]:
            entry = ZipInfo(path)
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            entry.compress_type = ZIP_STORED if path == "mimetype" else ZIP_DEFLATED
            archive.writestr(entry, data)
