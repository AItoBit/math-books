"""Export the C37 Verso text, code and vector illustrations as fixed-layout XeLaTeX."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="build directory outside the source tree")
parser.add_argument("--tools", type=Path, default=Path("tools/research_inline"))
args = parser.parse_args()
dest = args.output.resolve()
tools = args.tools.resolve()
fonts = Path(os.environ.get("RESEARCH_FONTS", "/usr/share/fonts/truetype")).resolve()
dest.mkdir(exist_ok=True, parents=True)
(dest / "fonts").mkdir(exist_ok=True)
paths = {}
for entry in (tools / "fonts.sha256").read_text().splitlines():
    sha, name = entry.split()
    file = fonts / name
    if hashlib.sha256(file.read_bytes()).hexdigest() != sha:
        raise ValueError("Font does not match the print edition: " + name)
    paths[file.stem] = file.name
    shutil.copyfile(file, dest / "fonts" / file.name)

sys.path.insert(0, str(tools))
sys.argv[1:] = ["C37"]
import printbook as pb
from config import src, destination

# The illustrated renderer copies the canonical file when imported.
# Guard local edits to the book first.
copy = destination / "C37.lean"
if copy.exists() and copy.read_bytes() != src.read_bytes():
    raise ValueError("The local and canonical C37 sources differ")
import build

font = dict(Serif="Lora_400Regular", Title="Lora_700Bold",
            Sans="IBMPlexSans_400Regular", Bold="IBMPlexSans_700Bold",
            Extra="DejaVuSans", Mono="DejaVuSansMono", Math="DejaVuMathTeXGyre")
factor = pb.scale
header = r"""\documentclass{article}
\usepackage[paperwidth=WIDTHbp,paperheight=HEIGHTbp,margin=0pt]{geometry}
\usepackage{xcolor,pict2e}
\usepackage[unicode,hidelinks]{hyperref}
\hypersetup{pdftitle={C37 / Reinforcement Learning},pdfauthor={AItoBit}}
\pagestyle{empty}\setlength{\parindent}{0pt}\setlength{\topskip}{0pt}
\setlength{\unitlength}{SCALEbp}
\newcommand{\Ink}[1]{\color[HTML]{#1}}
\newcommand{\Run}[5]{\put(#1,#2){\Ink{#3}\csname Face#4\endcsname #5}}
"""
header = header.replace("WIDTH", str(round(pb.W*factor,5))).replace("HEIGHT", str(round(pb.H*factor,5)))
header = header.replace("SCALE", str(factor))
special = set("#$%&_{}~^" + chr(92))


def escape(s):
    return "".join((r"\char" + str(ord(c)) + "{}") if c in special else
                   (r"\ " if c == " " else c) for c in s)


def rgb(c):
    return "".join(f"{round(x*255):02X}" for x in (c.red, c.green, c.blue))


def point(x, y):
    return f"{x:.3f},{y-pb.H:.3f}"


class TexPages:
    """Use the same measured lines as the illustrated print edition."""

    def __init__(self, *args, **kwargs):
        self.faces = {}
        self.lines = []
        self.n = 1

    def setAuthor(self, *args): pass
    def setTitle(self, *args): pass
    def scale(self, *args): pass
    def getPageNumber(self): return self.n
    def setFillColor(self, c): self.fill = rgb(c)
    def setStrokeColor(self, c): self.ink = rgb(c)
    def setLineWidth(self, w): self.width = w
    def setFont(self, name, size):
        key = (paths[font[name]], round(size*factor, 5))
        self.face = self.faces.setdefault(key, len(self.faces))

    def bookmarkPage(self, label):
        self.lines.append(r"\noindent\begin{picture}(0,0)%")
        self.lines.append(r"\put(0,0){\hypertarget{" + label + r"}{}}")

    def addOutlineEntry(self, title, label, level):
        self.lines.append(r"\put(0,0){\pdfbookmark[0]{" + title + "}{outline" + label + "}}")

    def drawString(self, x, y, text):
        self.lines.append(rf"\Run{{{x:.3f}}}{{{y-pb.H:.3f}}}{{{self.fill}}}{{{self.face}}}{{{escape(text)}}}")

    def rect(self, x, y, w, h, **kw):
        self.lines.append(rf"\put({point(x,y)}){{\Ink{{{self.fill}}}\rule{{{w:.4f}\unitlength}}{{{h:.4f}\unitlength}}}}")

    def circle(self, x, y, radius, **kw):
        self.lines.append(rf"\put({point(x,y)}){{\Ink{{{self.fill}}}\circle*{{{2*radius}}}}}")

    def line(self, x, y, a, b):
        self.lines.append(rf"{{\Ink{{{self.ink}}}\linethickness{{{self.width}\unitlength}}\Line({point(x,y)})({point(a,b)})}}")

    def hit(self, box, action):
        x, y, a, b = box
        width, height = (a-x)*factor, (b-y)*factor
        ann = (rf"\special{{pdf:ann width {width:.4f}bp height {height:.4f}bp depth 0bp "
               rf"<< /Subtype /Link /Border [0 0 0] /A << {action} >> >>}}")
        self.lines.append(rf"\put({point(x,y)}){{{ann}}}")

    def linkRect(self, text, label, box, **kw):
        self.hit(box, f"/S /GoTo /D ({label})")

    def linkURL(self, url, box, **kw):
        if not re.fullmatch(r"https://[A-Za-z0-9/._~-]+", url):
            raise ValueError(url)
        self.hit(box, f"/S /URI /URI ({url})".replace("~", r"\string~"))

    def showPage(self):
        self.lines.append(r"\end{picture}\par\newpage")
        self.n += 1

    def save(self):
        declarations = [
            rf'\expandafter\font\csname Face{key}\endcsname="[fonts/{name}]:-liga;-kern" at {size}bp'
            for (name, size), key in self.faces.items()]
        tex = [header] + declarations + [r"\begin{document}"] + [s+'%' for s in self.lines] + [r"\end{document}", ""]
        (dest/"C37.tex").write_bytes("\n".join(tex).encode("utf-8"))


pb.canvas.Canvas = TexPages
starts, count = pb.render(build.chapters)
print(f"Exported {count} pages from {len(starts)} sections to {dest}")
