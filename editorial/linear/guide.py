"""Build the Spanish companion with Pandoc and pdfLaTeX."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json
import os
import re
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREAMBLE = r"""
\documentclass[a4paper,11pt]{article}
\usepackage[margin=26mm,headheight=15pt]{geometry}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern,amsmath,amssymb,xcolor,booktabs,array,fancyhdr}
\definecolor{sea}{HTML}{07665D}
\definecolor{ink}{HTML}{192F43}
\usepackage[colorlinks,linkcolor=sea,urlcolor=sea,pdftitle={Cinco ecuaciones y ocho incógnitas}]{hyperref}
\usepackage{bookmark}
\pagestyle{fancy}\fancyhf{}
\fancyhead[L]{\sffamily\small AItoBit\quad / \quad Álgebra lineal}
\fancyhead[R]{\sffamily\small\color{sea}A1\quad / \quad Capítulos 4 y 17}
\fancyfoot[L]{\sffamily\small Guía de estudio\quad / \quad Lean 4}
\fancyfoot[R]{\sffamily\thepage}
\setlength{\parindent}{0pt}\setlength{\parskip}{5pt}
\setlength{\emergencystretch}{3em}
\newcommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\setcounter{secnumdepth}{0}
\begin{document}\color{ink}
{\sffamily\bfseries\huge Cinco ecuaciones y ocho incógnitas\par}
{\sffamily\large\color{sea} De la eliminación al teorema de rango y nulidad\par}
{\small Las páginas citadas remiten a la edición inglesa de 749 páginas. Los enlaces en verde abren el código o la lectura correspondiente.}
"""


def check():
    text = (HERE/"Guia.md").read_text(encoding="utf-8")
    doc = json.loads((ROOT/"Year 1/Semester 1/linear-algebra/verification.json").read_text(encoding="utf-8"))
    expected = {k:v["line"] for k,v in doc["declarations"].items() if v["chapter"] in (4,17)}
    actual = {name:int(n) for name,n in re.findall(r"\[\x60(\w+)\x60\]\([^)]*LinearAlgebra\.lean#L(\d+)\)",text)}
    if expected != actual:
        raise ValueError("Guide and source lines no longer match")


if __name__ == "__main__":
    check()
    os.environ.setdefault("SOURCE_DATE_EPOCH", "1798416000")
    md = HERE/"Guia.md"
    body = run(["pandoc",str(md),"-t","latex","--wrap=none"],check=True,capture_output=True,encoding="utf-8").stdout
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder/"guide.tex").write_text(PREAMBLE+body+"\n\\end{document}\n",encoding="utf-8")
        for _ in range(2):
            p = run(["pdflatex","-no-shell-escape","-interaction=nonstopmode","-halt-on-error","guide.tex"],
                    cwd=tmp,capture_output=True,encoding="utf-8",errors="replace")
            if p.returncode:
                raise ValueError(p.stdout[-1300:])
        for line in (folder/"guide.log").read_text(errors="ignore").splitlines():
            if "Overfull" in line or "Missing character" in line or "Output written" in line:
                print(line)
        shutil.copyfile(folder/"guide.pdf",HERE/"Guia.pdf")
