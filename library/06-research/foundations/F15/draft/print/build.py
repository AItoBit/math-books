"""Rebuild the historical sourcebook in an isolated work directory."""
from pathlib import Path
from shutil import copy2
from subprocess import run
from tempfile import TemporaryDirectory
import fitz
root = Path(__file__).resolve().parent
proofs = root.parent / 'proofs'
with TemporaryDirectory() as tmp:
    d = Path(tmp)
    for name in ('*.tex', '212a.pdf', '224a.pdf', 'cover.pdf', 'labs.txt', 'make.py'):
        for p in root.glob(name):
            copy2(p, d)
    copy2(proofs / 'History.lean', d)
    copy2(root.parent / 'lean-toolchain', d)
    run(['python3','make.py'], cwd=d, check=True)
    for _ in range(3):
        run(['xelatex','-halt-on-error','-interaction=nonstopmode','book.tex'], cwd=d, check=True)
    with fitz.open(d/'book.pdf') as pdf:
        if len(pdf)!=400 or any('??' in p.get_text() or not p.get_text().strip() for p in pdf):
            raise ValueError('Check page count, text and references')
    copy2(d/'book.pdf',root/'F15.pdf')
    copy2(d/'axioms.txt',proofs/'axioms.txt')
