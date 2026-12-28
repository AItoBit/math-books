# F18 · O-Minimality and Diophantine Geometry

**DRAFT** · Research mathematics · English · 153 of 400 PDF pages · 26 chapters

[PDF](F18.pdf) · [EPUB](F18.epub) · [Illustrated HTML](F18.html) · [Verso and Lean 4](F18.lean) · [Exercise and proof audit](STATUS.md) · [Research catalog](../)

At height 15 the closed parabola arc from zero to one has five rational points. At height 16 two more appear. What forces the jump, and why does the Pila–Wilkie theorem allow so many points on such a simple curve?

The book starts with a finite observation problem and a certified rational search. A second strand follows a determinant from a triangle on the parabola to a polynomial cover of a smooth chart. The two arguments meet when we need a uniform bound for isolated intersections. The last chapters ask what changes for families, algebraic coordinates, torsion and modular parameters.

## Routes through the book

| Route | Chapters | Question to keep in view |
|---|---|---|
| Definability | 1, 8–9, 11–14, 20, 23 | Which bounds can be chosen before the fiber is known? |
| Height searches | 2–7, 15–17 | What certifies that an enumeration has neither omissions nor repeats? |
| Determinant method | 10, 17–20, 23 | How can an upper bound on area force an exact equation? |
| Arithmetic applications | 20–26 | What additional input turns an orbit into distinct points of controlled height? |

F8 **Model Theory** provides formulas and definable families. G7 **Algebraic Varieties** supplies polynomial loci and dimension. T7 **Modular Forms** supplies the upper half-plane and the modular function in the later chapters. The introduction lists the calculus and algebra prerequisites.

The illustrated editions add [notes on reading the proofs](reading.md), [26 case studies](studies.md), twelve diagrams, a [guide to proof methods](guide.tsv) and a [glossary](glossary.tsv). Read the problem before following its solution link. The [proof index](proofs.md) connects each checked declaration to its printed page and its EPUB chapter. The [source audit](axioms.txt) identifies the exact input. See the [editorial plan](PLAN.md) and [outstanding proof obligations](STATUS.md) for the limits of this edition.

## Reproduce the edition

Use the repository's [pinned toolchain](../../../lean-toolchain) with Lean on PATH, Python 3.11 or later, PyMuPDF, ReportLab, NumPy, matplotlib, DejaVu fonts and XeLaTeX with the packages in [layout.tex](layout.tex). Run from the repository root with Python assertions enabled.

```sh
python3 curriculum/06-research/F18/check.py
python3 curriculum/06-research/F18/examples.py
python3 tools/research_editions.py F18
python3 tools/research_proofs.py
python3 tools/build.py
```

The first command checks the existing edition. After editing the [authoring module](../../../MathBooks/Research/F18.lean), run the third command first to refresh the reading copy and report. That command regenerates the PDF, EPUB, HTML, proof and exercise records and the research catalog. The final command builds the whole site. Open `.lake/build/literate-html/MathBooks/Research/F18/index.html` for native Verso and `.lake/build/literate-html/read/research/f18/index.html` for the chapter reader. The [manifest](edition.json) identifies the files in this build. Different font and TeX installations can affect pagination.

Corrections are welcome on [PR 76](https://github.com/AItoBit/math-books/pull/76). Include the chapter, statement or page, and a counterexample or corrected argument when available.
