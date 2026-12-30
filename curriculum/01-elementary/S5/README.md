# S5 · Fractions

[Illustrated PDF](S5.pdf) · [Offline web reader](S5.html) · [Reflowable EPUB](S5.epub) · [Lean and Verso manuscript](S5.lean)

A gust of wind has carried off the cutting plan for 24 kite tails. The makers know the two lengths and how much ribbon is on the roll. Can they recover the plan? Would it still work if the ribbon came in separate packets?

*A workshop for the kite festival* is an English elementary book following [S4 · Big Numbers](../../../library/01-elementary/school/S4/). Bring equal paper strips, two colors, a ruler and a few buttons. The twenty lessons lead from a first fold to an argument that only one cutting plan fits the clues. Each lesson includes an illustration and four exercises with hints and solutions.

| Chapters | Main question | Workshop |
| --- | --- | --- |
| 1–5 | What is one whole and how do we count parts of it? | Recover a length on a ruler with the zero missing. |
| 6–10 | How can we compare different names for parts of one whole? | Find the smallest denominator that puts a mark between two fifths and three sevenths. |
| 11–15 | Which pieces can we join, and what is left after a cut? | Reconstruct the width of a seam from a finished streamer. |
| 16–20 | How many pieces fit, and how large is one share? | Decide which packets can supply every kite without joining scraps. |

The web reader lets a child reveal a hint while keeping the answer folded away. In Chapter 17 the paper window shows a product as the panes with two marks. Change a row count, swap the roles of the colors and try to keep the same answer. In print the solutions follow each exercise set. The mathematical notebook follows the lessons in all three illustrated editions.

## Following a proof

The [argument map](coverage.md) connects 92 examples and general results plus 80 worked solutions to 201 Lean theorem declarations. The [declaration index](proofs.md) points to the manuscript lines and print pages. Each reference in the book leads to the main check or the code block that contains it. The [axiom report](axioms.txt) gives dependencies for every theorem.

For an example beyond computation, try the gate puzzle in Chapter 10. The declaration `gapsMeet` adds two integer gap counts with different weights. The theorem `smallestRuler` uses that identity to rule out all denominators below twelve. The notebook also distinguishes equal sharing from measuring by a given fraction and checks the reversed multiplication for each division.

Lean verifies the mathematical specifications. The correspondence of physical objects, diagrams, prose and interactive controls with those specifications requires separate review. The cutting model assumes exact lengths and no material lost to a cut.

## Rebuilding the reading copies

Use Lean 4.36.0 with Std, Python with ReportLab and PyMuPDF, Pandoc 3.9 and Tectonic. Run the following commands in this directory. The first verifies the supplied copies. The next two regenerate the illustrations and reading editions and refresh the proof maps and [manifest](edition.json).

~~~sh
python audit.py lean formats
python publish.py cover web print
python audit.py lean formats
~~~

The audit checks Lean with warnings as errors, the permitted dependencies, the assignment of every proof to its argument, the listings and internal links. It checks the 220-page print edition against the declaration locations and the web and EPUB copies against the source. Use EPUBCheck separately to validate the rebuilt EPUB.

## Native Verso and the catalogue

The S5.lean file combines the narrative, figure prompts and formal proofs. For a native rendering, place the source in MathBooks in a Lake project with the repository’s pinned Verso dependencies. Import MathBooks.S5 from MathBooks.lean, list MathBooks.S5 in literate.toml and run the following build.

~~~sh
lake build :literateHtml
~~~

Catalogue discovery and public deployment depend on the school publisher in [PR #100](https://github.com/AItoBit/math-books/pull/100). It stages the illustrated book under `read/school/s5/` and the native rendering under `MathBooks/S5/`. The files at the top of this page can also be downloaded individually.
