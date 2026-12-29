# A28 · Tensor Rank

**Decompositions, obstructions and degenerations**

[PDF](A28.pdf) · [EPUB](A28.epub) · [Offline HTML](A28.html) · [Lean 4 with Verso](A28.lean) · [Proof coverage](coverage.md) · [Declaration index](proofs.md) · [Axiom report](axioms.txt) · [Edition metadata](edition.json)

English research working edition. 350 pages, 35 chapters, 26 figures and 84 exercises with hints and worked solutions.

The W tensor has exact rational rank three. Taking four copies separately gives a budget of 81. Grouping the corresponding modes, sampling along a line and interpolating gives a budget of 80. Chapter 35 turns this saving into a strict product inequality at one of three consecutive steps. The argument leaves the exact rank at four copies undetermined.

The catalogue prerequisites are [A9 · Lie Algebras](../../../library/04-undergraduate/algebra/A9/), [G7 · Algebraic Varieties](../../../library/04-undergraduate/geometry-and-topology/G7/) and [D14 · Computational Complexity](../../../library/05-graduate/discrete-mathematics/D14/).

## Reading routes

- Chapters 1–8 give reconstruction from fibers, finite presentations, rank arithmetic, change of coordinates, generator exchange, flattening certificates and the exact weighted diagonal theorem.
- Chapters 9–16 develop bilinear programs, direct sums, polynomial products, seven-gate matrix multiplication, rectangular products and a parity host.
- Chapters 17–24 develop slice elimination, induced matching obstructions, support covers and a weighted counting bound for ordered partitions.
- Chapters 25–32 examine the W tensor, a failure of best approximation, polynomial degeneration budgets, grouped powers and exact interpolation.
- Chapters 33–35 prove the translations between presentations, programs, slice budgets and recursive certificates, including a separation of slice rank from ordinary rank.
- Four research seminar projects compare notions of diagonal restriction, direct sums, parameter choices and tensor product formats.

## Formal scope

All 109 numbered proofs and 84 worked solutions are linked to 411 Lean 4.36.0 theorem declarations. The [coverage table](coverage.md) and [declaration index](proofs.md) link arguments, code and print pages. The single source uses Std with Verso enabled. The audit checks both directions of the map, rejects placeholders, and checks dependencies against Lean’s standard propositional extensionality, classical choice and quotient soundness.

The formalizations use exact rational arithmetic and natural counts. The polynomial degeneration budget has the rational witness specified in Chapter 29. The study does not assume equality with every notion of border rank over other fields. Arithmetic costs for the bilinear programs count products of linear forms. The two by two example gives a four-to-seven interval and supplies no proof of optimality for seven. External research papers and the proposed seminar investigations are outside the book’s formal claims. The correspondence between prose and the mathematical specifications remains open to review.

## Reproduction

Run in a clean copy with Python 3.12, ReportLab, PyMuPDF, Lean 4.36.0, Pandoc 3.9 and Tectonic 0.15. The first Tectonic run may need its TeX support bundle. Rebuilding writes auxiliary files locally and may change binary metadata.

~~~sh
lean -Ddoc.verso=true -DwarningAsError=true A28.lean
python audit.py lean
python publish.py cover print web
python audit.py formats
epubcheck A28.epub
~~~

The repository stages this source as MathBooks.Research.A28 for the native Verso site. The chapter reader uses the standalone MathML edition to preserve equations, listings and figures. The audit checks proof dependencies, the manuscript digest, page count, exercise and solution labels, proof locations, chapter anchors, XML, internal links and equation counts. The supplied EPUB also passed EPUBCheck 5.4.0.

## Contents

| Chapter | Title | PDF |
| ---: | --- | ---: |
| 1 | [Three fibers through a point](A28.html#r1) | [13](A28.pdf#page=13) |
| 2 | [Lists of terms and finite expansions](A28.html#r2) | [22](A28.pdf#page=22) |
| 3 | [What makes a presentation shortest](A28.html#r3) | [32](A28.pdf#page=32) |
| 4 | [Arithmetic of rank bounds](A28.html#r4) | [41](A28.pdf#page=41) |
| 5 | [Moving a decomposition through a change of coordinates](A28.html#r5) | [50](A28.pdf#page=50) |
| 6 | [Exchanging a generator for an observed vector](A28.html#r6) | [60](A28.pdf#page=60) |
| 7 | [Flattenings as lower certificates](A28.html#r7) | [69](A28.pdf#page=69) |
| 8 | [Weighted diagonals and the edge of finite rank](A28.html#r8) | [78](A28.pdf#page=78) |
| 9 | [Reading a decomposition as a program](A28.html#r9) | [91](A28.pdf#page=91) |
| 10 | [Changing coordinates without buying gates](A28.html#r10) | [101](A28.pdf#page=101) |
| 11 | [Batching and the direct sum](A28.html#r11) | [111](A28.pdf#page=111) |
| 12 | [Multiplication with two coefficients](A28.html#r12) | [120](A28.pdf#page=120) |
| 13 | [Seven products for two by two matrices](A28.html#r13) | [128](A28.pdf#page=128) |
| 14 | [Tensor products and repeated programs](A28.html#r14) | [138](A28.pdf#page=138) |
| 15 | [From rectangular products to squares](A28.html#r15) | [146](A28.pdf#page=146) |
| 16 | [A group algebra as a host for matrix multiplication](A28.html#r16) | [156](A28.pdf#page=156) |
| 17 | [Charging for a single separated variable](A28.html#r17) | [167](A28.pdf#page=167) |
| 18 | [Restricting a table and rotating its axes](A28.html#r18) | [177](A28.pdf#page=177) |
| 19 | [Eliminating one slice at a pivot](A28.html#r19) | [186](A28.pdf#page=186) |
| 20 | [A diagonal obstruction and induced matchings](A28.html#r20) | [195](A28.pdf#page=195) |
| 21 | [Upper bounds from covers of the support](A28.html#r21) | [205](A28.pdf#page=205) |
| 22 | [A tensor for ordered partitions](A28.html#r22) | [215](A28.pdf#page=215) |
| 23 | [Counting light words with integer weights](A28.html#r23) | [225](A28.pdf#page=225) |
| 24 | [An exponential bound for mixed allocations](A28.html#r24) | [234](A28.pdf#page=234) |
| 25 | [A certificate that survives a change of format](A28.html#r25) | [244](A28.pdf#page=244) |
| 26 | [A pencil with only one singular direction](A28.html#r26) | [252](A28.pdf#page=252) |
| 27 | [Approximations without an optimum](A28.html#r27) | [259](A28.pdf#page=259) |
| 28 | [Degree by divided differences](A28.html#r28) | [266](A28.pdf#page=266) |
| 29 | [What survives a degeneration?](A28.html#r29) | [273](A28.pdf#page=273) |
| 30 | [Powers with the modes grouped](A28.html#r30) | [282](A28.pdf#page=282) |
| 31 | [Interpolation with a common list of nodes](A28.html#r31) | [290](A28.pdf#page=290) |
| 32 | [Recovering an exact power](A28.html#r32) | [298](A28.pdf#page=298) |
| 33 | [From rank proofs to executable certificates](A28.html#r33) | [306](A28.pdf#page=306) |
| 34 | [Two ranks of a single occupied plane](A28.html#r34) | [316](A28.pdf#page=316) |
| 35 | [From a power saving to a strict product inequality](A28.html#r35) | [326](A28.pdf#page=326) |
