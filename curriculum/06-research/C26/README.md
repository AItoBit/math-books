# C26 · Randomized Numerical Linear Algebra

**Sketches, solvers and spectral estimates**

[PDF](C26.pdf) · [EPUB](C26.epub) · [Offline HTML](C26.html) · [Lean 4 + Verso](C26.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Checksums](edition.json)

English research working edition. 350 pages, 24 mathematical chapters, 5 Lean chapters, 14 figures and 102 exercises with hints and worked solutions. Three research projects follow the numerical experiments.

Suppose a simulation is about to overwrite yesterday’s fields. Which questions can a single pass preserve? The book follows that question through embeddings, randomized regression, matrix approximation and spectral estimation. It separates the geometric event a method needs from the random construction that delivers it. A final series of experiments compares predictions with measured errors.

The catalogue prerequisites are [C3 · Numerical Linear Algebra](../../../library/04-undergraduate/computation-and-applications/C3/) and [P8 · High-Dimensional Probability](../../../library/05-graduate/probability-and-statistics/P8/).

## What Lean checks

The 87 declarations use Lean 4.36.0 and its standard library. Each is linked to the manuscript and its PDF page in the [proof index](proofs.md). The formal part includes the following results.

| Chapter | Domain | Coverage |
| --- | --- | --- |
| 25 | Integer updates | Mean bucket energy for the full sign tree with fixed assignments |
| 26 | Rational finite designs | Least squares, ridge, a relaxed row projection and a scalar extremum |
| 27 | Rational projections | Optimality and trace loss assuming the projector laws |
| 28 | Rational matrices | Mean and mean squared error of the sign quadratic form for arbitrary dimension |
| 29 | Rational symmetric forms | Galerkin comparison and a residual certificate with a supplied positive lower bound |

The manuscript also uses analytic arguments, cited theorems and experiments. Continuous probability bounds, numerical factorization routines and floating-point stability are outside the formal coverage. This is a working manuscript without independent peer review.

## Experiments

[Program](experiments.py) · [Reference results](results.json)

Run with Python 3.12 and NumPy 2.6.0. The reports include all seeds through the code, Monte Carlo error measures, a probe-reuse counterexample, quadrature convergence and a conditioning sweep. Chapter 24 describes the conventions. The normal-equations column depends on the implementation of floating-point reductions. Inspect it separately.

~~~sh
python experiments.py
python experiments.py --check
~~~

## Rebuild

The canonical manuscript is C26.lean. The repository stages it under MathBooks.Research.C26 when building the native Verso site. Its companion chapter reader uses the offline MathML edition to retain equations and figures.

Run the following from a clean copy of this directory with the repository pin Lean 4.36.0, Python 3.12 with ReportLab and PyMuPDF, Pandoc 3.9 and Tectonic 0.15.0. The first Tectonic run may need the TeX support bundle. The plotting code reads the supplied results.json. Rebuilding writes auxiliary files locally and may change generated file metadata.

~~~sh
python audit.py lean
python publish.py cover print web
python audit.py formats
epubcheck C26.epub
~~~

The format audit checks the source digest, proof locations, pagination, exercise pairing, chapter anchors, internal EPUB links, XML and MathML counts. The supplied EPUB was also checked with EPUBCheck 5.4.0.

## Contents

| Chapter | Title | PDF |
| ---: | --- | ---: |
| 1 | [What can one pass preserve?](C26.html#r1) | [17](C26.pdf#page=17) |
| 2 | [A Gaussian ruler for a finite cloud](C26.html#r2) | [29](C26.pdf#page=29) |
| 3 | [From a net to every direction](C26.html#r3) | [41](C26.pdf#page=41) |
| 4 | [Mixing before sampling](C26.html#r4) | [53](C26.pdf#page=53) |
| 5 | [One signed update per nonzero](C26.html#r5) | [65](C26.pdf#page=65) |
| 6 | [Choosing which products to compute](C26.html#r6) | [78](C26.pdf#page=78) |
| 7 | [Leverage and the cost of missing a row](C26.html#r7) | [90](C26.pdf#page=90) |
| 8 | [What a small residual can hide](C26.html#r8) | [102](C26.pdf#page=102) |
| 9 | [The probability law of a compressed fit](C26.html#r9) | [116](C26.pdf#page=116) |
| 10 | [Using the sketch as a change of coordinates](C26.html#r10) | [128](C26.pdf#page=128) |
| 11 | [Ridge leverage and effective dimension](C26.html#r11) | [139](C26.pdf#page=139) |
| 12 | [Randomness inside the iteration](C26.html#r12) | [152](C26.pdf#page=152) |
| 13 | [A range before a factorization](C26.html#r13) | [165](C26.pdf#page=165) |
| 14 | [How much oversampling buys](C26.html#r14) | [178](C26.pdf#page=178) |
| 15 | [Power filters and block Krylov spaces](C26.html#r15) | [190](C26.pdf#page=190) |
| 16 | [When the data cannot be read twice](C26.html#r16) | [202](C26.pdf#page=202) |
| 17 | [Coordinates that survive compression](C26.html#r17) | [215](C26.pdf#page=215) |
| 18 | [Positive matrices and Nyström approximation](C26.html#r18) | [227](C26.pdf#page=227) |
| 19 | [The information in a quadratic form](C26.html#r19) | [238](C26.pdf#page=238) |
| 20 | [Spending products to reduce variance](C26.html#r20) | [249](C26.pdf#page=249) |
| 21 | [When may the computation stop?](C26.html#r21) | [259](C26.pdf#page=259) |
| 22 | [Spectral measures from short recurrences](C26.html#r22) | [268](C26.pdf#page=268) |
| 23 | [Log determinants and shifted systems](C26.html#r23) | [277](C26.pdf#page=277) |
| 24 | [Four experiments that separate the errors](C26.html#r24) | [286](C26.pdf#page=286) |
| 25 | [Signed updates and exact energy](C26.html#r25) | [302](C26.pdf#page=302) |
| 26 | [Normal equations in arbitrary finite dimensions](C26.html#r26) | [308](C26.pdf#page=308) |
| 27 | [Orthogonal fits over exact coordinates](C26.html#r27) | [316](C26.pdf#page=316) |
| 28 | [A finite proof of the sign estimator](C26.html#r28) | [324](C26.pdf#page=324) |
| 29 | [Certificates for shifted solves](C26.html#r29) | [337](C26.pdf#page=337) |
