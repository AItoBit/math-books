# X4 · Geometric Langlands

**From Hecke modifications to multiplicity one**

[PDF](X4.pdf) · [EPUB](X4.epub) · [Offline HTML](X4.html) · [Lean 4 + Verso](X4.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Checksums](edition.json)

English research working edition. 450 pages, 36 mathematical chapters, 3 Lean chapters, 14 diagrams and 148 exercises with hints and worked solutions.

Why does allowing a single new pole eventually bring the dual group into view? The chapters move from the first unconstrained coefficient through the affine Grassmannian and the spectral action to the vacuum calculation in the unramified theorem. Four-chapter studies then treat Hitchin fibers, ramification, and the Betti and arithmetic comparisons.

The catalogue prerequisites are [X2 · Derived Algebraic Geometry](../../../library/06-research/frontiers/X2/), [X3 · The Langlands Program](../../../library/06-research/frontiers/X3/) and [A12 · Geometric Representation Theory](../A12/).

## What the checks cover

The 37 Lean declarations check selected divisor, norm, rank-two lattice, finite incidence and ordinary adjunction calculations. The proof uses Lean's standard library. Its transitive foundational dependencies are reported in [axioms.txt](axioms.txt). The geometric equivalence and other cited theorems are imported mathematical results. The book explains the assembly of the five-paper proof and does not claim a full formalization or independent peer review.

## Reading routes

- For a seminar on the global theorem, read Chapters 5, 7–12 and 13–18 before Chapters 19–24.
- For the Hitchin system, begin with Chapters 1–2 and 6, then work through Chapters 25–28.
- For the function-field comparison, combine Chapters 3–5, 12 and 33–36.
- For verified examples, see Chapters 37–39 alongside Chapters 4, 7–8, 22 and 27.

## Rebuild

The canonical manuscript is X4.lean. The repository's research reader stages it under MathBooks.Research.X4 when building the native Verso site. No change to the umbrella Lean module is required. The chapter reader uses the standalone MathML edition to retain the equations and figures offline.

In this directory, use the repository pin Lean 4.36.0, Python 3.12 with ReportLab and PyMuPDF, Pandoc 3.9, and Tectonic 0.15.0. The first Tectonic run may need its TeX support bundle. Run in a clean copy if retaining the supplied checksums. The print renderer writes temporary TeX and figure files locally.

~~~sh
python audit.py lean
python publish.py cover print web
python audit.py formats
epubcheck X4.epub
~~~

The edition was checked with EPUBCheck 5.4.0. The formats audit checks pagination, exercise pairing, chapter anchors, EPUB links and XML, and records SHA-256 hashes. Generated file metadata can vary on a rebuild. The repository tree contains the checked outputs and the scripts needed to regenerate them.

## Contents

| Chapter | Title | PDF |
| ---: | --- | ---: |
| 1 | [The cost of a pole](X4.html#r1) | [19](X4.pdf#page=19) |
| 2 | [Bundles together with their symmetries](X4.html#r2) | [30](X4.pdf#page=30) |
| 3 | [What the trace remembers](X4.html#r3) | [41](X4.pdf#page=41) |
| 4 | [Characters, translations and the Lang map](X4.html#r4) | [51](X4.pdf#page=51) |
| 5 | [Descent through the Abel map](X4.html#r5) | [62](X4.pdf#page=62) |
| 6 | [Fourier transform of a flat line](X4.html#r6) | [75](X4.pdf#page=75) |
| 7 | [Changing a bundle at one point](X4.html#r7) | [90](X4.pdf#page=90) |
| 8 | [The affine Grassmannian](X4.html#r8) | [101](X4.pdf#page=101) |
| 9 | [Which group acts on the eigenvalue?](X4.html#r9) | [112](X4.pdf#page=112) |
| 10 | [Convolution and the forgotten flag](X4.html#r10) | [121](X4.pdf#page=121) |
| 11 | [Geometric Satake and the sign of a swap](X4.html#r11) | [133](X4.pdf#page=133) |
| 12 | [The Hecke eigencondition](X4.html#r12) | [146](X4.pdf#page=146) |
| 13 | [A parameter with automorphisms](X4.html#r13) | [162](X4.pdf#page=162) |
| 14 | [Three degrees of deformation](X4.html#r14) | [174](X4.pdf#page=174) |
| 15 | [What a resolution remembers](X4.html#r15) | [186](X4.pdf#page=186) |
| 16 | [Nilpotent directions](X4.html#r16) | [199](X4.pdf#page=199) |
| 17 | [The spectral action](X4.html#r17) | [211](X4.pdf#page=211) |
| 18 | [The global unramified theorem](X4.html#r18) | [222](X4.pdf#page=222) |
| 19 | [The Whittaker coefficient as a functor](X4.html#r19) | [235](X4.pdf#page=235) |
| 20 | [A differential equation inside a local system](X4.html#r20) | [245](X4.pdf#page=245) |
| 21 | [Parabolic induction and the reducible locus](X4.html#r21) | [254](X4.pdf#page=254) |
| 22 | [Two adjoints and one algebra](X4.html#r22) | [263](X4.pdf#page=263) |
| 23 | [Counting the vacuum](X4.html#r23) | [271](X4.pdf#page=271) |
| 24 | [Central characters and multiplicity one](X4.html#r24) | [280](X4.pdf#page=280) |
| 25 | [Reading the coefficients of a Higgs field](X4.html#r25) | [290](X4.pdf#page=290) |
| 26 | [Reconstructing a bundle from its eigenvalues](X4.html#r26) | [300](X4.pdf#page=300) |
| 27 | [The two Prym fibers](X4.html#r27) | [310](X4.pdf#page=310) |
| 28 | [A node in the spectral curve](X4.html#r28) | [321](X4.pdf#page=321) |
| 29 | [A puncture and its monodromy](X4.html#r29) | [335](X4.pdf#page=335) |
| 30 | [A line in the fiber](X4.html#r30) | [346](X4.pdf#page=346) |
| 31 | [The affine flag and an order of operations](X4.html#r31) | [357](X4.pdf#page=357) |
| 32 | [Central sheaves from a collision](X4.html#r32) | [369](X4.pdf#page=369) |
| 33 | [When the moving point meets a singularity](X4.html#r33) | [382](X4.pdf#page=382) |
| 34 | [Restricting variation without losing extensions](X4.html#r34) | [393](X4.pdf#page=393) |
| 35 | [Frobenius and a trace with values in complexes](X4.html#r35) | [404](X4.pdf#page=404) |
| 36 | [Excursions and simultaneous monodromy](X4.html#r36) | [415](X4.pdf#page=415) |
| 37 | [Divisor calculations](X4.html#r37) | [427](X4.pdf#page=427) |
| 38 | [Rank two positions and Gaussian coefficients](X4.html#r38) | [432](X4.pdf#page=432) |
| 39 | [Adjunctions and their inverses](X4.html#r39) | [437](X4.pdf#page=437) |
