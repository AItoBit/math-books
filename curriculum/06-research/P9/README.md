# P9 · Random Matrices

**From closed walks to spectral universality**

Research mathematics · English working edition · 400 PDF pages · 32 chapters · 40 solved problems · 16 figures

[PDF](P9.pdf) · [EPUB 3](P9.epub) · [Offline HTML](P9.html) · [Verso and Lean 4](P9.lean) · [Proof index](proofs.md)

How much can a global law tell us about one eigenvalue? Begin with three random signs on a triangle. Follow the traces they leave in closed walks, then change the resolution by varying the height of a resolvent. At microscopic scale the projection kernel reveals a deficit of near neighbors. The last chapter returns to individual eigenvalues and asks how an arbitrarily small matrix perturbation can move them.

Prerequisites are [P8 · High-Dimensional Probability](../../../library/05-graduate/probability-and-statistics/P8/) and [N5 · Complex Analysis](../../../library/04-undergraduate/analysis/N5/). The four reading routes are on pages 5–8. For a statistics seminar start at Chapter 9. For a local laws seminar start at Chapter 17.

## Evidence and limits

Each chapter ends with a Lean laboratory. The [40 declarations](checks.txt) include finite matrix identities, weighted expectations, sign and stability bounds, recurrence arguments and conditional algebraic reductions. The text identifies the inputs that a conditional step requires. The limiting laws, probability estimates and cited research theorems are largely outside Lean. This is a working monograph for review. It makes no priority claim.

The 32 chapter problems and eight further problems include solutions. See pages 381–388 for the latter, 389–394 for the annotated literature, 395–396 for the Lean guide, and 397–400 for the subject index. The HTML and EPUB use native MathML. Use a MathML-capable reader. The PDF fixes the pagination and includes bookmarks.

[Axiom report](axioms.txt) · [Toolchain and hashes](edition.json) · [Audit commands](Audit.lean) · [Editable module](../../../MathBooks/Research/P9.lean)

## Rebuild

Use the repository pins in `lean-toolchain` and `lake-manifest.json`. This book follows the collection’s literate module convention with `doc.verso` enabled. The prose, equations and declarations in [MathBooks/Research/P9.lean](../../../MathBooks/Research/P9.lean) are the master text. After edits, copy it byte for byte to this directory as `P9.lean`. Figure data and the subject index are in `figures.py` and `book.py`. The renderer uses the Verso headings to assign the print pages and the EPUB sections.

From the repository root, after the pinned dependencies are available, run

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Trace Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Basic.Real.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum Mathlib.Basic.Complex.Basic Mathlib.Algebra.BigOperators.Field
python -m pip install playwright pymupdf
npm install --no-save katex@0.16.22
python curriculum/06-research/P9/book.py
python curriculum/06-research/P9/audit.py
```

The renderer uses Python 3.12, Node, Chrome and the Georgia, Cambria Math, Segoe UI and Consolas font families for print. The supplied PDF was built on Windows. Font substitution can affect layout. Use `--web-only` with `book.py` to omit PDF generation. The optional variable `KATEX_JS` specifies an absolute path to the KaTeX CommonJS file. EPUBCheck 5.2.1 validated the distributed EPUB. The rendering script checks internal EPUB references. The audit replays Lean, checks each declaration’s dependencies, and checks the files and page references. Use `audit.py --reports-only` solely to inspect already generated reports without running the compiler.

## Contents

| Chapter | First page | Lean lab | Figure |
| --- | ---: | ---: | ---: |
| [1. What survives a change of basis?](P9.pdf#page=13) | 13 | 23 | — |
| [2. Counting closed words](P9.pdf#page=24) | 24 | 34 | 35 |
| [3. Why a semicircle?](P9.pdf#page=36) | 36 | 46 | — |
| [4. From two walks to a law](P9.pdf#page=47) | 47 | 57 | 58 |
| [5. Removing the moment assumptions](P9.pdf#page=59) | 59 | 69 | — |
| [6. Fluctuations carried by cycles](P9.pdf#page=70) | 70 | 80 | 81 |
| [7. An expansion in inverse degree](P9.pdf#page=82) | 82 | 92 | — |
| [8. Sparse limits and spectral extremes](P9.pdf#page=93) | 93 | 103 | 104 |
| [9. When the dimension costs samples](P9.pdf#page=105) | 105 | 115 | — |
| [10. The random direction test](P9.pdf#page=116) | 116 | 126 | 127 |
| [11. A law from one deleted observation](P9.pdf#page=128) | 128 | 138 | — |
| [12. Reading the Marchenko–Pastur curve](P9.pdf#page=139) | 139 | 149 | 150 |
| [13. A sharp edge by Gaussian comparison](P9.pdf#page=151) | 151 | 161 | — |
| [14. A spike that leaves the cloud](P9.pdf#page=162) | 162 | 172 | 173 |
| [15. Prediction through the spectrum](P9.pdf#page=174) | 174 | 184 | — |
| [16. A population with several scales](P9.pdf#page=185) | 185 | 195 | 196 |
| [17. Resolving a spectrum](P9.pdf#page=197) | 197 | 207 | — |
| [18. The equation left by one row](P9.pdf#page=208) | 208 | 218 | 219 |
| [19. Descending to a local scale](P9.pdf#page=220) | 220 | 230 | — |
| [20. How the trace gains precision](P9.pdf#page=231) | 231 | 241 | 242 |
| [21. Counting eigenvalues by a contour](P9.pdf#page=243) | 243 | 253 | — |
| [22. Deterministic directions and outliers](P9.pdf#page=254) | 254 | 264 | 265 |
| [23. When each site sees a different law](P9.pdf#page=266) | 266 | 276 | — |
| [24. The birth of a cusp](P9.pdf#page=277) | 277 | 287 | 288 |
| [25. The geometry of unitary invariance](P9.pdf#page=289) | 289 | 299 | — |
| [26. Projections and point processes](P9.pdf#page=300) | 300 | 310 | 311 |
| [27. Counting noise and the sine kernel](P9.pdf#page=312) | 312 | 322 | — |
| [28. Hermite waves in the bulk](P9.pdf#page=323) | 323 | 333 | 334 |
| [29. The soft edge and its distribution](P9.pdf#page=335) | 335 | 345 | — |
| [30. When two spectral bands meet](P9.pdf#page=346) | 346 | 356 | 357 |
| [31. A point process in the complex plane](P9.pdf#page=358) | 358 | 368 | — |
| [32. How unstable is a random eigenvalue?](P9.pdf#page=369) | 369 | 379 | 380 |
