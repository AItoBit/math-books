# C32 · Semidefinite Programming and Sums of Squares

400 PDF pages · 66 chapters · 130 solved exercises · 25 figures

[PDF](C32.pdf) · [EPUB](C32.epub) · [Verso source](C32.lean) · [Offline HTML](C32.html)

This English research volume assumes C17, Convex Analysis, C7, Combinatorial Optimization, and G7, Algebraic Varieties. It follows the construction and verification of exact certificates from quadratic forms through semidefinite duality to polynomial and Boolean optimization.

* Chapters 1–15 give a scaled Gram construction, a trace duality theorem, examples of missing projections and a sharp family of completion problems.
* Chapters 16–30 prove primal and dual bounds, distinguish nonattainment from an attained gap, and derive the optimal rounding threshold on a triangle.
* Chapters 31–45 implement a rational coefficient checker and study Gram matrices, a four-monomial obstruction for the Motzkin polynomial, a multiplier with a zero, and constrained optimization on an interval, circle and box.
* Chapters 46–65 give exact moment and sum-of-squares arguments on the Boolean cube, construct a signed witness separating two levels, and transfer the example to overlapping triangles.
* Chapter 66 includes the experiment guide, research readings and subject index.

The exact experiments follow a chain of hidden entries, inspect a quartic pencil and the exceptional point of the multiplier identity, evaluate 2,401 affine squares on the signed table, and enumerate all 64 discrete assignments in a four-triangle example.

[Experiment source](Experiment/reproduce.py) · [Exact results](Experiment/results.json)

Run `python Experiment/reproduce.py` in this directory using Python 3.10 or newer. The output reproduces the included JSON with no third-party packages or random seed.

## Proof coverage

All 260 numbered statements have an English argument and an inline Lean 4.36.0 proof of the stated claim. This includes all 130 exercise solutions. The four parts contain 60, 60, 60 and 80 proofs. The book imports only Std. Its claims concern the specified integer, rational and Boolean models. External papers are reading material, and the experiments use a separate Python implementation. This working edition is ready for further mathematical and editorial review.

[Verify the proofs](Lean/README.md) · [Machine-readable proof map](Lean/coverage.json) · [Axiom checks](Lean/Audit.lean)

Run `python Lean/verify.py` from this volume with Python 3.10 or later and the pinned Lean toolchain available. It builds the complete book, rechecks the dependencies of every declaration and compares them with the coverage map.

[Proof index](proofs.md) · [Lean dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [C32.lean](C32.lean) into its new MathBooks/Research/ subdirectory. Run `lake build :literateHtml` from that project root. Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `python tools/research_inline/build.py C32` in the repository root. The canonical [module](../../../MathBooks/Research/C32.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](C32.pdf#page=6) | 6 |
| [1. What would count as a certificate?](C32.pdf#page=12) | 12 |
| [2. The cone and its order](C32.pdf#page=18) | 18 |
| [3. A list of measurements as a Gram factor](C32.pdf#page=23) | 23 |
| [4. A change of variables with integer inputs](C32.pdf#page=29) | 29 |
| [5. Zero energy forces a row to vanish](C32.pdf#page=35) | 35 |
| [6. A complete test in two coordinates](C32.pdf#page=40) | 40 |
| [7. Elimination without division](C32.pdf#page=46) | 46 |
| [8. How to certify that elimination terminates](C32.pdf#page=52) | 52 |
| [9. A finite Gram theorem with a scale](C32.pdf#page=58) | 58 |
| [10. A face selected by zero measurements](C32.pdf#page=64) | 64 |
| [11. Recovering entries and taking a trace](C32.pdf#page=70) | 70 |
| [12. Testing positivity by a trace pairing](C32.pdf#page=77) | 77 |
| [13. The shadow of a two-coordinate cone](C32.pdf#page=84) | 84 |
| [14. Infeasible at every scale](C32.pdf#page=91) | 91 |
| [15. A chain of hidden completions](C32.pdf#page=97) | 97 |
| [16. What a dual certificate must measure](C32.pdf#page=105) | 105 |
| [17. A slack matrix presented by factors](C32.pdf#page=110) | 110 |
| [18. Combining equations and upper bounds](C32.pdf#page=116) | 116 |
| [19. Weak duality with an exact gap formula](C32.pdf#page=122) | 122 |
| [20. Certifying optimality on both sides](C32.pdf#page=128) | 128 |
| [21. Infeasible systems and escaping objectives](C32.pdf#page=133) | 133 |
| [22. A feasible system with a missing direction](C32.pdf#page=139) | 139 |
| [23. Upper bounds with no least member](C32.pdf#page=144) | 144 |
| [24. A positive gap with two attained optima](C32.pdf#page=151) | 151 |
| [25. Repairing a dual by exposing an equation](C32.pdf#page=157) | 157 |
| [26. Lifting a graph cut to a matrix](C32.pdf#page=164) | 164 |
| [27. An edge certificate and its equality cases](C32.pdf#page=170) | 170 |
| [28. One quadratic test for a complete graph](C32.pdf#page=176) | 176 |
| [29. The parity information that a cut carries](C32.pdf#page=183) | 183 |
| [30. The triangle and an exact rounding threshold](C32.pdf#page=189) | 189 |
| [31. Reading a polynomial certificate](C32.pdf#page=198) | 198 |
| [32. A finite sum that remembers every occurrence](C32.pdf#page=204) | 204 |
| [33. A product routine with a proof](C32.pdf#page=209) | 209 |
| [34. Matching every relevant coefficient](C32.pdf#page=215) | 215 |
| [35. What a list of squares proves](C32.pdf#page=221) | 221 |
| [36. The matrix behind the residuals](C32.pdf#page=226) | 226 |
| [37. The linear equations of a Gram search](C32.pdf#page=232) | 232 |
| [38. An entire Gram interval for one quartic](C32.pdf#page=238) | 238 |
| [39. A coefficient that a small basis cannot supply](C32.pdf#page=244) | 244 |
| [40. A multiplier that vanishes](C32.pdf#page=250) | 250 |
| [41. Certificates under inequalities and equations](C32.pdf#page=257) | 257 |
| [42. Lower bounds, attainment and infeasibility](C32.pdf#page=264) | 264 |
| [43. An interval certificate from start to finish](C32.pdf#page=270) | 270 |
| [44. A circle constraint and a rational normal](C32.pdf#page=277) | 277 |
| [45. Products of generators on a box](C32.pdf#page=285) | 285 |
| [46. Polynomials as observables on a cube](C32.pdf#page=294) | 294 |
| [47. A calculus of degree bounds](C32.pdf#page=299) | 299 |
| [48. What is a pseudoexpectation allowed to see?](C32.pdf#page=304) | 304 |
| [49. The moment matrix in a chosen basis](C32.pdf#page=309) | 309 |
| [50. Conditioning without dividing](C32.pdf#page=314) | 314 |
| [51. Forgetting a coordinate](C32.pdf#page=319) | 319 |
| [52. Exactness at the size of the support](C32.pdf#page=323) | 323 |
| [53. A constructive witness for the upper bound](C32.pdf#page=328) | 328 |
| [54. A second proof language for the cube](C32.pdf#page=333) | 333 |
| [55. A local completeness theorem](C32.pdf#page=338) | 338 |
| [56. Sparse objectives and local budgets](C32.pdf#page=343) | 343 |
| [57. Many clusters and a shared bit](C32.pdf#page=347) | 347 |
| [58. A triangle has two ledgers](C32.pdf#page=352) | 352 |
| [59. Closing the gap with one more level](C32.pdf#page=356) | 356 |
| [60. What can the first level test?](C32.pdf#page=360) | 360 |
| [61. Negative weights that pass the test](C32.pdf#page=366) | 366 |
| [62. Separating two levels](C32.pdf#page=371) | 371 |
| [63. A slice through the moment cone](C32.pdf#page=375) | 375 |
| [64. Reusing a witness across triangles](C32.pdf#page=381) | 381 |
| [65. A scalable separation](C32.pdf#page=386) | 386 |
| [66. Research seminar, reading guide and index](C32.pdf#page=391) | 391 |

[Research catalogue](../README.md)
