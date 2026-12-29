# C26 · Randomized Numerical Linear Algebra

352 draft PDF pages of 350 planned · 61 chapters · 120 solved exercises · 20 figures

[PDF](C26.pdf) · [EPUB](C26.epub) · [Verso source](C26.lean) · [Offline HTML](C26.html)

This research working edition assumes C3, Numerical Linear Algebra, and P8, High-Dimensional Probability. Chapters 1–15 explain what a random embedding has to preserve. Chapters 16–30 develop leverage sampling, regression and numerical stability. Chapters 31–45 study low-rank compression, Krylov methods and independent validation. Chapters 46–60 compare matrix-free trace estimators and log-determinant strategies. Chapter 61 includes the reading guide and index.

The exact census in Chapters 58–60 compares two directions for deflation with a correlated control. It also shows why a leave-one-out error bar can vanish on an inaccurate estimate.

[Experiment source](Experiment/reproduce.py) · [Exact results](Experiment/results.json)

Run `python Experiment/reproduce.py` in this directory using Python 3.10 or newer. The output reproduces the included JSON with no third-party packages or random seed.

In Chapter 1, a deterministic fallback gets the right answer on average just as often as a fair coin. Its worst input fares worse. The [row access experiment](Experiment/row_access.py) counts actual calls and losses for all 27,300 combinations of input and seed. Run `python Experiment/row_access.py` and compare the [exact census](Experiment/row_access.json). Each of the 30 inputs succeeds on 819 of 910 seeds. Fixing the fallback at +1 reduces the guarantee from 9/10 to 4/5.

## Proof coverage

**Draft.** The [review record](STATUS.md) distinguishes exact matches from partial numerical checks and tracks unnumbered arguments. The full proof inventory and publication review remain open.

This working edition has 240 inline Lean declarations and 329 public companion theorems. Several helpers can support a single argument. The [comparison of 53 numbered arguments](Lean/Correspondence.md) covers Chapters 1–11, 22 and 46, and Lemma 12.2. In particular it distinguishes the input assumptions from the conclusions of the formal statements. The other 187 numbered arguments still need this review. Some inline proofs establish only a numerical consequence or a restricted model.

[Proof index](proofs.md) · [Inline dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Additional Lean 4 formalization

[Verification guide](Lean/README.md) · [Companion modules](Lean/C26Lab/) · [Example](Lean/C26Lab.lean) · [Axiom report](Lean/axioms.txt)

Run `python verify.py` inside Lean with Python 3.10 or newer and Lean 4.36.0 available. It builds the book and companion modules, checks the index against the source and audits the names and dependencies of all 569 public theorems. The Lean project uses only the standard library.

The [row query model](Lean/C26Lab/Query.lean) charges actual runs on promised inputs. The [sketch comparison](Lean/C26Lab/Transfer.lean) derives a sharp loss ratio from a single embedding event and tests equality on a family of plane examples. The [dimension argument](Lean/C26Lab/Dimension.lean) constructs a hidden row for any undersized right map. The [trace proof](Lean/C26Lab/Trace.lean) recovers the symmetric part from all quadratic readings.

Chapters 46–48 motivate the finite sign experiment. The supplement constructs the full sign ensemble by coordinate flips, uses permutation cancellation to prove orthogonality of distinct pair characters, and proves unbiasedness, an exact variance identity and a tail estimate. Entries are integral, with an arbitrary diagonal and a duplicate-free list of strictly upper-triangular pairs. The imported example checks the Chapter 58 census in four dimensions. Analytic concentration theorems and floating-point error models remain separate mathematical inputs.

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [C26.lean](C26.lean) into its new MathBooks/Research/ subdirectory. Run `lake build :literateHtml` from that project root. Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `python tools/research_inline/build.py C26` in the repository root. The canonical [module](../../../MathBooks/Research/C26.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](C26.pdf#page=6) | 6 |
| [1. The row that decides a fit](C26.pdf#page=11) | 11 |
| [2. The choice of a coordinate system](C26.pdf#page=19) | 19 |
| [3. A small residual can hide a large coefficient](C26.pdf#page=25) | 25 |
| [4. The scale on which to compare errors](C26.pdf#page=30) | 30 |
| [5. A guarantee with the quantifiers in order](C26.pdf#page=35) | 35 |
| [6. Embed the residual family](C26.pdf#page=41) | 41 |
| [7. The angle that improves the loss bound](C26.pdf#page=47) | 47 |
| [8. A sketch made of fair signs](C26.pdf#page=52) | 52 |
| [9. Buying confidence with repetitions](C26.pdf#page=57) | 57 |
| [10. A Gaussian calculation with constants](C26.pdf#page=62) | 62 |
| [11. How many lengths must survive?](C26.pdf#page=68) | 68 |
| [12. From a finite net to an entire sphere](C26.pdf#page=76) | 76 |
| [13. Exponential accuracy from binary randomness](C26.pdf#page=82) | 82 |
| [14. Spread the mass before taking samples](C26.pdf#page=87) | 87 |
| [15. A complete transform followed by a short read](C26.pdf#page=93) | 93 |
| [16. A row seen from the column space](C26.pdf#page=100) | 100 |
| [17. Uniform sampling and coherence](C26.pdf#page=106) | 106 |
| [18. Which sampling law buys the smallest bound?](C26.pdf#page=111) | 111 |
| [19. The variance of a sampled Gram matrix](C26.pdf#page=116) | 116 |
| [20. A simultaneous bound from matrix Chernoff](C26.pdf#page=121) | 121 |
| [21. The price of seeing every direction](C26.pdf#page=126) | 126 |
| [22. Estimating leverage before sampling](C26.pdf#page=132) | 132 |
| [23. The cross term the embedding misses](C26.pdf#page=138) | 138 |
| [24. Two tolerances for least squares](C26.pdf#page=144) | 144 |
| [25. A sketch as a change of coordinates](C26.pdf#page=149) | 149 |
| [26. Refinement with the true residual](C26.pdf#page=154) | 154 |
| [27. What a small computed residual certifies](C26.pdf#page=159) | 159 |
| [28. Leverage at a chosen resolution](C26.pdf#page=165) | 165 |
| [29. An effective dimension for sampling](C26.pdf#page=171) | 171 |
| [30. From one direction to a projection cost](C26.pdf#page=176) | 176 |
| [31. Finding the range before finding the factors](C26.pdf#page=183) | 183 |
| [32. A graph inside the sampled space](C26.pdf#page=189) | 189 |
| [33. What the extra Gaussian columns buy](C26.pdf#page=194) | 194 |
| [34. Spectral error and the shape of a tail](C26.pdf#page=199) | 199 |
| [35. Power iteration without forming a large power](C26.pdf#page=204) | 204 |
| [36. Keeping the Krylov history](C26.pdf#page=209) | 209 |
| [37. Return exactly k directions](C26.pdf#page=214) | 214 |
| [38. Principal components and ambiguous directions](C26.pdf#page=219) | 219 |
| [39. A positive approximation from one block of columns](C26.pdf#page=224) | 224 |
| [40. A fixed rank trace guarantee](C26.pdf#page=231) | 231 |
| [41. A shifted solve with a positive sketch](C26.pdf#page=236) | 236 |
| [42. Recovering coefficients in one pass](C26.pdf#page=241) | 241 |
| [43. Two subspaces and a streaming core](C26.pdf#page=247) | 247 |
| [44. Measure a residual with fresh randomness](C26.pdf#page=253) | 253 |
| [45. Stopping on evidence](C26.pdf#page=259) | 259 |
| [46. A trace from a quadratic form](C26.pdf#page=266) | 266 |
| [47. The price of an off-diagonal entry](C26.pdf#page=272) | 272 |
| [48. Confidence is a separate resource](C26.pdf#page=277) | 277 |
| [49. Pay exactly for a subspace](C26.pdf#page=281) | 281 |
| [50. An inverse accuracy law for positive matrices](C26.pdf#page=286) | 286 |
| [51. Exchange the pilot and the test](C26.pdf#page=292) | 292 |
| [52. All questions in one batch](C26.pdf#page=298) | 298 |
| [53. The measure seen by a vector](C26.pdf#page=303) | 303 |
| [54. Why k steps buy nearly twice as many moments](C26.pdf#page=308) | 308 |
| [55. The logarithm has two error budgets](C26.pdf#page=313) | 313 |
| [56. A preconditioner with a known determinant](C26.pdf#page=318) | 318 |
| [57. When one probe can be justified](C26.pdf#page=323) | 323 |
| [58. Enumerate every probe](C26.pdf#page=328) | 328 |
| [59. A control variate can beat deflation](C26.pdf#page=333) | 333 |
| [60. A decision under a product budget](C26.pdf#page=338) | 338 |
| [61. Reading guide and subject index](C26.pdf#page=345) | 345 |

[Research catalogue](../README.md)
