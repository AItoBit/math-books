# C26 · Randomized Numerical Linear Algebra

350 PDF pages · 61 chapters · 120 solved exercises · 20 figures

[PDF](C26.pdf) · [EPUB](C26.epub) · [Verso source](C26.lean) · [Offline HTML](C26.html)

This research working edition assumes C3, Numerical Linear Algebra, and P8, High-Dimensional Probability. Chapters 1–15 explain what a random embedding has to preserve. Chapters 16–30 develop leverage sampling, regression and numerical stability. Chapters 31–45 study low-rank compression, Krylov methods and independent validation. Chapters 46–60 compare matrix-free trace estimators and log-determinant strategies. Chapter 61 includes the reading guide and index.

The exact census in Chapters 58–60 compares two directions for deflation with a correlated control. It also shows why a leave-one-out error bar can vanish on an inaccurate estimate.

[Experiment source](Experiment/reproduce.py) · [Exact results](Experiment/results.json)

Run `python Experiment/reproduce.py` in this directory using Python 3.10 or newer. The output reproduces the included JSON with no third-party packages or random seed.

## Proof coverage

Lean 4.36.0 checks 240 named declarations. Each numbered result includes an English argument and a Lean statement specifying the checked claim. Some statements cover a finite model, a numerical implication or an intermediate step. The general theory also relies on mathematical arguments and cited results outside Lean. This working edition awaits independent review.

[Proof index](proofs.md) · [Lean dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Additional Lean 4 formalization

[Compile the book and supplement](Lean/README.md) · [Proofs](Lean/C26Lab/Formalization.lean) · [Example](Lean/C26Lab.lean) · [Axiom report](Lean/axioms.txt)

The supplement adds 19 public theorems beyond the 240 declarations in the Verso source. Run `lake build` in the Lean directory. The project uses only Lean 4.36.0 and its standard library.

Chapters 46–48 motivate the finite sign experiment. The supplement constructs the full sign ensemble by coordinate flips, uses permutation cancellation to prove orthogonality of distinct pair characters, and proves unbiasedness, an exact variance identity and a tail estimate. Entries are integral, with an arbitrary diagonal and a duplicate-free list of strictly upper-triangular pairs. The imported example checks the Chapter 58 census in four dimensions. Analytic concentration theorems and floating-point error models remain separate mathematical inputs.

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [C26.lean](C26.lean) into its new MathBooks/Research/ subdirectory. Run `lake build :literateHtml` from that project root. Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `python tools/research_inline/build.py C26` in the repository root. The canonical [module](../../../MathBooks/Research/C26.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](C26.pdf#page=6) | 6 |
| [1. The row that decides a fit](C26.pdf#page=11) | 11 |
| [2. The choice of a coordinate system](C26.pdf#page=17) | 17 |
| [3. A small residual can hide a large coefficient](C26.pdf#page=22) | 22 |
| [4. The scale on which to compare errors](C26.pdf#page=27) | 27 |
| [5. A guarantee with the quantifiers in order](C26.pdf#page=32) | 32 |
| [6. Embed the residual family](C26.pdf#page=38) | 38 |
| [7. The angle that improves the loss bound](C26.pdf#page=44) | 44 |
| [8. A sketch made of fair signs](C26.pdf#page=49) | 49 |
| [9. Buying confidence with repetitions](C26.pdf#page=54) | 54 |
| [10. A Gaussian calculation with constants](C26.pdf#page=59) | 59 |
| [11. How many lengths must survive?](C26.pdf#page=64) | 64 |
| [12. From a finite net to an entire sphere](C26.pdf#page=70) | 70 |
| [13. Exponential accuracy from binary randomness](C26.pdf#page=76) | 76 |
| [14. Spread the mass before taking samples](C26.pdf#page=82) | 82 |
| [15. A complete transform followed by a short read](C26.pdf#page=89) | 89 |
| [16. A row seen from the column space](C26.pdf#page=96) | 96 |
| [17. Uniform sampling and coherence](C26.pdf#page=102) | 102 |
| [18. Which sampling law buys the smallest bound?](C26.pdf#page=107) | 107 |
| [19. The variance of a sampled Gram matrix](C26.pdf#page=112) | 112 |
| [20. A simultaneous bound from matrix Chernoff](C26.pdf#page=117) | 117 |
| [21. The price of seeing every direction](C26.pdf#page=122) | 122 |
| [22. Estimating leverage before sampling](C26.pdf#page=128) | 128 |
| [23. The cross term the embedding misses](C26.pdf#page=133) | 133 |
| [24. Two tolerances for least squares](C26.pdf#page=139) | 139 |
| [25. A sketch as a change of coordinates](C26.pdf#page=144) | 144 |
| [26. Refinement with the true residual](C26.pdf#page=150) | 150 |
| [27. What a small computed residual certifies](C26.pdf#page=155) | 155 |
| [28. Leverage at a chosen resolution](C26.pdf#page=161) | 161 |
| [29. An effective dimension for sampling](C26.pdf#page=167) | 167 |
| [30. From one direction to a projection cost](C26.pdf#page=172) | 172 |
| [31. Finding the range before finding the factors](C26.pdf#page=180) | 180 |
| [32. A graph inside the sampled space](C26.pdf#page=186) | 186 |
| [33. What the extra Gaussian columns buy](C26.pdf#page=191) | 191 |
| [34. Spectral error and the shape of a tail](C26.pdf#page=196) | 196 |
| [35. Power iteration without forming a large power](C26.pdf#page=201) | 201 |
| [36. Keeping the Krylov history](C26.pdf#page=207) | 207 |
| [37. Return exactly k directions](C26.pdf#page=212) | 212 |
| [38. Principal components and ambiguous directions](C26.pdf#page=218) | 218 |
| [39. A positive approximation from one block of columns](C26.pdf#page=223) | 223 |
| [40. A fixed rank trace guarantee](C26.pdf#page=230) | 230 |
| [41. A shifted solve with a positive sketch](C26.pdf#page=235) | 235 |
| [42. Recovering coefficients in one pass](C26.pdf#page=240) | 240 |
| [43. Two subspaces and a streaming core](C26.pdf#page=246) | 246 |
| [44. Measure a residual with fresh randomness](C26.pdf#page=252) | 252 |
| [45. Stopping on evidence](C26.pdf#page=258) | 258 |
| [46. A trace from a quadratic form](C26.pdf#page=265) | 265 |
| [47. The price of an off-diagonal entry](C26.pdf#page=270) | 270 |
| [48. Confidence is a separate resource](C26.pdf#page=275) | 275 |
| [49. Pay exactly for a subspace](C26.pdf#page=279) | 279 |
| [50. An inverse accuracy law for positive matrices](C26.pdf#page=284) | 284 |
| [51. Exchange the pilot and the test](C26.pdf#page=290) | 290 |
| [52. All questions in one batch](C26.pdf#page=296) | 296 |
| [53. The measure seen by a vector](C26.pdf#page=301) | 301 |
| [54. Why k steps buy nearly twice as many moments](C26.pdf#page=306) | 306 |
| [55. The logarithm has two error budgets](C26.pdf#page=312) | 312 |
| [56. A preconditioner with a known determinant](C26.pdf#page=317) | 317 |
| [57. When one probe can be justified](C26.pdf#page=322) | 322 |
| [58. Enumerate every probe](C26.pdf#page=327) | 327 |
| [59. A control variate can beat deflation](C26.pdf#page=332) | 332 |
| [60. A decision under a product budget](C26.pdf#page=337) | 337 |
| [61. Reading guide and subject index](C26.pdf#page=344) | 344 |

[Research catalogue](../README.md)
