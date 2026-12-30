# C26 · Randomized Numerical Linear Algebra

350 PDF pages · 61 chapters · 120 solved exercises · 20 figures

[PDF](C26.pdf) · [EPUB](C26.epub) · [Verso source](C26.lean) · [Offline HTML](C26.html) · [XeLaTeX export](Latex/README.md)

This research working edition assumes C3, Numerical Linear Algebra, and P8, High-Dimensional Probability. Chapters 1–15 explain what a random embedding has to preserve. Chapters 16–30 develop leverage sampling, regression and numerical stability. Chapters 31–45 study low-rank compression, Krylov methods and independent validation. Chapters 46–60 compare matrix-free trace estimators and log-determinant strategies. Chapter 61 includes the reading guide and index.

The exact census in Chapters 58–60 compares two directions for deflation with a correlated control. It also shows why a leave-one-out error bar can vanish on an inaccurate estimate.

[Experiment source](Experiment/reproduce.py) · [Exact results](Experiment/results.json)

Run `python Experiment/reproduce.py` in this directory using Python 3.10 or newer. The output reproduces the included JSON with no third-party packages or random seed.

In Chapter 1, a deterministic fallback gets the right answer on average just as often as a fair coin. Its worst input fares worse. The [row access experiment](Experiment/row_access.py) counts actual calls and losses for all 27,300 combinations of input and seed. Run `python Experiment/row_access.py` and compare the [exact census](Experiment/row_access.json). Each of the 30 inputs succeeds on 819 of 910 seeds. Fixing the fallback at +1 reduces the guarantee from 9/10 to 4/5.

The [lower-tail experiment](Experiment/lower_tail.py) counts the energies of twelve independent sign rows exactly. For the input (1,1), changing a strict threshold to an inclusive one changes the probability from 79/4096 to 299/4096. Run `python Experiment/lower_tail.py` and compare the [full histograms](Experiment/lower_tail.json) with the [finite sign proofs](Lean/C26Lab/Binary.lean).

In Chapter 23, drawing the first row with probability three quarters gives a mean local fit of one half. Pooling two normal equations gives an expected coefficient of five sixteenths. Run [the exact experiment](Experiment/pooled_fit.py) with Python 3 and compare [the results](Experiment/pooled_fit.json). Proposition 23.5 explains why the two procedures have different limits.

## Proof coverage

**Draft.** The [review record](STATUS.md) distinguishes exact matches from partial numerical checks and tracks unnumbered arguments. The full proof inventory and publication review remain open.

This working edition has 398 inline Lean declarations and 1277 public companion theorems. Several helpers can support a single argument. The [comparison of 398 numbered arguments](Lean/Correspondence.md) covers Chapters 1–60. In particular it distinguishes the input assumptions from the conclusions of the formal statements. The table includes partial correspondences that still need stronger proofs. Some inline proofs establish only a numerical consequence or a restricted model.

[Proof index](proofs.md) · [Inline dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Additional Lean 4 formalization

[Verification guide](Lean/README.md) · [Companion modules](Lean/C26Lab/) · [Example](Lean/C26Lab.lean) · [Axiom report](Lean/axioms.txt)

Run `python verify.py` inside Lean with Python 3.10 or newer and Lean 4.36.0 available. It builds the book and companion modules, checks the index against the source and audits the names and dependencies of all 1675 public theorems. The Gaussian estimates for a shared sketch and the strong law for pooled fits use the repository’s pinned Mathlib. The companion library continues to use Std.

The [projection argument](Lean/C26Lab/Locations.lean) gives a finite distance test that misses an entire direction. The [sign-row analysis](Lean/C26Lab/Binary.lean) proves a one-sided concentration estimate using finite averages. The [conditional sampling proof](Lean/C26Lab/Deviation.lean) handles independent draws from a fixed mixed matrix. The [coverage calculation](Lean/C26Lab/Coverage.lean) compares independent words with sampling without replacement.

The [row query model](Lean/C26Lab/Query.lean) charges actual runs on promised inputs. The [sketch comparison](Lean/C26Lab/Transfer.lean) derives a sharp loss ratio from a single embedding event and tests equality on a family of plane examples. The [dimension argument](Lean/C26Lab/Dimension.lean) constructs a hidden row for any undersized right map. The [trace proof](Lean/C26Lab/Trace.lean) recovers the symmetric part from all quadratic readings.

Chapters 46–48 motivate the finite sign experiment. The supplement constructs the full sign ensemble by coordinate flips, uses permutation cancellation to prove orthogonality of distinct pair characters, and proves unbiasedness, an exact variance identity and a tail estimate. Entries are integral, with an arbitrary diagonal and a duplicate-free list of strictly upper-triangular pairs. The imported example checks the Chapter 58 census in four dimensions. Analytic concentration theorems and floating-point error models remain separate mathematical inputs.

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [C26.lean](C26.lean) into a MathBooks/Research/ subdirectory, next to the Research.lean module in MathBooks. From that project root, fetch the dependencies named in the source and build the HTML.

```sh
lake exe cache get Mathlib.MeasureTheory.Measure.Basic \
  Mathlib.Analysis.Normed.Module.Normalize \
  Mathlib.Probability.Distributions.Gaussian.Multivariate \
  Mathlib.Probability.StrongLaw Mathlib.Analysis.SpecialFunctions.Integrals.Basic \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Positivity Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar \
  Mathlib.Analysis.InnerProductSpace.Rayleigh Mathlib.Analysis.InnerProductSpace.Positive Mathlib.Tactic.FunProp \
  Mathlib.Analysis.SpecialFunctions.Trigonometric.Series \
  Mathlib.Probability.Distributions.Bernoulli
lake build :literateHtml
```

Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `lake env python tools/research_inline/build.py C26` in the repository root. The canonical [module](../../../MathBooks/Research/C26.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](C26.pdf#page=6) | 6 |
| [1. The row that decides a fit](C26.pdf#page=9) | 9 |
| [2. The choice of a coordinate system](C26.pdf#page=14) | 14 |
| [3. A small residual can hide a large coefficient](C26.pdf#page=18) | 18 |
| [4. The scale on which to compare errors](C26.pdf#page=21) | 21 |
| [5. A guarantee with the quantifiers in order](C26.pdf#page=24) | 24 |
| [6. Embed the residual family](C26.pdf#page=27) | 27 |
| [7. The angle that improves the loss bound](C26.pdf#page=30) | 30 |
| [8. A sketch made of fair signs](C26.pdf#page=33) | 33 |
| [9. Buying confidence with repetitions](C26.pdf#page=36) | 36 |
| [10. A Gaussian calculation with constants](C26.pdf#page=39) | 39 |
| [11. How many lengths must survive?](C26.pdf#page=49) | 49 |
| [12. From a finite net to an entire sphere](C26.pdf#page=62) | 62 |
| [13. Exponential accuracy from binary randomness](C26.pdf#page=76) | 76 |
| [14. Spread the mass before taking samples](C26.pdf#page=102) | 102 |
| [15. A complete transform followed by a short read](C26.pdf#page=113) | 113 |
| [16. A row seen from the column space](C26.pdf#page=138) | 138 |
| [17. Uniform sampling and coherence](C26.pdf#page=151) | 151 |
| [18. Which sampling law buys the smallest bound?](C26.pdf#page=166) | 166 |
| [19. The variance of a sampled Gram matrix](C26.pdf#page=183) | 183 |
| [20. A simultaneous bound from matrix Chernoff](C26.pdf#page=198) | 198 |
| [21. The price of seeing every direction](C26.pdf#page=201) | 201 |
| [22. Estimating leverage before sampling](C26.pdf#page=206) | 206 |
| [23. The cross term the embedding misses](C26.pdf#page=210) | 210 |
| [24. Two tolerances for least squares](C26.pdf#page=217) | 217 |
| [25. A sketch as a change of coordinates](C26.pdf#page=221) | 221 |
| [26. Refinement with the true residual](C26.pdf#page=225) | 225 |
| [27. What a small computed residual certifies](C26.pdf#page=229) | 229 |
| [28. Leverage at a chosen resolution](C26.pdf#page=233) | 233 |
| [29. An effective dimension for sampling](C26.pdf#page=236) | 236 |
| [30. From one direction to a projection cost](C26.pdf#page=239) | 239 |
| [31. Finding the range before finding the factors](C26.pdf#page=244) | 244 |
| [32. A graph inside the sampled space](C26.pdf#page=248) | 248 |
| [33. What the extra Gaussian columns buy](C26.pdf#page=251) | 251 |
| [34. Spectral error and the shape of a tail](C26.pdf#page=254) | 254 |
| [35. Power iteration without forming a large power](C26.pdf#page=258) | 258 |
| [36. Keeping the Krylov history](C26.pdf#page=261) | 261 |
| [37. Return exactly k directions](C26.pdf#page=265) | 265 |
| [38. Principal components and ambiguous directions](C26.pdf#page=269) | 269 |
| [39. A positive approximation from one block of columns](C26.pdf#page=272) | 272 |
| [40. A fixed rank trace guarantee](C26.pdf#page=277) | 277 |
| [41. A shifted solve with a positive sketch](C26.pdf#page=280) | 280 |
| [42. Recovering coefficients in one pass](C26.pdf#page=283) | 283 |
| [43. Two subspaces and a streaming core](C26.pdf#page=287) | 287 |
| [44. Measure a residual with fresh randomness](C26.pdf#page=291) | 291 |
| [45. Stopping on evidence](C26.pdf#page=295) | 295 |
| [46. A trace from a quadratic form](C26.pdf#page=300) | 300 |
| [47. The price of an off-diagonal entry](C26.pdf#page=303) | 303 |
| [48. Confidence is a separate resource](C26.pdf#page=306) | 306 |
| [49. Pay exactly for a subspace](C26.pdf#page=309) | 309 |
| [50. An inverse accuracy law for positive matrices](C26.pdf#page=312) | 312 |
| [51. Exchange the pilot and the test](C26.pdf#page=315) | 315 |
| [52. All questions in one batch](C26.pdf#page=319) | 319 |
| [53. The measure seen by a vector](C26.pdf#page=322) | 322 |
| [54. Why k steps buy nearly twice as many moments](C26.pdf#page=325) | 325 |
| [55. The logarithm has two error budgets](C26.pdf#page=328) | 328 |
| [56. A preconditioner with a known determinant](C26.pdf#page=331) | 331 |
| [57. When one probe can be justified](C26.pdf#page=334) | 334 |
| [58. Enumerate every probe](C26.pdf#page=337) | 337 |
| [59. A control variate can beat deflation](C26.pdf#page=340) | 340 |
| [60. A decision under a product budget](C26.pdf#page=343) | 343 |
| [61. Reading guide and subject index](C26.pdf#page=347) | 347 |

[Research catalogue](../README.md)
