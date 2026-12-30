# C26 · Randomized Numerical Linear Algebra

350 PDF pages · 61 chapters · 122 solved exercises · 20 figures

[PDF](C26.pdf) · [EPUB](C26.epub) · [Verso source](C26.lean) · [Offline HTML](C26.html) · [XeLaTeX export](Latex/README.md)

This research working edition assumes C3, Numerical Linear Algebra, and P8, High-Dimensional Probability. Chapters 1–15 explain what a random embedding has to preserve. Chapters 16–30 develop leverage sampling, regression and numerical stability. Chapters 31–45 study low-rank compression, Krylov methods and independent validation. Chapters 46–60 compare matrix-free trace estimators and log-determinant strategies. Chapter 61 includes the reading guide and index.

The exact census in Chapters 58–60 compares two directions for deflation with a correlated control. It also shows why a leave-one-out error bar can vanish on an inaccurate estimate.

[Experiment source](Experiment/reproduce.py) · [Exact results](Experiment/results.json)

Run `python Experiment/reproduce.py` in this directory using Python 3.10 or newer. The output reproduces the included JSON with no third-party packages or random seed.

In Chapter 1, a deterministic fallback gets the right answer on average just as often as a fair coin. Its worst input fares worse. The [row access experiment](Experiment/row_access.py) counts actual calls and losses for all 27,300 combinations of input and seed. Run `python Experiment/row_access.py` and compare the [exact census](Experiment/row_access.json). Each of the 30 inputs succeeds on 819 of 910 seeds. Fixing the fallback at +1 reduces the guarantee from 9/10 to 4/5.

The [lower-tail experiment](Experiment/lower_tail.py) counts the energies of twelve independent sign rows exactly. For the input (1,1), changing a strict threshold to an inclusive one changes the probability from 79/4096 to 299/4096. Run `python Experiment/lower_tail.py` and compare the [full histograms](Experiment/lower_tail.json) with the [finite sign proofs](Lean/C26Lab/Binary.lean).

In Chapter 23, drawing the first row with probability three quarters gives a mean local fit of one half. Pooling two normal equations gives an expected coefficient of five sixteenths. Run [the exact experiment](Experiment/pooled_fit.py) with Python 3 and compare [the results](Experiment/pooled_fit.json). Proposition 23.5 explains why the two procedures have different limits.

Chapter 20 proves the matrix Chernoff bound for the common finite sampling law, applies it to the actual sampled Gram, gives a 48,000-draw leverage certificate, and checks the weighted draw after proposal selection on a separate pilot space. The [source notices](ATLAS/README.md) document the proof used for the matrix exponential comparison.

## Proof coverage

**Draft.** The [review record](STATUS.md) distinguishes exact matches from partial numerical checks and tracks unnumbered arguments. The full proof inventory and publication review remain open.

This working edition has 626 inline Lean declarations and 1277 public companion theorems. Several helpers can support a single argument. The [comparison of 626 numbered arguments](Lean/Correspondence.md) covers Chapters 1–60. In particular it distinguishes the input assumptions from the conclusions of the formal statements. Where an initial calculation proves only part of the argument, the table identifies the follow-up statements and their assumptions. Some inline proofs establish only a numerical consequence or a restricted model.

[Proof index](proofs.md) · [Inline dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## The last missing direction

[Chapter 21](C26.pdf#page=166) starts from a matrix with equal leverage scores. Fix a sample size and count the directions still missing. Alternatively, keep sampling until the last direction appears and measure the waiting time. The two questions lead to different estimates. [Theorem 21.70](C26.pdf#page=198) returns to the original row experiment and derives a necessary sample size from the simultaneous lower embedding inequality.

## Counting products in trace estimation

For a matrix with 80,000 columns, should you read the diagonal one entry at a time? [Exercise 50.16](C26.pdf#page=314) budgets 7,174 matrix products to reach a specified accuracy and confidence under the hypotheses of Theorem 50.15. The ceiling in that calculation is applied to the reciprocal before the multiplication by six.

[Chapter 47](C26.pdf#page=265) computes the variance of a single reading. [Chapter 48](C26.pdf#page=283) builds confidence from independent readings. [Chapter 49](C26.pdf#page=293) separates a measured subspace from a random correction. [Chapter 50](C26.pdf#page=307) asks what the measured subspace has to achieve to make this worthwhile.

## Additional Lean 4 formalization

[Verification guide](Lean/README.md) · [Companion modules](Lean/C26Lab/) · [Example](Lean/C26Lab.lean) · [Axiom report](Lean/axioms.txt)

Run `python verify.py` inside Lean with Python 3.10 or newer and Lean 4.36.0 available. It builds the book and companion modules, checks the index against the source and audits the names and dependencies of all 1903 public theorems. The Gaussian estimates for a shared sketch and the strong law for pooled fits use the repository’s pinned Mathlib. The companion library continues to use Std.

The [projection argument](Lean/C26Lab/Locations.lean) gives a finite distance test that misses an entire direction. The [sign-row analysis](Lean/C26Lab/Binary.lean) proves a one-sided concentration estimate using finite averages. The [conditional sampling proof](Lean/C26Lab/Deviation.lean) handles independent draws from a fixed mixed matrix. The [coverage calculation](Lean/C26Lab/Coverage.lean) compares independent words with sampling without replacement.

The [row query model](Lean/C26Lab/Query.lean) charges actual runs on promised inputs. The [sketch comparison](Lean/C26Lab/Transfer.lean) derives a sharp loss ratio from a single embedding event and tests equality on a family of plane examples. The [dimension argument](Lean/C26Lab/Dimension.lean) constructs a hidden row for any undersized right map. The [trace proof](Lean/C26Lab/Trace.lean) recovers the symmetric part from all quadratic readings.

Chapters 46–48 motivate the finite sign experiment. The supplement constructs the full sign ensemble by coordinate flips, uses permutation cancellation to prove orthogonality of distinct pair characters, and proves unbiasedness, an exact variance identity and a tail estimate. Entries are integral, with an arbitrary diagonal and a duplicate-free list of strictly upper-triangular pairs. The imported example checks the Chapter 58 census in four dimensions. Analytic concentration theorems and floating-point error models remain separate mathematical inputs.

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory. In that project put [C26.lean](C26.lean) and [C26Support](MathBooks/Research/C26Support/) under `MathBooks/Research/`. Keep the [source notices and licenses](ATLAS/) with any copy of the support files. From the project root, fetch the Mathlib dependencies for the book and its support modules and build the HTML.

```sh
find MathBooks/Research -name '*.lean' -exec awk '/^(public )?import Mathlib\./ {print $NF}' {} + |
  sort -u | xargs lake exe cache get
lake build :literateHtml
```

Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `lake env python tools/research_inline/build.py C26` in the repository root. The canonical [module](../../../MathBooks/Research/C26.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](C26.pdf#page=6) | 6 |
| [1. The row that decides a fit](C26.pdf#page=8) | 8 |
| [2. The choice of a coordinate system](C26.pdf#page=11) | 11 |
| [3. A small residual can hide a large coefficient](C26.pdf#page=13) | 13 |
| [4. The scale on which to compare errors](C26.pdf#page=15) | 15 |
| [5. A guarantee with the quantifiers in order](C26.pdf#page=17) | 17 |
| [6. Embed the residual family](C26.pdf#page=19) | 19 |
| [7. The angle that improves the loss bound](C26.pdf#page=21) | 21 |
| [8. A sketch made of fair signs](C26.pdf#page=23) | 23 |
| [9. Buying confidence with repetitions](C26.pdf#page=25) | 25 |
| [10. A Gaussian calculation with constants](C26.pdf#page=27) | 27 |
| [11. How many lengths must survive?](C26.pdf#page=34) | 34 |
| [12. From a finite net to an entire sphere](C26.pdf#page=42) | 42 |
| [13. Exponential accuracy from binary randomness](C26.pdf#page=51) | 51 |
| [14. Spread the mass before taking samples](C26.pdf#page=69) | 69 |
| [15. A complete transform followed by a short read](C26.pdf#page=77) | 77 |
| [16. A row seen from the column space](C26.pdf#page=95) | 95 |
| [17. Uniform sampling and coherence](C26.pdf#page=104) | 104 |
| [18. Which sampling law buys the smallest bound?](C26.pdf#page=114) | 114 |
| [19. The variance of a sampled Gram matrix](C26.pdf#page=126) | 126 |
| [20. A simultaneous bound from matrix Chernoff](C26.pdf#page=136) | 136 |
| [21. The price of seeing every direction](C26.pdf#page=166) | 166 |
| [22. Estimating leverage before sampling](C26.pdf#page=199) | 199 |
| [23. The cross term the embedding misses](C26.pdf#page=201) | 201 |
| [24. Two tolerances for least squares](C26.pdf#page=206) | 206 |
| [25. A sketch as a change of coordinates](C26.pdf#page=209) | 209 |
| [26. Refinement with the true residual](C26.pdf#page=211) | 211 |
| [27. What a small computed residual certifies](C26.pdf#page=214) | 214 |
| [28. Leverage at a chosen resolution](C26.pdf#page=217) | 217 |
| [29. An effective dimension for sampling](C26.pdf#page=219) | 219 |
| [30. From one direction to a projection cost](C26.pdf#page=221) | 221 |
| [31. Finding the range before finding the factors](C26.pdf#page=224) | 224 |
| [32. A graph inside the sampled space](C26.pdf#page=227) | 227 |
| [33. What the extra Gaussian columns buy](C26.pdf#page=229) | 229 |
| [34. Spectral error and the shape of a tail](C26.pdf#page=231) | 231 |
| [35. Power iteration without forming a large power](C26.pdf#page=234) | 234 |
| [36. Keeping the Krylov history](C26.pdf#page=236) | 236 |
| [37. Return exactly k directions](C26.pdf#page=239) | 239 |
| [38. Principal components and ambiguous directions](C26.pdf#page=242) | 242 |
| [39. A positive approximation from one block of columns](C26.pdf#page=244) | 244 |
| [40. A fixed rank trace guarantee](C26.pdf#page=247) | 247 |
| [41. A shifted solve with a positive sketch](C26.pdf#page=249) | 249 |
| [42. Recovering coefficients in one pass](C26.pdf#page=251) | 251 |
| [43. Two subspaces and a streaming core](C26.pdf#page=254) | 254 |
| [44. Measure a residual with fresh randomness](C26.pdf#page=257) | 257 |
| [45. Stopping on evidence](C26.pdf#page=260) | 260 |
| [46. A trace from a quadratic form](C26.pdf#page=263) | 263 |
| [47. The price of an off-diagonal entry](C26.pdf#page=265) | 265 |
| [48. Confidence is a separate resource](C26.pdf#page=283) | 283 |
| [49. Pay exactly for a subspace](C26.pdf#page=293) | 293 |
| [50. An inverse accuracy law for positive matrices](C26.pdf#page=307) | 307 |
| [51. Exchange the pilot and the test](C26.pdf#page=319) | 319 |
| [52. All questions in one batch](C26.pdf#page=322) | 322 |
| [53. The measure seen by a vector](C26.pdf#page=325) | 325 |
| [54. Why k steps buy nearly twice as many moments](C26.pdf#page=328) | 328 |
| [55. The logarithm has two error budgets](C26.pdf#page=331) | 331 |
| [56. A preconditioner with a known determinant](C26.pdf#page=334) | 334 |
| [57. When one probe can be justified](C26.pdf#page=337) | 337 |
| [58. Enumerate every probe](C26.pdf#page=339) | 339 |
| [59. A control variate can beat deflation](C26.pdf#page=342) | 342 |
| [60. A decision under a product budget](C26.pdf#page=345) | 345 |
| [61. Reading guide and subject index](C26.pdf#page=348) | 348 |

[Research catalogue](../README.md)
