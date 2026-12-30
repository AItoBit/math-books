# X12 · Quantum Topology

400 PDF pages · 75 chapters · 147 solved exercises · 21 figures

[PDF](X12.pdf) · [EPUB](X12.epub) · [Verso source](X12.lean) · [Offline HTML](X12.html)

This English working edition assumes X7, Topological Field Theory, A12, Geometric Representation Theory, and G21, Gauge Theory. Chapters 1–20 start with diagrams, the Kauffman bracket, Jones polynomial and braid groups. Chapters 21–40 develop the Temperley–Lieb calculus, colored invariants and ribbon categories. Chapters 41–60 study surgery, modular data, three-manifold invariants and field theories. The final part constructs the cube of resolutions and computes Khovanov homology in examples.

The conventions matter. For the bracket the circle factor is −A²−A⁻². The normalized Jones variable is t = A⁻⁴. The transition to integer-graded homology includes a change of variable and an unknot factor.

## Proof coverage

Lean 4.36.0 checks 296 named declarations. Each numbered result includes an English argument and a Lean statement specifying the checked claim. Some statements cover a finite model, a numerical implication or an intermediate step. The general theory also relies on mathematical arguments and cited results outside Lean. This working edition awaits independent review.

[Proof index](proofs.md) · [Lean dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Additional Lean 4 formalization

[Compile the book and supplement](Lean/README.md) · [Proofs](Lean/X12Lab/Formalization.lean) · [Example](Lean/X12Lab.lean) · [Axiom report](Lean/axioms.txt)

The supplement adds 36 public theorems beyond the 296 declarations in the Verso source. Run `lake build` in the Lean directory. The project uses only Lean 4.36.0 and its standard library.

Chapters 6–14 and 17–20 motivate a formal model of arbitrary signed two-strand braid words. The library proves cancellation, a normal form, detection of writhe by the through coefficient, support bounds, a mirror identity and a Jones skein relation at any position. It distinguishes the trefoil from its mirror. The construction starts with two-strand diagrams in the stated skein convention. It does not claim a classification of general links.

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [X12.lean](X12.lean) into its new MathBooks/Research/ subdirectory. Run `lake build :literateHtml` from that project root. Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `python tools/research_inline/build.py X12` in the repository root. The canonical [module](../../../MathBooks/Research/X12.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](X12.pdf#page=6) | 6 |
| [1. What does a crossing remember?](X12.pdf#page=10) | 10 |
| [2. Which changes of diagram are harmless?](X12.pdf#page=16) | 16 |
| [3. Linking number and writhe](X12.pdf#page=21) | 21 |
| [4. A narrow ribbon carries an integer](X12.pdf#page=26) | 26 |
| [5. A diagram with ends](X12.pdf#page=32) | 32 |
| [6. Replacing a crossing by a sum](X12.pdf#page=38) | 38 |
| [7. The bracket as a sum over states](X12.pdf#page=44) | 44 |
| [8. Two crossings that undo one another](X12.pdf#page=49) | 49 |
| [9. The third move on three strands](X12.pdf#page=54) | 54 |
| [10. Paying for a twist](X12.pdf#page=59) | 59 |
| [11. The Jones variable](X12.pdf#page=64) | 64 |
| [12. A Hopf link with both orientations](X12.pdf#page=69) | 69 |
| [13. The positive trefoil](X12.pdf#page=74) | 74 |
| [14. Mirror images and connected sums](X12.pdf#page=79) | 79 |
| [15. How extreme degrees survive](X12.pdf#page=84) | 84 |
| [16. Why reduced alternating diagrams are economical](X12.pdf#page=89) | 89 |
| [17. Reading a braid one layer at a time](X12.pdf#page=95) | 95 |
| [18. Closing a braid and changing its index](X12.pdf#page=101) | 101 |
| [19. The Burau representation on a row of colors](X12.pdf#page=106) | 106 |
| [20. Two routes to a Hecke relation](X12.pdf#page=112) | 112 |
| [21. What remains after resolving a tangle?](X12.pdf#page=117) | 117 |
| [22. The Temperley–Lieb algebra](X12.pdf#page=122) | 122 |
| [23. A crossing from two diagrams](X12.pdf#page=127) | 127 |
| [24. Closing the tower](X12.pdf#page=132) | 132 |
| [25. Partial closure and invisible diagrams](X12.pdf#page=137) | 137 |
| [26. The projector that kills every turn](X12.pdf#page=142) | 142 |
| [27. The Jones–Wenzl recursion](X12.pdf#page=147) | 147 |
| [28. Splitting a cable into colors](X12.pdf#page=153) | 153 |
| [29. The annulus and the colored Jones polynomial](X12.pdf#page=159) | 159 |
| [30. Twists, framings and channel eigenvalues](X12.pdf#page=165) | 165 |
| [31. Evaluating a colored Hopf link](X12.pdf#page=170) | 170 |
| [32. Bending an arrow](X12.pdf#page=175) | 175 |
| [33. Braiding, balancing and the ribbon trace](X12.pdf#page=181) | 181 |
| [34. The Reshetikhin–Turaev functor on tangles](X12.pdf#page=186) | 186 |
| [35. The tensor product for quantum sl₂](X12.pdf#page=192) | 192 |
| [36. A cup, a cap and a quantum crossing](X12.pdf#page=197) | 197 |
| [37. The irreducible behind a color](X12.pdf#page=202) | 202 |
| [38. Roots of unity and the negligible ideal](X12.pdf#page=207) | 207 |
| [39. Reflection and truncated SU(2) fusion](X12.pdf#page=213) | 213 |
| [40. Positive dimensions and the SU(2) matrix](X12.pdf#page=218) | 218 |
| [41. The slope of a filling](X12.pdf#page=224) | 224 |
| [42. The four-dimensional trace](X12.pdf#page=229) | 229 |
| [43. A rational linking form on torsion](X12.pdf#page=234) | 234 |
| [44. Sliding one handle over another](X12.pdf#page=239) | 239 |
| [45. What Kirby calculus asks of an invariant](X12.pdf#page=244) | 244 |
| [46. Plumbing a lens space](X12.pdf#page=249) | 249 |
| [47. From ribbon calculus to modular data](X12.pdf#page=254) | 254 |
| [48. The Kirby color and a sliding identity](X12.pdf#page=259) | 259 |
| [49. A normalized invariant of the boundary](X12.pdf#page=264) | 264 |
| [50. The semion calculation](X12.pdf#page=269) | 269 |
| [51. Lens spaces as tests of normalization](X12.pdf#page=274) | 274 |
| [52. The torus and its two preferred moves](X12.pdf#page=279) | 279 |
| [53. The projective action and the anomaly](X12.pdf#page=284) | 284 |
| [54. Gluing cobordisms and taking traces](X12.pdf#page=289) | 289 |
| [55. Sewing labeled surfaces](X12.pdf#page=295) | 295 |
| [56. Diagonalizing fusion and the Verlinde formula](X12.pdf#page=301) | 301 |
| [57. Counting states in higher genus](X12.pdf#page=306) | 306 |
| [58. An untwisted finite gauge theory](X12.pdf#page=311) | 311 |
| [59. Finite sums on a cut manifold](X12.pdf#page=316) | 316 |
| [60. State sums, centers and doubling](X12.pdf#page=322) | 322 |
| [61. Keep the states before adding them](X12.pdf#page=328) | 328 |
| [62. The algebra of a saddle](X12.pdf#page=333) | 333 |
| [63. Why two saddles commute](X12.pdf#page=337) | 337 |
| [64. The differential and its two degrees](X12.pdf#page=341) | 341 |
| [65. The polynomial returns](X12.pdf#page=345) | 345 |
| [66. What contracts at a curl?](X12.pdf#page=349) | 349 |
| [67. Integral cohomology of the Hopf link](X12.pdf#page=354) | 354 |
| [68. The trefoil complex through height two](X12.pdf#page=359) | 359 |
| [69. The trefoil has an integral obstruction](X12.pdf#page=364) | 364 |
| [70. Mark a point and remove one circle factor](X12.pdf#page=369) | 369 |
| [71. Lee's deformation of the circle algebra](X12.pdf#page=374) | 374 |
| [72. Reading the filtration one page at a time](X12.pdf#page=378) | 378 |
| [73. Orientation classes and the two filtration levels](X12.pdf#page=383) | 383 |
| [74. Rasmussen's invariant and smooth surfaces](X12.pdf#page=389) | 389 |
| [75. Reading guide and subject index](X12.pdf#page=395) | 395 |

[Research catalogue](../README.md)
