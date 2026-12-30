# A12 · Geometric Representation Theory

450 PDF pages · 82 chapters · 158 solved exercises · 18 figures

[PDF](A12.pdf) · [EPUB](A12.epub) · [Verso source](A12.lean) · [Offline HTML](A12.html)

This English working edition assumes A11, Algebraic Groups, and G14, Cohomology of Schemes. It develops the original three-point flag space into a study of geometric convolution. Chapters 6–23 construct the finite flag and Hecke examples. Chapters 24–42 develop the sheaf calculations. Chapters 43–60 treat Springer fibers and convolution on the Steinberg variety. Quiver representations and Hall multiplication occupy Chapters 61–70. The final part compares lattice chains with tensor products via geometric Satake.

A useful first calculation is the two-step modification in Chapters 73–74. Count intermediate lattices over a finite field and then compute the perverse direct image over the complex numbers. Chapter 80 reconciles the two answers.

## Proof coverage

Lean 4.36.0 checks 318 named declarations. Each numbered result includes an English argument and a Lean statement specifying the checked claim. Some statements cover a finite model, a numerical implication or an intermediate step. The general theory also relies on mathematical arguments and cited results outside Lean. This working edition awaits independent review.

[Proof index](proofs.md) · [Lean dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Additional Lean 4 formalization

[Compile the book and supplement](Lean/README.md) · [Proofs](Lean/A12Lab/Formalization.lean) · [Example](Lean/A12Lab.lean) · [Axiom report](Lean/axioms.txt)

The supplement adds 26 public theorems beyond the 318 declarations in the Verso source. Run `lake build` in the Lean directory. The project uses only Lean 4.36.0 and its standard library.

Chapters 15–16 and 19 motivate a general theory of integer-valued kernels on finite sets. The library proves associativity, both unit laws, independence of enumeration and transport under bijections. For an arbitrary forgetful map it derives a panel formula with varying fiber sizes. Assuming uniform fibers of size q + 1, it proves the Hecke relation T² = (q − 1)T + qI. The input is a finite map and its fiber count. Construction of a flag variety over a finite field is outside this statement.

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [A12.lean](A12.lean) into its new MathBooks/Research/ subdirectory. Run `lake build :literateHtml` from that project root. Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `python tools/research_inline/build.py A12` in the repository root. The canonical [module](../../../MathBooks/Research/A12.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](A12.pdf#page=7) | 7 |
| [1. What survives relabeling?](A12.pdf#page=12) | 12 |
| [2. The three flags](A12.pdf#page=15) | 15 |
| [3. Counting intermediate flags](A12.pdf#page=19) | 19 |
| [4. From a table to an operator](A12.pdf#page=22) | 22 |
| [5. Separating the constant direction](A12.pdf#page=26) | 26 |
| [6. What can a stabilizer see?](A12.pdf#page=30) | 30 |
| [7. A flag remembers an ordered basis imperfectly](A12.pdf#page=35) | 35 |
| [8. Reading an intersection table](A12.pdf#page=41) | 41 |
| [9. A permutation classifies a pair](A12.pdf#page=46) | 46 |
| [10. The free entries of a Schubert cell](A12.pdf#page=51) | 51 |
| [11. How cells meet their boundary](A12.pdf#page=57) | 57 |
| [12. One subspace and two coordinate systems](A12.pdf#page=62) | 62 |
| [13. A singularity visible from a graph chart](A12.pdf#page=67) | 67 |
| [14. The point count as a length polynomial](A12.pdf#page=73) | 73 |
| [15. Composition by counting a middle object](A12.pdf#page=78) | 78 |
| [16. A panel of neighboring flags](A12.pdf#page=84) | 84 |
| [17. Galleries and a braid in a projective plane](A12.pdf#page=89) | 89 |
| [18. Multiplying any orbit by a panel](A12.pdf#page=95) | 95 |
| [19. Forgetful maps become projections](A12.pdf#page=100) | 100 |
| [20. Finding the Steinberg representation](A12.pdf#page=105) | 105 |
| [21. A product with a variable parameter](A12.pdf#page=110) | 110 |
| [22. Reversing the parameter](A12.pdf#page=116) | 116 |
| [23. A self-dual basis and a surplus term](A12.pdf#page=122) | 122 |
| [24. From an open cover to an obstruction](A12.pdf#page=129) | 129 |
| [25. Local systems and a circuit around zero](A12.pdf#page=135) | 135 |
| [26. What a complex remembers](A12.pdf#page=140) | 140 |
| [27. Deriving global sections](A12.pdf#page=146) | 146 |
| [28. A stalk and a costalk at the same point](A12.pdf#page=152) | 152 |
| [29. Correspondences in six operations](A12.pdf#page=157) | 157 |
| [30. Duality exchanges the two tests](A12.pdf#page=163) | 163 |
| [31. From a sheaf to a function](A12.pdf#page=168) | 168 |
| [32. Support and the perverse heart](A12.pdf#page=174) | 174 |
| [33. Extending through a boundary](A12.pdf#page=179) | 179 |
| [34. How small must a resolution be?](A12.pdf#page=185) | 185 |
| [35. What the decomposition theorem supplies](A12.pdf#page=190) | 190 |
| [36. A threefold with two small resolutions](A12.pdf#page=196) | 196 |
| [37. The exceptional curve of a surface](A12.pdf#page=201) | 201 |
| [38. Recording every intermediate flag](A12.pdf#page=206) | 206 |
| [39. The geometric Hecke category](A12.pdf#page=212) | 212 |
| [40. Reading a Kazhdan–Lusztig polynomial](A12.pdf#page=218) | 218 |
| [41. A linear term at the flag 3412](A12.pdf#page=223) | 223 |
| [42. What changes after reduction?](A12.pdf#page=228) | 228 |
| [43. Reading a nilpotent matrix through its kernels](A12.pdf#page=234) | 234 |
| [44. Moving one box into a lower row](A12.pdf#page=240) | 240 |
| [45. Counting the directions of an orbit](A12.pdf#page=246) | 246 |
| [46. Why the cotangent bundle contains nilpotent matrices](A12.pdf#page=251) | 251 |
| [47. The matrix recovered by the moment map](A12.pdf#page=256) | 256 |
| [48. Resolving the cone by remembering a flag](A12.pdf#page=261) | 261 |
| [49. Two projective lines in a Springer fiber](A12.pdf#page=267) | 267 |
| [50. Cutting the fiber by its last hyperplane](A12.pdf#page=273) | 273 |
| [51. The top cells know standard tableaux](A12.pdf#page=279) | 279 |
| [52. A map exactly at the semismall bound](A12.pdf#page=285) | 285 |
| [53. Letting the eigenvalues separate](A12.pdf#page=290) | 290 |
| [54. Two actions on an ordering](A12.pdf#page=296) | 296 |
| [55. How the symmetric group reaches the nilpotent cone](A12.pdf#page=301) | 301 |
| [56. From top cohomology to a partition representation](A12.pdf#page=306) | 306 |
| [57. The components of the Steinberg variety](A12.pdf#page=312) | 312 |
| [58. Composing cycles rather than counting points](A12.pdf#page=317) | 317 |
| [59. The coefficient minus two](A12.pdf#page=324) | 324 |
| [60. A surface slice and two reflections](A12.pdf#page=330) | 330 |
| [61. When the arrow is the variable](A12.pdf#page=337) | 337 |
| [62. Orbit dimension without a quotient](A12.pdf#page=342) | 342 |
| [63. Resolving a matrix by its image](A12.pdf#page=347) | 347 |
| [64. Two arrows and a hidden intersection](A12.pdf#page=352) | 352 |
| [65. Extension spaces as a quotient](A12.pdf#page=357) | 357 |
| [66. Multiplication by counting subobjects](A12.pdf#page=362) | 362 |
| [67. Counting a flag in two orders](A12.pdf#page=368) | 368 |
| [68. A basis ordered by extensions](A12.pdf#page=373) | 373 |
| [69. The reverse arrow in the cotangent space](A12.pdf#page=378) | 378 |
| [70. One loop and two kinds of counting](A12.pdf#page=382) | 382 |
| [71. Lattices in a space of Laurent series](A12.pdf#page=387) | 387 |
| [72. Two integers for a lattice orbit](A12.pdf#page=392) | 392 |
| [73. Convolving two elementary modifications](A12.pdf#page=398) | 398 |
| [74. Where did the other class go?](A12.pdf#page=403) | 403 |
| [75. Longer chains and two-row tableaux](A12.pdf#page=408) | 408 |
| [76. The character calculation](A12.pdf#page=413) | 413 |
| [77. What geometric Satake asserts](A12.pdf#page=418) | 418 |
| [78. A weight functor under a microscope](A12.pdf#page=424) | 424 |
| [79. Which rank one group?](A12.pdf#page=429) | 429 |
| [80. Read a multiplicity from the leading term](A12.pdf#page=434) | 434 |
| [81. The commutant of four modifications](A12.pdf#page=439) | 439 |
| [82. Reading guide and subject index](A12.pdf#page=445) | 445 |

[Research catalogue](../README.md) · [Original draft in PR 62](https://github.com/AItoBit/math-books/pull/62)
