# F25 · Tensor Categories

**English working edition** · 400 PDF pages · 72 chapters · 290 checked results including 135 solved exercises · 14 diagrams

[PDF](F25.pdf) · [EPUB](F25.epub) · [Standalone HTML](F25.html) · [Verso module](F25.lean) · [Editable source](../../../MathBooks/Research/F25.lean)

Two categories have the same simple objects and multiplication table. Why can a single minus sign determine whether we can forget the grading and preserve the tensor product? The course follows this question from the pentagon to graded vector spaces and central objects.

The catalogue prerequisites are [F14 · Monoidal Categories](../../../library/05-graduate/foundations/F14/) and [A9 · Lie Algebras](../../../library/04-undergraduate/algebra/A9/). The first five chapters provide a short diagnostic. Chapter 72 includes an annotated reading guide and a subject index.

## Reading routes

- **A first calculation** · Read Chapters 1–5 and 26–31. Construct the Fibonacci associator, compare the two matrix products and test the duality maps.
- **Graded examples** · Read Chapters 32–44 and 53–57. Identify the two sign choices, then distinguish central objects with double crossings.
- **Representation theory** · Read Chapters 16–18, 45–52 and 58–62. Continue with the projective modules in Chapters 69–71.
- **Seminars** · Work through Jones projections in Chapters 63–65 or metric quotients and local modules in Chapters 66–68.

## Scope of verification

Lean checks each named declaration at its displayed level of generality. Some declarations verify concrete coefficients, finite models or intermediate identities. The surrounding categorical constructions, linear extensions and cited classification results also use mathematical arguments outside those declarations. The volume awaits independent review.

[Proof index with page references](proofs.md) · [Lean dependencies](axioms.txt) · [Audit](audit.json) · [Edition and hashes](edition.json) · [Rebuild](../../../tools/research_inline/README.md) · [Original draft in PR 62](https://github.com/AItoBit/math-books/pull/62)

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](F25.pdf#page=6) | 6 |
| [1. Reading the pentagon](F25.pdf#page=11) | 11 |
| [2. A string that will not straighten](F25.pdf#page=14) | 14 |
| [3. Multiplicities and a fusion rule](F25.pdf#page=17) | 17 |
| [4. Recovering a missing factor](F25.pdf#page=21) | 21 |
| [5. Testing a proposed dimension](F25.pdf#page=24) | 24 |
| [6. What a tensor must remember](F25.pdf#page=27) | 27 |
| [7. A proof by rotating trees](F25.pdf#page=34) | 34 |
| [8. Transporting a tensor](F25.pdf#page=41) | 41 |
| [9. What linearity adds](F25.pdf#page=48) | 48 |
| [10. The universal property of a pure tensor](F25.pdf#page=54) | 54 |
| [11. Reading a tensor of matrices](F25.pdf#page=60) | 60 |
| [12. Which cup belongs to this cap?](F25.pdf#page=65) | 65 |
| [13. Moving an input across a Hom](F25.pdf#page=71) | 71 |
| [14. The order of two returning strands](F25.pdf#page=77) | 77 |
| [15. Closing a strand](F25.pdf#page=83) | 83 |
| [16. A group acts on a tensor](F25.pdf#page=89) | 89 |
| [17. Averaging a projection](F25.pdf#page=95) | 95 |
| [18. A short exact sequence that refuses to split](F25.pdf#page=100) | 100 |
| [19. Counting copies without choosing them](F25.pdf#page=107) | 107 |
| [20. The positive cone and its completion](F25.pdf#page=112) | 112 |
| [21. Frobenius reciprocity](F25.pdf#page=117) | 117 |
| [22. Reading a fusion matrix](F25.pdf#page=121) | 121 |
| [23. A positive dimension for every simple](F25.pdf#page=125) | 125 |
| [24. When each column is a permutation](F25.pdf#page=131) | 131 |
| [25. The standard plane of the symmetric group](F25.pdf#page=136) | 136 |
| [26. An infinite list of rank two tables](F25.pdf#page=142) | 142 |
| [27. Growth and the two roots](F25.pdf#page=147) | 147 |
| [28. From multiplicity to a basis of paths](F25.pdf#page=151) | 151 |
| [29. A matrix for three Fibonacci labels](F25.pdf#page=156) | 156 |
| [30. The pentagon on four X inputs](F25.pdf#page=161) | 161 |
| [31. Rigidity and the realization question](F25.pdf#page=167) | 167 |
| [32. A basis indexed by a group](F25.pdf#page=173) | 173 |
| [33. Reading a scalar from the pentagon](F25.pdf#page=178) | 178 |
| [34. Changing the chosen multiplication maps](F25.pdf#page=183) | 183 |
| [35. Two associators on two lines](F25.pdf#page=188) | 188 |
| [36. Cups and the fiber functor obstruction](F25.pdf#page=193) | 193 |
| [37. Two hexagons](F25.pdf#page=198) | 198 |
| [38. The super sign](F25.pdf#page=203) | 203 |
| [39. The semion and its reverse](F25.pdf#page=208) | 208 |
| [40. Exchanging three strands](F25.pdf#page=213) | 213 |
| [41. Transparent charges](F25.pdf#page=219) | 219 |
| [42. Twists and quadratic forms](F25.pdf#page=224) | 224 |
| [43. Fourier inversion from double crossings](F25.pdf#page=229) | 229 |
| [44. Gauss sums and a modular relation](F25.pdf#page=234) | 234 |
| [45. Algebras inside a tensor category](F25.pdf#page=240) | 240 |
| [46. Free modules and the unit test](F25.pdf#page=246) | 246 |
| [47. Sliding a factor across a tensor sign](F25.pdf#page=252) | 252 |
| [48. When a category acts on another](F25.pdf#page=258) | 258 |
| [49. A scalar at a stabilizer](F25.pdf#page=264) | 264 |
| [50. Internal endomorphisms](F25.pdf#page=269) | 269 |
| [51. Why composition reverses the product](F25.pdf#page=274) | 274 |
| [52. A module with just one simple](F25.pdf#page=279) | 279 |
| [53. The Drinfeld center](F25.pdf#page=284) | 284 |
| [54. Conjugation forced by a crossing](F25.pdf#page=290) | 290 |
| [55. One fiber per conjugacy class](F25.pdf#page=295) | 295 |
| [56. Eight simple objects from six elements](F25.pdf#page=300) | 300 |
| [57. Detecting a central object by double crossings](F25.pdf#page=305) | 305 |
| [58. How an algebra acts twice](F25.pdf#page=310) | 310 |
| [59. The antipode as a convolution inverse](F25.pdf#page=315) | 315 |
| [60. Primitive elements and the Lie algebra rule](F25.pdf#page=320) | 320 |
| [61. Recovering an algebra from what was forgotten](F25.pdf#page=326) | 326 |
| [62. Four dimensions and a nonsplit extension](F25.pdf#page=332) | 332 |
| [63. A seminar on adjacent projections](F25.pdf#page=339) | 339 |
| [64. Four strands and two matrix blocks](F25.pdf#page=344) | 344 |
| [65. The missing four-strand projector](F25.pdf#page=350) | 350 |
| [66. Which charges can become invisible?](F25.pdf#page=356) | 356 |
| [67. From a metric quotient to local modules](F25.pdf#page=362) | 362 |
| [68. Two ways to finish the condensation](F25.pdf#page=369) | 369 |
| [69. Projective covers for a group of order two](F25.pdf#page=377) | 377 |
| [70. A Cartan matrix with one entry](F25.pdf#page=383) | 383 |
| [71. Two rings for one tensor category](F25.pdf#page=388) | 388 |
| [72. What survives a change of description?](F25.pdf#page=395) | 395 |

[Batch status](../F22-A12-progress.md) · [Research catalogue](../README.md)
