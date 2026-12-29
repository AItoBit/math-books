# C26 · Draft review

The priority list and research catalogue agree on *Randomized Numerical Linear
Algebra*, 350 PDF pages and prerequisites C3 and P8. The 120 priority rows
were checked against the catalogue for order, title, page target and
prerequisites. The editorial requirements are in the 35-section
*World-Class Mathematics Textbook* specification. The Atlas lists C26
under computation and connects its subject to editorial proposal E24.

Continue [PR #89](https://github.com/AItoBit/math-books/pull/89). It already has
a comparison of the English statements and the formal declarations. The
alternative [PR #88](https://github.com/AItoBit/math-books/pull/88) uses
the same paths and remains separate. This revision adds no new catalogue
or reader changes.

## Chapters 11 and 12 review

The [proof index](proofs.md) maps numbered arguments to exact source and
edition locations. The [correspondence table](Lean/Correspondence.md)
contains 53 reviewed numbered arguments out of 240. That figure measures
inspection, including cases with discrepancies. It cannot serve as a
coverage denominator for the whole book.

| Obligation | Statement | Argument | Review |
| --- | --- | --- | --- |
| 11.1 pair enumeration and count | Exact | Exact | The successor list has the strict second-index bound, counts each eligible pair once and appends no duplicate. The empty list is checked. |
| 11.2 simplex budget | Partial | Partial | The arithmetic is compiled. The monotonic logarithm comparison and its use with the Gaussian guarantee are still open in Lean. |
| 11.3 strict ranking under a margin | Exact | Exact | The ordered-ring interface supports the real argument. Three inequalities give the stated strict comparison without rounding or truncating subtraction. |
| 11.4 cleared projector | Partial | Partial | The coordinate-list proof checks the first two columns and first row. The permutation, rescaling and all-ones kernel statements still need a checked bridge. |
| 12.2 absorb the unknown norm | Exact | Exact | The proof uses subtraction and a strictly positive multiplier over an ordered ring. It uses no assumption on the conclusion. The radius-one-half interpretation is discussed below. |

Three of these five numbered comparisons meet both correspondence criteria.
The other 187 numbered arguments outside the correspondence table have yet to receive a
statement-by-statement review. Some earlier table entries are also partial.

The following adjacent unnumbered arguments belong in the proof inventory.
The labels are stable for this draft and refer to headings in
[the source](C26.lean).

| Obligation | Location | Evidence and remaining work |
| --- | --- | --- |
| 11-A · Distances reduce to normalized differences | Count the directions before the draw | Formalize scaling, zero differences and the invariance under reversing a pair. Proposition 11.1 supplies the pair enumeration. |
| 11-B · A union of failures has probability at most the sum | Count the directions before the draw | Formalize the pointwise indicator inequality and its passage to expectations with a common probability space. |
| 11-C · Gaussian pairwise guarantee | Count the directions before the draw | Combine 11-A, 11-B and the fixed-direction Gaussian tail estimate. Verify the logarithmic row threshold and the cases with fewer than two locations. |
| 11-D · Approximate nearest-neighbor guarantee | A selection guarantee | Formalize the comparison under an all-query-distances event and separate the guarantee for a fixed query from the guarantee for choosing among the original locations. |
| 11-E · Projection onto the all-ones orthogonal complement | An obstruction to extending the conclusion | Build the normalized linear map, verify its projector laws, and turn Exercise 11.4 into a counterexample on the full span. |
| 12-A · Existence and size of a spherical net | A packing argument | The numbered constant check does not prove disjointness, the volume estimate, or termination of the packing construction. |
| 12-B · Quadratic-form bound on the sphere | Capture the worst quadratic form | Formalize the eigenvector witness, bilinear expansion, and both Cauchy–Schwarz bounds. Lemma 12.2 handles the final scalar step. At radius one half the resulting inequality imposes no bound on the unknown norm. |
| 12-C · Uniform Gaussian embedding | An explicit Gaussian embedding | Compose the fixed-net argument and the Gaussian tail bound. Exercises 12.3 and 12.4 still need analytic links to their integer certificates. |

## Checks of this revision

- Lean 4.36.0 built the C26 book and companion targets with strict warnings.
  The audit checked 240 inline and 329 companion declarations and allowed
  only the standard axiom dependencies.
- The rendered PDF has 352 pages against the 350-page target. The edition
  builder compared the PDF, EPUB and HTML text and code with the canonical
  Lean source. It checked 425 internal PDF links. EPUBCheck 5.4.0 reported
  no errors or warnings. The revised proof pages were inspected visually.
- The edition manifest records SHA-256 digests of the regenerated source and
  reading files.

## Publication gates

- Extend the unnumbered obligation inventory to the other chapters.
- Formalize the open analytic and geometric steps with the repository's
  pinned dependencies and place their checked arguments next to the prose.
  The current C26 project builds against Lean's standard library.
- The PDF and EPUB use the existing shared renderer. The reproducible LaTeX
  manuscript requested for the final edition is outstanding.
- Recheck typography and references after closing mathematical gaps. Keep the
  page target at 350 and record the actual draft count in the edition manifest.
- Review the remaining exercises and solutions independently of their inline
  declaration counts. Merge and deployment remain gated on final verification.
