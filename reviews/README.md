# Mathematics textbook reviews

[Analysis on Manifolds · 24-page review and reading map](Manifolds-24.md) traces the introductory models into the 166-page edition.

[Discrete Mathematics · editorial review of 213 pages](Discrete-213-editorial.md) gives additions, cuts and revisions for each page at commit fd23d63. Use the linked source for the original pagination.


## Abstract Algebra and Discrete Mathematics

The following page numbers use the [reviewed edition](https://github.com/AItoBit/math-books/tree/fd23d6388ad2efb88bce896b50d4818b75527a36). The reviews distinguish mathematical gaps, teaching suggestions and verified statements.

| Volume | Pages reviewed | Reading edition |
| --- | ---: | --- |
| [Abstract Algebra](AbstractAlgebra.md) | 23 | [Revised course](../Year%202/Semester%201/algebra/README.md) |
| [Discrete Mathematics](Discrete-213-proof-review.md) | 213 | [Reader](https://aitobit.github.io/math-books/read/discrete/) |

## Discrete Mathematics · December 2026

[Teaching and proof review](Discrete-213-teaching.md) maps all 213 pages to Lean lines, supplies the balanced-prefix proof on p. 177 and traces the targets of 40 incorrect links.

[Read the page-by-page report](Discrete-213.md) · [Open the annotated PDF](Discrete-213.pdf)

[Additional teaching notes](Discrete-213-teaching-notes.md) give a classroom intervention for every page, with replacement hints, counterexamples and five suggested extensions.

Each of the 213 pages has a proposed addition, cut and revision. The annotated copy keeps the original page numbers and pairs the printed text with the recommendations. Use the coloured buttons to inspect the six priority pages.

[Second edition of Discrete Mathematics](discrete/edition-2-audit.md) covers 213 pages at fd23d63. It includes a list of 40 incorrect question or solution destinations, worked revisions and a [page register](discrete/edition-2-pages.json).

[Second-edition checklist](discrete/Second-edition.md) · [Print the 73-page checklist](discrete/Second-edition.pdf). All 213 pages have separate recommendations for additions, cuts and revisions, including 44 pages to review first.

## Earlier editions

[Read the 253-page Discrete Mathematics audit](Discrete-253-d92c705.md) for the edition at `d92c705`. It distinguishes previous fixes from remaining issues and gives an addition, a cut or move, and a revision for every page.

[Read the 213-page Discrete Mathematics audit](Discrete-213-fd23d63.md) for the edition at `fd23d63`. It includes three editing actions per page and two worked revisions.

## Previous editions

The page references in these two reports identify the [edition reviewed](https://github.com/AItoBit/math-books/tree/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c). Each row describes an addition, a cut or relocation, and a revision or check. The reports preserve the original pagination. Use the section headings to find the corresponding passages after reflow.

| Review | Pages reviewed | Revised text | Formal evidence |
| --- | ---: | --- | --- |
| [Geometry](Geometry.md) | 117 | [PDF](../Year%201/Semester%202/Geometry_in_Lean_4.pdf) · [Reader](https://aitobit.github.io/math-books/read/geometry/) | [Source](../MathBooks/Geometry.lean) · [Index](https://aitobit.github.io/math-books/verification/Geometry/) |
| [Discrete Mathematics](Discrete.md) | 212 | [PDF](../Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) · [Reader](https://aitobit.github.io/math-books/read/discrete/) | [Source](../MathBooks/Discrete.lean) · [Index](https://aitobit.github.io/math-books/verification/Discrete/) |

## What changed in the books

**Geometry.** The two compass constructions now have an exhaustiveness argument in §2. For a base of positive squared length, every equidistant point can be written on its perpendicular bisector, and a common point must use one of the two indicated parameters. Exercise 13.4 separates the altitude equations from the sign condition on the height. In §21 a new lemma bounds the number of common points when the centers differ. The counterexample with three collinear centers is now Exercise 21.8. The worked field argument in §28 explains the step from a geometric construction to its algebraic obstruction. The Lean obstruction starts with an extension of the specified degree.

**Discrete Mathematics.** The new argument in §6.3 counts allowed and forbidden extensions without truncated subtraction. The formal additions prove that the mask and strip generators produce no duplicates. The counting recurrence in §8.1 is now linked to the generating series in §8.R and the Fibonacci sequence in §E.3. The appendices and extensions occupy Chapters 14 and 15 in the web edition. The second edition includes 392 named results from the preceding revision. Three more proofs establish a general lemma for distinct prefixes, identify the tiling series coefficients and prove the Fibonacci shift for every natural index.

**Linear Algebra.** The [first-semester book](https://aitobit.github.io/math-books/read/linear-algebra/) now gives the ordered reduced-row uniqueness argument and an explicit basis completion in four dimensions. New proofs examine a 5 by 8 system, preservation of rank by a full-column-rank multiplier, best rank-one approximation for the given diagonal matrix, and uniqueness under the four Penrose identities. The [second-semester book](https://aitobit.github.io/math-books/read/operators/) covers different material.

## Limits of the checks

These are reviews of two specific editions. Some recommendations, including additional synthetic constructions, comparative models and extended projects, remain suggestions for future chapters. A label in the proof index refers to the displayed formal statement. A result about a chosen graph model does not certify every graph representation. The count of regular corner patterns does not by itself construct the corresponding solids. An optimal approximation of one diagonal matrix does not prove the full low-rank approximation theorem.

See the [build instructions](../README.md#build-the-web-edition) for the pinned project. The reports record a print page, source line and transitive axiom dependencies for each entry. The [Discrete Mathematics project](https://aitobit.github.io/math-books/verification/Discrete/Discrete.zip) includes the complete source and an independent replay command. A definition introduces a term or predicate and is counted separately from a proof.

## Further page reviews of Calculus II and Discrete Mathematics

Both reviews use physical pages in [the edition before revision](https://github.com/AItoBit/math-books/tree/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/Year%201). They distinguish changes already incorporated in the replacement from longer-term proposals by keeping the original findings here and the current verification records in the reading site.

| Review | Original pages | Named results in the replacement | Solved exercises |
| --- | ---: | ---: | ---: |
| [Calculus II](calculus/README.md) | 216 | [194](https://aitobit.github.io/math-books/verification/Calculus/) | 73 |
| [Discrete Mathematics](discrete/README.md) | 212 | [395](https://aitobit.github.io/math-books/verification/Discrete/) | 188 |

The replacement restores the full numbered proof collections, integrates hints, updates the practice booklet and repairs selected mathematical and editorial problems. Further work includes longer prerequisite chapters, general forms of selected finite models, and formal proofs of additional geometric and probabilistic modeling steps. The page registers preserve all recommendations, including those still outstanding.

For the other first-semester revision see the [Linear Algebra reading guide](../Year%201/Semester%201/linear-algebra/README.md).

## Smooth Manifolds and Discrete Mathematics

The [page review of Smooth Manifolds](Smooth-Manifolds.md) covers the original 41-page edition. The [Discrete Mathematics teaching notes](Discrete-213-teaching-notes.md) retain the page numbers of the 213-page edition. The revised books keep their original paths.

| Revised course | Text | Formal source |
| --- | --- | --- |
| Discrete Mathematics | [Third edition](../Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf) | [Lean and Verso](../MathBooks/Discrete.lean) |
| Smooth Manifolds | [Revised edition](../Year%204/Semester%202/SmoothManifolds.pdf) | [Lean and Verso](../MathBooks/SmoothManifolds.lean) |
