# Abstract Algebra

[Read by lesson](https://aitobit.github.io/math-books/read/abstract-algebra/) · [Verso](https://aitobit.github.io/math-books/MathBooks/AbstractAlgebra/) · [PDF](../AbstractAlgebra.pdf) · [Proof index](https://aitobit.github.io/math-books/verification/AbstractAlgebra/) · [Source](../../../MathBooks/AbstractAlgebra.lean)

A twelve-hour clock and a three-hour dial give different readings at the same instant. Which hours are indistinguishable on the second dial? Begin with the cover and use the same question to understand fibres, cosets and the first isomorphism theorem.

## Study routes

| Route | Lessons | Question to answer at the end |
| --- | --- | --- |
| Groups | 1–7 | Why does multiplying representatives give a well-defined product of classes? |
| Arithmetic | 8–10 | What can go wrong with uniqueness if the moduli share a factor? |
| Rational coordinates | 11–14 | Why does a zero composite fail to imply exactness? |
| Affine actions | 1–7, 15–16 | When must all the moves fix a common point? |
| Representations | 1–7, the integer steps in 16, 17–18 | Do trace and determinant identify the identity matrix? |

Use the chapter reader to reveal a hint, solution or Lean listing separately. In the PDF the argument and its declaration stay together. The subject index on page 51 links to the relevant lessons. The two alphabetical pages after it link to individual proofs.

## What Lean checks

The 109 named statements comprise 25 lemmas, 28 theorems, 19 worked examples, 24 exercises and 13 workshops. Each problem has an English hint, a full solution and a named Lean proof. Type definitions and instances are outside those counts.

| Result | Scope |
| --- | --- |
| [Clock reduction](https://aitobit.github.io/math-books/read/abstract-algebra/4/) | Natural representatives and explicit modular arithmetic. |
| [First isomorphism theorem](https://aitobit.github.io/math-books/read/abstract-algebra/6/) | The quotient has a group law. Its map preserves products, is injective and has the original image as its range. |
| [Integer ideals](https://aitobit.github.io/math-books/read/abstract-algebra/8/) | Every integer ideal has a nonnegative generator, including the zero ideal. |
| [Simultaneous congruences](https://aitobit.github.io/math-books/read/abstract-algebra/9/) | A supplied Bézout certificate gives existence and uniqueness modulo the product. |
| [Quadratic arithmetic](https://aitobit.github.io/math-books/read/abstract-algebra/11/) | A nonzero rational pair has a two-sided inverse for the displayed multiplication. |
| [Cohomology](https://aitobit.github.io/math-books/read/abstract-algebra/16/) | The quotient set of scalar cocycles has one element under the stated central element condition. |
| [Characters](https://aitobit.github.io/math-books/read/abstract-algebra/17/) | Rational two-by-two matrices. A representation by shears disproves the converse of the trace test. |

The [editorial review](../../../reviews/AbstractAlgebra.md) refers to the previous 23-page edition. Longer extensions such as Sylow theory, general polynomial division and field classification are outside this course.

## Reproduce the checks

The [standalone project](https://aitobit.github.io/math-books/verification/AbstractAlgebra/AbstractAlgebra.zip) uses Lean 4.36.0 and Std. Unpack it and run these commands from its directory.

    lake build
    lake env lean Audit.lean
    lake env leanchecker -v AbstractAlgebra

For the full repository use the commands below. The second command compares all six Year 2 courses with [Verification.md](../../../Verification.md). Pass `--update` only when intentionally regenerating the index.

    lake build MathBooks.AbstractAlgebra
    python tools/year2.py

## Rebuild the PDF

The manuscript in MathBooks/AbstractAlgebra.lean supplies both the prose and Lean listings. Typeset it with ReportLab 4.4.10, Source Serif 4 Regular, Source Sans 3 Regular and Semibold, and JuliaMono Regular. The title uses Source Serif 4 Regular when the optional Semibold file is absent. Run from the repository root.

    python tools/print_year2.py --fonts /path/to/fonts AbstractAlgebra
    python tools/catalog.py
    python tools/year2.py --update

The print command also regenerates the ten lesson diagrams, the page map and the source links. Check the first pages in the semester guide if the pagination changes.
