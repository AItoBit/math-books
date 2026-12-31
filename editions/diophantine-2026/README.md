# Number theory study editions · 2026

These eight English study drafts are organized around six subject sources.
They contain original exposition and selected Lean 4 proofs. They are
incomplete relative to the source volumes and should not be presented as
fully formalized editions.

## Reading catalogue

| Volume | Source | Formats |
| --- | --- | --- |
| Elementary Number Theory | T1 | [HTML](ElementaryNumberStudy.html) · [PDF](ElementaryNumberStudy.pdf) · [EPUB](ElementaryNumberStudy.epub) · [Verso](https://aitobit.github.io/math-books/MathBooks/ElementaryNumberStudy/) |
| Algebraic Number Theory | T2 | [HTML](AlgebraicNumberStudy.html) · [PDF](AlgebraicNumberStudy.pdf) · [EPUB](AlgebraicNumberStudy.epub) · [Verso](https://aitobit.github.io/math-books/MathBooks/AlgebraicNumberStudy/) |
| Analytic Number Theory | T3 | [HTML](AnalyticNumberStudy.html) · [PDF](AnalyticNumberStudy.pdf) · [EPUB](AnalyticNumberStudy.epub) · [Verso](https://aitobit.github.io/math-books/MathBooks/AnalyticNumberStudy/) |
| Elliptic Curves | T4 | [HTML](EllipticCurvesStudy.html) · [PDF](EllipticCurvesStudy.pdf) · [EPUB](EllipticCurvesStudy.epub) · [Verso](https://aitobit.github.io/math-books/MathBooks/EllipticCurvesStudy/) |
| Local Fields | T5 | [HTML](LocalFieldsStudy.html) · [PDF](LocalFieldsStudy.pdf) · [EPUB](LocalFieldsStudy.epub) · [Verso](https://aitobit.github.io/math-books/MathBooks/LocalFieldsStudy/) |
| Rational Approximation | T8 | [HTML](RationalApproximation.html) · [PDF](RationalApproximation.pdf) · [EPUB](RationalApproximation.epub) · [Verso](https://aitobit.github.io/math-books/MathBooks/RationalApproximation/) |
| Arithmetic of Transcendence | T8 | [HTML](ArithmeticTranscendence.html) · [PDF](ArithmeticTranscendence.pdf) · [EPUB](ArithmeticTranscendence.epub) · [Verso](https://aitobit.github.io/math-books/MathBooks/ArithmeticTranscendence/) |
| Diophantine Methods | T8 | [HTML](DiophantineMethods.html) · [PDF](DiophantineMethods.pdf) · [EPUB](DiophantineMethods.epub) · [Verso](https://aitobit.github.io/math-books/MathBooks/DiophantineMethods/) |

The executable literate sources live in `MathBooks/`. Their Verso versions
are included in the repository's literate site build.

## Attribution and license

Subject sources are Duc-Tam Nguyen, *Math 3.0*, volumes T1–T5 and T8,
2026. T1 is version 0.1.89. The other supplied volumes are version 0.1.93.
The source volumes state CC BY-NC-SA 4.0. These study drafts and their
original local proof code are distributed under CC BY-NC-SA 4.0,
https://creativecommons.org/licenses/by-nc-sa/4.0/ . Imported Mathlib
material retains its own license. No endorsement is implied.

## Verification and coverage

The proof scope and outstanding topics are recorded in each manuscript.
The repository's pinned toolchain is Lean 4.36.0 with Mathlib 4.36.0.
The standard build checks the imported manuscripts. Run
`lake build MathBooks` and `python3 editions/diophantine-2026/audit.py` to
reproduce the project and transitive axiom checks.

These drafts do not formalize all theorems, proofs or exercises in the
source volumes. In particular the major classification, analytic,
transcendence, modularity and local-field theorems remain to be developed.
