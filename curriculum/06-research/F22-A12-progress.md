# Working editions · F22 through A12

[Research index](README.md) · [Batch branch](https://github.com/AItoBit/math-books/tree/research/f22-f25-a12-inline-lean) · [Draft PR #62](https://github.com/AItoBit/math-books/pull/62) · [Build instructions](../../tools/research_inline/README.md)

These five manuscripts are in development. Page counts include the cover and contents. A check counts one named result, including worked exercises. Local proof steps belong to their enclosing result. The site build includes these editions on the [Research drafts shelf](https://aitobit.github.io/math-books/read/research/).

| Code | Title | Status | PDF pages / goal | Source | Editions | Checks |
| --- | --- | --- | ---: | --- | --- | ---: |
| F22 | [Proof Mining](F22/) | Draft | 350 / 350 | [Source](../../MathBooks/Research/F22.lean) | [PDF](F22/F22.pdf) · [EPUB](F22/F22.epub) · [Verso](F22/F22.lean) | [271](F22/proofs.md) |
| F23 | [Univalent Foundations](F23/) | Draft | 400 / 400 | [Source](../../MathBooks/Research/F23.lean) | [PDF](F23/F23.pdf) · [EPUB](F23/F23.epub) · [Verso](F23/F23.lean) | [429](F23/proofs.md) |
| F24 | [Large-Scale Formalization](F24/) | Draft | 400 / 400 | [Source](../../MathBooks/Research/F24.lean) | [PDF](F24/F24.pdf) · [EPUB](F24/F24.epub) · [Verso](F24/F24.lean) | [407](F24/proofs.md) |
| F25 | [Tensor Categories](F25/) | Draft | 400 / 400 | [Source](../../MathBooks/Research/F25.lean) | [PDF](F25/F25.pdf) · [EPUB](F25/F25.epub) · [Verso](F25/F25.lean) | [290](F25/proofs.md) |
| A12 | [Geometric Representation Theory](A12/) | Draft | 450 / 450 | [Source](../../MathBooks/Research/A12.lean) | [PDF](A12/A12.pdf) · [EPUB](A12/A12.epub) · [Verso](A12/A12.lean) | [318](A12/proofs.md) |

## Remaining work

- **F22** [Working edition 2](F22/) includes the challenge calculus, quantitative fixed point and Fejér arguments, finite probability and compactness. See the [review boundaries](F22/STATUS.md) before release.
- **F23** The expanded course builds a groupoid universe of sets and develops univalence in intensional type theory. The higher-type arguments remain prose proofs. A full internal formalization of them and independent editorial review remain open.
- **F24** Chapters 18 and 90–92 now include a measured term graph and a reproducible Lake experiment. The comparison contract is conditional. Independent review of prose, proof correspondence and transfer to larger projects remains open.
- **F25** The 400-page working edition constructs the Fibonacci example, compares associators and studies modules, centers and nonsemisimple examples. Independent mathematical and editorial review remains, particularly for the passage from checked models to general categorical arguments.
- **A12** The 450-page working edition now treats sheaf convolution, Springer theory, Hall algebras and geometric Satake. The use of general comparison theorems and the correspondence between calculations and geometric arguments still need independent review.

The source catalogue is unchanged at Git blob `e920a45c4217540053ef806fd96a5456557332da`. The first seven entries already had working copies at selection. See [#51](https://github.com/AItoBit/math-books/pull/51), [#52](https://github.com/AItoBit/math-books/pull/52), [#57](https://github.com/AItoBit/math-books/pull/57) and the separate F16 work in [#58](https://github.com/AItoBit/math-books/pull/58). Existing editions, including [F8](https://github.com/AItoBit/math-books/pull/49), still require their own inline coverage review before release under this standard.
