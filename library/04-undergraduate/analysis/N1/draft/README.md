# N1 · Calculus review

The order sheet assigns N1 a 550-page target and calls for reviewing [Real Analysis](https://aitobit.github.io/math-books/read/real-analysis/) first. Its chapters 7–15 already provide a route from limits through differentiation, mean values, integration and numerical integration. The [Calculus Proof Companion](https://aitobit.github.io/math-books/read/calculus-proof-companion/) supplements that route with eleven checked results on elementary derivatives, remainder and secant identities, and interval integrals. The repository's Calculus II is separately catalogued under N2.

The first proposed addition connects the quadratic remainder in the companion to Newton's method. It gives a quantitative result for a single step and a two-step rational certificate. Those are the new obligations in this draft. The review does not yet establish complete coverage of the print exercises or the textbook target. The published companion is the intended home for this material after review.

- [Lesson and worked exercises](chapters/newton-square-root.md)
- [Canonical Lean source and axiom reports](proofs/NewtonSquareRoot.lean)

Replay with `lake env lean library/04-undergraduate/analysis/N1/draft/proofs/NewtonSquareRoot.lean`. Compilation and the reported axioms still need verification on the pinned toolchain. The existing public editions are intact. Once the proof passes, compare with the original print reading, prepare the complete exercise inventory, and extract the same source into the companion's editions.
