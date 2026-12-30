# C26 · Golden–Thompson proof sources

The four Lean modules under `MathBooks/Research/C26Support` are the Apache-2.0
proofs from the [Palomar port](https://github.com/VictorLiwentao/fc-palomar-proofs/tree/abdf6f9fd14f158fdee42d91129a158da6b0f23a/FCPalomar/OQP40GoldenThompson)
of [Meta's ATLAS proof](https://github.com/facebookresearch/atlas-lean/tree/d24183892a69db8c643952f7d335601c241eb883).
This edition adjusts Lake import paths and selects the Markdown parser for
the upstream documentation. The proof bodies are unchanged. The original
copyright and derivation notices, licenses, and authorship information
accompany these sources. The result uses Schur triangularization, a dyadic trace bound and
the Lie–Trotter product formula. The C26 manuscript proves the real
complexification step and audits the transitive axiom dependencies of its
application. The existing pinned Mathlib and Lean version suffice.
