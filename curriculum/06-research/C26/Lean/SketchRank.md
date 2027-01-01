# C26 Chapter 22 — Rank after a change of coordinates

A sketch can destroy a direction even when the original matrix has full
column rank. To rule this out, compare squared distances between any two
outputs of the original map. If the sketched distance is zero, a lower
embedding bound forces the original distance to be zero. Separation then
identifies the outputs, and injectivity of the original map identifies
the inputs.

For the coordinate change, write the transformed map as A ∘ S. If
R ∘ S is the identity, S is injective. The same argument applies to
T ∘ A ∘ S, and the original lower bound can be evaluated at S u and S v.
In the QR application S represents the inverse triangular factor.
The certificate is conditional on the embedding bound and the inverse
identity. The formal file uses natural-valued energies, which cover the
integer-scaled example below. The real-valued QR construction and the
probability of obtaining the embedding still require separate proofs.

## Worked exercises

1. Let A be the identity on integer pairs and T keep only the first
   coordinate. Compare (0,0) and (0,1). Their original squared distance
   is 1 and their sketched squared distance is 0. No finite multiplier
   can give the required lower bound for all pairs. The Lean example
   establishes this for multiplier 3.

2. Suppose R(S x)=x for every input. If S u=S v, apply R to both sides.
   The inverse identity gives u=v. Thus composing an injective sketch
   with S preserves injectivity.

3. Suppose e(A u,A v) ≤ 3 f(T(A u),T(A v)). Substitute S u and S v
   for u and v. This gives the bound for the changed coordinates with
   the same multiplier. No extra distortion is introduced by this
   reindexing of the domain.

The statements and proofs are in [C26SketchRank.lean](C26SketchRank.lean).
Run `lean C26SketchRank.lean` with Lean 4.36.0. The file prints the
axiom dependencies of all nine results.
