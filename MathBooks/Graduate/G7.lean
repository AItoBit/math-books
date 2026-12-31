import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Algebraic Varieties

## Common zero sets

For polynomials in variables indexed by σ over an integral domain K, a point is a function from σ to K. The locus of a family S consists of points at which every polynomial in S evaluates to zero. The empty family imposes no conditions.

### Argument

Adding equations can only shrink the locus. For two polynomials p and q, the product vanishes at a point exactly when at least one factor vanishes there. This uses the absence of zero divisors.

### Worked exercise

In one variable over the real numbers, describe the locus of X(X − 1).

### Solution

The product is zero exactly at 0 and 1. The conclusion follows from the zero-product property in the real numbers.

## Scope and next work

The full development remains to be written and formalized. Topics include Nullstellensatz, projective varieties, dimension, divisors, blowups and intersection theory.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G7: Algebraic Varieties*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G7
variable {K σ : Type*} [CommRing K] [IsDomain K]

def locus (S : Set (MvPolynomial σ K)) : Set (σ → K) :=
  {x | ∀ p ∈ S, MvPolynomial.eval x p = 0}

theorem locus_empty : locus (∅ : Set (MvPolynomial σ K)) = Set.univ := by
  ext x
  simp [locus]

theorem locus_union (S T : Set (MvPolynomial σ K)) :
    locus (S ∪ T) = locus S ∩ locus T := by
  ext x
  simp only [locus, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨hs, ht⟩ p (hp | hp)
    · exact hs p hp
    · exact ht p hp

theorem locus_product (p q : MvPolynomial σ K) :
    locus {p*q} = locus {p} ∪ locus {q} := by
  ext x
  simp [locus, mul_eq_zero]

theorem locus_antitone {S T : Set (MvPolynomial σ K)} (h : S ⊆ T) :
    locus T ⊆ locus S := by
  intro x hx p hp
  exact hx p (h hp)

end MathBooks.Graduate.G7
