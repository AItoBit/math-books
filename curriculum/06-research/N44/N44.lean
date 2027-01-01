import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open WeakDual

noncomputable section
namespace N44

/-!
# Classification of C⋆-Algebras

A study edition on commutative algebras and projections, 2026

A commutative unital complex C⋆-algebra can be recovered from
continuous functions on its character space. Gelfand duality
provides this classification. The general noncommutative
classification problem requires additional invariants and
hypotheses and remains outside this draft.
-/

/-!
# 1. Star projections

A projection in a star ring is an idempotent that is also
self-adjoint. We use Mathlib's star-projection predicate and
extract the two equations separately.

Exercise 1. Recover both equations.
-/
variable {A : Type} [Ring A] [StarRing A]

theorem projection_equations (p : A) (hp : IsStarProjection p) :
    p*p = p ∧ star p = p :=
  ⟨hp.isIdempotentElem, hp.isSelfAdjoint⟩

/-!
# 2. Complementary projections

The complement of a projection is again a projection. The
products in either order vanish, even when the ring is not
commutative.

Exercise 2. Prove the complement and orthogonality identities.
-/
theorem complement (p : A) (hp : IsStarProjection p) :
    IsStarProjection (1-p) ∧ p*(1-p)=0 ∧ (1-p)*p=0 :=
  ⟨hp.one_sub, hp.mul_one_sub_self, hp.one_sub_mul_self⟩

/-!
# 3. Orthogonal sums

Two star projections with product zero have a star projection
as their sum. The adjoint equation also implies the product
in the reverse order is zero.

Exercise 3. Verify orthogonality in both orders.
-/
theorem reverse_orthogonal (p q : A) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p*q=0) : q*p=0 := by
  have hs := congrArg star h
  have hp' : star p = p := hp.isSelfAdjoint
  have hq' : star q = q := hq.isSelfAdjoint
  simpa [star_mul, hp', hq'] using hs

theorem projection_sum (p q : A) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p*q=0) : IsStarProjection (p+q) :=
  hp.add hq h

/-!
# 4. Norms of projections

In a C⋆-ring the norm of an element squared equals the norm
of its adjoint times itself. Applying this identity to a
nonzero projection gives norm one.

Exercise 4. Solve the resulting scalar equation.
-/
theorem projection_norm {B : Type} [NormedRing B] [StarRing B] [CStarRing B]
    (p : B) (hp : IsStarProjection p) (h0 : p ≠ 0) : ‖p‖ = 1 := by
  have hs : star p = p := hp.isSelfAdjoint
  have hi : p*p = p := hp.isIdempotentElem
  have h : ‖p‖ * ‖p‖ = ‖p‖ := by
    calc
      _ = ‖star p * p‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖p‖ := by rw [hs, hi]
  have hz : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have ht : ‖p‖ * (‖p‖-1) = 0 := by nlinarith
  rcases mul_eq_zero.mp ht with h' | h'
  · exact (hz h').elim
  · linarith

/-!
# 5. Characters

A character of a commutative unital complex C⋆-algebra is
represented in Mathlib by a point of its character space.
The Gelfand transform evaluates an element at each character.
The resulting function is continuous.

Exercise 5. State injectivity of the transform.
-/
variable {B : Type} [CommCStarAlgebra B]

theorem gelfand_injective : Function.Injective (gelfandTransform ℂ B) :=
  (gelfandTransform_bijective B).1

/-!
# 6. Separation by characters

Injectivity says that two elements agreeing at every character
are equal. This gives a concrete test for equality in the
commutative algebra.

Exercise 6. Prove separation.
-/
theorem characters_separate (a b : B)
    (h : ∀ φ : characterSpace ℂ B, φ a = φ b) : a=b := by
  apply gelfand_injective
  apply ContinuousMap.ext
  intro φ
  exact h φ

/-!
# 7. Recovering continuous functions

Surjectivity of the Gelfand transform gives an element for
every continuous function on the character space. Together
with separation this yields uniqueness of the element.

Exercise 7. Prove existence and uniqueness.
-/
theorem gelfand_representation (f : C(characterSpace ℂ B, ℂ)) :
    ∃! a : B, gelfandTransform ℂ B a = f := by
  obtain ⟨a, ha⟩ := (gelfandTransform_bijective B).2 f
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact gelfand_injective (hb.trans ha.symm)

/-!
# 8. Norm and spectrum

The representation preserves distances and spectra. These
properties explain why the continuous function model retains
the norm and spectral information of the original algebra.

Exercise 8. Derive the distance identity.
-/
theorem gelfand_distance (a b : B) :
    dist (gelfandTransform ℂ B a) (gelfandTransform ℂ B b) = dist a b :=
  (gelfandTransform_isometry B).dist_eq a b

theorem gelfand_spectrum (a : B) :
    spectrum ℂ (gelfandTransform ℂ B a) = spectrum ℂ a :=
  spectrum.gelfandTransform_eq a

/-!
# 9. The involution

The transform also preserves the star operation. In particular
self-adjoint elements give self-adjoint continuous functions.

Exercise 9. Verify preservation of self-adjointness.
-/
theorem gelfand_selfadjoint (a : B) (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (gelfandTransform ℂ B a) := by
  change star (gelfandTransform ℂ B a) = gelfandTransform ℂ B a
  rw [← gelfandTransform_map_star]
  have h : star a = a := ha
  rw [h]

/-!
# 10. Scope

The Gelfand results used in this edition are supplied by
Mathlib's commutative C⋆-algebra development. A classification
of general simple or noncommutative C⋆-algebras requires
additional material on ideals, traces and invariants.
-/

/-!
# 11. Norm preservation

The Gelfand transform preserves distance. Taking the second
point to be zero gives preservation of the norm.

Exercise 11. Deduce the norm identity from the distance identity.
-/
theorem gelfand_norm (a : B) : ‖gelfandTransform ℂ B a‖ = ‖a‖ := by
  simpa using gelfand_distance a 0

end N44
