import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open scoped BigOperators
noncomputable section
namespace N51

/-!
# Amenability and Property (T)

A study edition on averaging over finite groups, 2026

Averaging over a finite group produces invariant vectors and
quantitative bounds on their distance from almost invariant
vectors. This finite case illustrates two of the mechanisms
behind amenability and property (T). The general locally compact
and infinite discrete group theories remain open in this draft.
-/

/-!
# 1. Uniform means

A function on a finite group can be averaged by giving every
element the same weight. The identity element ensures the
cardinality is positive.

Exercise 1. Define the mean and evaluate constants.

Solution. The group contains its identity, so its cardinality is positive. For a constant a the sum is card(G)·a. Multiplying by the reciprocal of the positive cardinality gives a.
-/
variable {G : Type} [Group G] [Fintype G]

def mean (f : G → ℝ) : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ g, f g

theorem card_positive : (0 : ℝ) < Fintype.card G := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)

theorem mean_constant (a : ℝ) : mean (G := G) (fun _ => a) = a := by
  unfold mean
  simp [ne_of_gt (card_positive (G := G)), ← mul_assoc]

/-!
# 2. Translation invariance

Multiplication on the left permutes the elements of the group.
A sum over the permuted group is unchanged.

Exercise 2. Prove invariance of the mean.

Solution. The map g ↦ h g is bijective, with inverse g ↦ h⁻¹ g. Reindexing the sum leaves it unchanged. Positivity follows by summing nonnegative values and multiplying by a positive reciprocal.
-/
theorem mean_translate (f : G → ℝ) (h : G) :
    mean (fun g => f (h*g)) = mean f := by
  unfold mean
  have he : (∑ g : G, f (h*g)) = ∑ g : G, f g :=
    Equiv.sum_comp (Equiv.mulLeft h) f
  rw [he]

theorem mean_nonnegative (f : G → ℝ) (h : ∀ g, 0 ≤ f g) :
    0 ≤ mean f := by
  unfold mean
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt (card_positive (G := G))))
    (Finset.sum_nonneg fun g _ => h g)

/-!
# 3. Averaging a representation

Let a group act by linear equivalences on a real vector space.
Averaging the orbit of a vector yields an invariant vector.
This calculation needs no norm or completeness assumption.

Exercise 3. Prove invariance of the averaged vector.

Solution. For h in G, apply the linear map ρ(h) to the average and move it through the scalar and sum. The summands become ρ(hg)x. Left multiplication permutes G, giving the original average.
-/
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def average (ρ : G →* (E ≃ₗ[ℝ] E)) (x : E) : E :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, ρ g x

theorem average_invariant (ρ : G →* (E ≃ₗ[ℝ] E)) (x : E) (h : G) :
    ρ h (average ρ x) = average ρ x := by
  have he : (∑ g : G, ρ (h*g) x) = ∑ g : G, ρ g x :=
    Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g x)
  unfold average
  rw [map_smul, map_sum]
  congr 1
  simpa only [map_mul, mul_apply_eq_comp] using he

/-!
# 4. Projection onto invariants

An invariant vector is unchanged by averaging. Together with
translation invariance, this implies that averaging twice has
the same effect as averaging once.

Exercise 4. Prove the projection identities.

Solution. If x is invariant, each summand is x, and normalization gives x. The average is invariant by Chapter 3, so applying the fixed-vector identity to it proves idempotence.
-/
theorem average_fixed (ρ : G →* (E ≃ₗ[ℝ] E)) (x : E)
    (hx : ∀ g, ρ g x = x) : average ρ x = x := by
  unfold average
  simp only [hx, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (card_positive (G := G))), one_smul]

theorem average_idempotent (ρ : G →* (E ≃ₗ[ℝ] E)) (x : E) :
    average ρ (average ρ x) = average ρ x :=
  average_fixed ρ _ (average_invariant ρ x)

/-!
# 5. Quantitative approximation

Assume now that the vector space has a norm. If every group
translate of x is within ε of x, then the averaged invariant
vector is also within ε of x. The triangle inequality controls
the average of the displacements.

Exercise 5. Bound the displacement from the invariant vector.

Solution. Write x minus its average as the normalized sum of x minus each translate. The triangle inequality bounds the norm of the sum by the sum of norms, which is at most card(G) times ε. The normalization cancels this factor.
-/
theorem average_distance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : G →* (E ≃ₗ[ℝ] E)) (x : E) (ε : ℝ)
    (hx : ∀ g, ‖x - ρ g x‖ ≤ ε) : ‖x - average ρ x‖ ≤ ε := by
  have hc : (0 : ℝ) < Fintype.card G := card_positive
  have he : x - average ρ x =
      (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (x - ρ g x) := by
    unfold average
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hc), one_smul]
  have hs : ‖∑ g : G, (x - ρ g x)‖ ≤ (Fintype.card G : ℝ) * ε := by
    calc
      _ ≤ ∑ g : G, ‖x - ρ g x‖ := norm_sum_le _ _
      _ ≤ ∑ _g : G, ε := Finset.sum_le_sum fun g _ => hx g
      _ = _ := by simp
  rw [he, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (le_of_lt hc))]
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (le_of_lt hc))
    _ = ε := by field_simp


/-!
# 6. Linearity of averaging

The average of two orbits is the sum of their averages.
Scalar multiplication commutes with the finite sum.

Exercise 6. Prove the two linearity laws.

Solution. Expand the average, distribute the representation over
addition or scalar multiplication, and factor out the scalar.
-/
theorem average_add (ρ : G →* (E ≃ₗ[ℝ] E)) (x y : E) :
    average ρ (x+y) = average ρ x + average ρ y := by
  simp only [average, map_add, Finset.sum_add_distrib, smul_add]

theorem average_smul (ρ : G →* (E ≃ₗ[ℝ] E)) (c : ℝ) (x : E) :
    average ρ (c • x) = c • average ρ x := by
  simp only [average, map_smul, ← Finset.smul_sum]
  rw [smul_comm]

/-!
# 7. The complementary part

Subtracting the invariant average leaves a vector whose average
vanishes. This separates the fixed and nonfixed contributions.

Exercise 7. Compute the average of the difference.

Solution. Apply linearity to subtraction and use idempotence.
-/
theorem average_sub (ρ : G →* (E ≃ₗ[ℝ] E)) (x y : E) :
    average ρ (x-y) = average ρ x - average ρ y := by
  simp only [average, map_sub, Finset.sum_sub_distrib, smul_sub]

theorem average_residual (ρ : G →* (E ≃ₗ[ℝ] E)) (x : E) :
    average ρ (x - average ρ x) = 0 := by
  rw [average_sub, average_idempotent, sub_self]

/-!
# 8. Characterizing invariant vectors

The range of the averaging map consists precisely of invariant
vectors. Every average is invariant, and an invariant vector is
its own average.

Exercise 8. Prove the equivalence.

Solution. For the forward implication replace the vector by its
average and use invariance. The reverse implication is the
fixed-vector identity.
-/
theorem invariant_iff_average (ρ : G →* (E ≃ₗ[ℝ] E)) (x : E) :
    (∀ g, ρ g x = x) ↔ average ρ x = x := by
  constructor
  · exact average_fixed ρ x
  · intro hx g
    calc
      ρ g x = ρ g (average ρ x) := by rw [hx]
      _ = average ρ x := average_invariant ρ x g
      _ = x := hx

/-!
# 9. Distance from a fixed vector

The quantitative estimate in Chapter 5 bounds the distance to
an invariant vector. Applying it with the average itself gives
an explicit witness to the approximation.

Exercise 9. Package the invariant witness and its bound.

Solution. Choose the averaged vector. Its invariance follows
from reindexing the group sum, and the distance bound follows
from the triangle inequality.
-/
theorem invariant_approximation {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : G →* (E ≃ₗ[ℝ] E)) (x : E) (ε : ℝ)
    (hx : ∀ g, ‖x - ρ g x‖ ≤ ε) :
    ∃ y : E, (∀ g, ρ g y = y) ∧ ‖x-y‖ ≤ ε := by
  exact ⟨average ρ x, average_invariant ρ x, average_distance ρ x ε hx⟩


/-!
# 10. Invariant means are linear

The uniform mean respects addition and scalar multiplication.
Together with positivity, normalization and translation invariance,
these identities give the finite-group invariant mean.

Exercise 10. Prove the linearity identities.

Solution. Distribute the sum over f and h, and distribute the
normalizing factor over the resulting two sums. For scaling, pull the
common factor out of the sum and commute it past the reciprocal
cardinality. In the function space the value of c acting on f at g
is c times f evaluated at g, so the scalar-action statement is the
same identity written in module notation. Neither calculation uses
the group operation.
-/
omit [Group G] in
theorem mean_add (f h : G → ℝ) :
    mean (fun g => f g + h g) = mean f + mean h := by
  simp [mean, Finset.sum_add_distrib, mul_add]

omit [Group G] in
theorem mean_scale (a : ℝ) (f : G → ℝ) :
    mean (fun g => a * f g) = a * mean f := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

omit [Group G] in
theorem mean_smul (c : ℝ) (f : G → ℝ) : mean (c • f) = c * mean f :=
  mean_scale c f

/-!
# 11. Right invariance

Right multiplication also permutes the elements of a finite group.
Consequently the uniform mean is invariant on both sides.

Exercise 11. Prove right invariance.

Solution. Reindex the sum by the bijection g ↦ g h.
-/
theorem mean_translate_right (f : G → ℝ) (h : G) :
    mean (fun g => f (g*h)) = mean f := by
  unfold mean
  have he : (∑ g : G, f (g*h)) = ∑ g : G, f g :=
    Equiv.sum_comp (Equiv.mulRight h) f
  rw [he]

/-!
# 12. A finite test set for invariant approximation

A single finite test set suffices for the estimate when G is
finite. If every displacement on that set is at most ε, an
invariant vector lies within ε of the original vector. The test
set is independent of the representation.

Exercise 12. Exhibit the test set and invariant vector.

Solution. Take the whole group as the test set. The averaged vector
is invariant, and the distance estimate follows from the average
of the displacement norms.
-/
theorem finite_test_approximation {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : G →* (E ≃ₗ[ℝ] E)) (x : E) (ε : ℝ)
    (hx : ∀ g ∈ (Finset.univ : Finset G), ‖x - ρ g x‖ ≤ ε) :
    ∃ y : E, (∀ g, ρ g y = y) ∧ ‖x-y‖ ≤ ε := by
  apply invariant_approximation ρ x ε
  intro g
  exact hx g (Finset.mem_univ g)

/-!
# 13. Bounds for the mean

A pointwise upper bound passes to the mean. Applying this
to absolute values gives a bound for the signed mean as well.

Exercise 13. Prove that any pointwise upper bound passes to the mean.
Control the absolute mean by the mean of absolute values, and deduce
an estimate from a uniform bound on the absolute readings.

Solution. First average the nonnegative function a minus f.
Linearity identifies its mean with a minus the mean of f. Next
apply the triangle inequality to the sum of f and multiply by the
positive reciprocal of the group size. This bounds the absolute
mean by the mean of the absolute values, to which the first
argument applies. Cancellation can be strict. The readings 1 and
−1 have mean zero, while both absolute readings equal one.
-/
theorem mean_le (f : G → ℝ) (a : ℝ) (h : ∀ g, f g ≤ a) : mean f ≤ a := by
  have hn := mean_nonnegative (fun g => a - f g) (fun g => sub_nonneg.mpr (h g))
  have he : mean (fun g => a - f g) = a - mean f := by
    have eq : (fun g => a - f g) = (fun g => a + (-1) * f g) := by
      funext g
      ring
    rw [eq, mean_add, mean_constant, mean_scale]
    ring
  rw [he] at hn
  linarith

theorem abs_mean_le (f : G → ℝ) : |mean f| ≤ mean (fun g => |f g|) := by
  unfold mean
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt (card_positive (G := G))))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (le_of_lt (card_positive (G := G))))

theorem mean_bound (f : G → ℝ) (a : ℝ) (h : ∀ g, |f g| ≤ a) :
    |mean f| ≤ a :=
  (abs_mean_le f).trans (mean_le _ a h)

/-!
# 14. Scope

For a finite group the whole group is a test set. The infinite
case requires a fixed finite or compact test set controlling
all unitary representations. The finite average does not by
itself establish this general statement.
-/

end N51
