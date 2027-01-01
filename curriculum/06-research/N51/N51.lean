import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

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
# 6. Linearity of the scalar mean

Uniform averaging respects addition and scaling. These identities
make the mean a linear functional on real-valued functions.

Exercise 6. Prove the two linearity laws by distributing finite sums.

Solution. Sum each function separately, then multiply by the
inverse group size. For scaling, pull the constant out of the
sum. Commutativity lets it pass through the normalizing factor.
Neither calculation uses the group operation.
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

/-!
# 7. Bounds for the mean

A pointwise upper bound passes to the mean. Applying this
to absolute values gives a bound for the signed mean as well.

Exercise 7. Control the absolute value by the mean of absolute values.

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
# 8. Scope

For a finite group, the whole group is a finite averaging set.
The resulting invariant vector provides a simple quantitative
illustration of the role of averaging. Property (T) for an
infinite group requires a fixed finite or compact test set
that controls all unitary representations. The finite-group
argument alone does not establish that general statement.
-/

end N51
