import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open scoped BigOperators
noncomputable section

namespace N46

/-!
# Asymptotic Geometric Analysis

A study edition on finite concentration estimates · 2026

A recurring problem in high-dimensional geometry is to control the
fraction of points on which a quantity deviates from its typical value.
Finite weighted spaces let us prove the basic moment inequalities
without measure-theoretic prerequisites. The continuous setting and
sharp concentration on spheres and convex bodies remain open in this
draft.
-/

/-!
# 1. Weighted averages

A finite probability space consists of a finite collection of
outcomes with nonnegative weights adding to one. We first allow
arbitrary weights to separate algebraic identities from inequalities.

Exercise 1. Prove positivity of a weighted average.
-/
def avg {ι : Type*} [Fintype ι] (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

theorem avg_nonneg {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg w f := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)

theorem avg_le {ι : Type*} [Fintype ι] (w f g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) : avg w f ≤ avg w g := by
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

/-!
# 2. Constants and linearity

For normalized weights the average of a constant is that
constant. The sum and scalar multiplication identities hold
even before normalization.

Exercise 2. Evaluate a constant function.
-/
theorem avg_const {ι : Type*} [Fintype ι] (w : ι → ℝ) (c : ℝ)
    (hw : (∑ i, w i) = 1) : avg w (fun _ => c) = c := by
  unfold avg
  rw [← Finset.sum_mul, hw, one_mul]

theorem avg_add {ι : Type*} [Fintype ι] (w f g : ι → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_scale {ι : Type*} [Fintype ι] (w f : ι → ℝ) (c : ℝ) :
    avg w (fun i => c*f i) = c*avg w f := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-!
# 3. Markov's inequality

An outcome above a positive threshold contributes at least the
threshold times its weight to the average of a nonnegative function.
Summing gives the finite Markov inequality.

Exercise 3. Bound the total weight of the tail.
-/
def tailWeight {ι : Type*} [Fintype ι] (w f : ι → ℝ) (r : ℝ) : ℝ := by
  classical
  exact ∑ i, if r ≤ f i then w i else 0

theorem markov {ι : Type*} [Fintype ι] (w f : ι → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hr : 0 < r) :
    tailWeight w f r ≤ avg w f / r := by
  classical
  apply (le_div_iff₀ hr).2
  unfold tailWeight avg
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h (hw i)
  · simpa using mul_nonneg (hw i) (hf i)

/-!
# 4. Squared deviations

The second moment about a center measures the average squared
distance from that center. Markov's inequality applied to squared
deviations controls the weight of large deviations.

Exercise 4. Prove the squared-deviation bound.
-/
def deviation {ι : Type*} [Fintype ι] (w f : ι → ℝ) (c : ℝ) : ℝ :=
  avg w (fun i => (f i-c)^2)

theorem deviation_nonneg {ι : Type*} [Fintype ι] (w f : ι → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ deviation w f c := by
  exact avg_nonneg w _ hw (fun i => sq_nonneg _)

theorem chebyshev {ι : Type*} [Fintype ι] (w f : ι → ℝ) (c r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : 0 < r) :
    tailWeight w (fun i => (f i-c)^2) (r^2) ≤ deviation w f c / r^2 := by
  exact markov w _ _ hw (fun i => sq_nonneg _) (sq_pos_of_pos hr)

/-!
# 5. Centering at the mean

For normalized weights the squared deviation is minimized at the
mean. The difference between the two squared deviations is the
square of the difference between the centers.

Exercise 5. Expand the squared deviation.
-/
theorem deviation_expand {ι : Type*} [Fintype ι] (w f : ι → ℝ) (c : ℝ)
    (hw : (∑ i, w i) = 1) :
    deviation w f c = avg w (fun i => (f i)^2) - 2*c*avg w f + c^2 := by
  classical
  calc
    deviation w f c = ∑ i, (w i*(f i)^2 - (2*c)*(w i*f i) + w i*c^2) := by
      unfold deviation avg
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]
      unfold avg
      ring

theorem deviation_minimizes {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (c : ℝ) (hw : (∑ i, w i) = 1) :
    deviation w f c = deviation w f (avg w f) + (c - avg w f)^2 := by
  rw [deviation_expand w f c hw, deviation_expand w f (avg w f) hw]
  ring

theorem mean_best {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (c : ℝ) (hw : (∑ i, w i) = 1) : deviation w f (avg w f) ≤ deviation w f c := by
  rw [deviation_minimizes w f c hw]
  have h := sq_nonneg (c-avg w f)
  linarith

/-!
# 6. Variance and second moments

Variance is the second moment minus the square of the mean.
This identity is useful for calculations, while the centered
definition makes nonnegativity immediate.

Exercise 6. Compute the variance formula.
-/
theorem variance_formula {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (hw : (∑ i, w i) = 1) :
    deviation w f (avg w f) = avg w (fun i => (f i)^2) - (avg w f)^2 := by
  rw [deviation_expand w f (avg w f) hw]
  ring

theorem mean_square_bound {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i) = 1) :
    (avg w f)^2 ≤ avg w (fun i => (f i)^2) := by
  have h := deviation_nonneg w f (avg w f) hw
  rw [variance_formula w f hw1] at h
  linarith

/-!
# 7. A dimension-dependent estimate

Consider a point in a coordinate box with a probability
distribution. A bound on each coordinate's second moment yields
a bound on the mean squared length. No independence is needed.

Exercise 7. Exchange the sums over outcomes and coordinates.
-/
def lengthSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ j, (x j)^2

theorem average_length {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → ℝ) (x : ι → Fin n → ℝ) :
    avg w (fun i => lengthSq (x i)) = ∑ j, avg w (fun i => (x i j)^2) := by
  unfold avg lengthSq
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem average_length_bound {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → ℝ) (x : ι → Fin n → ℝ) (r : ℝ)
    (h : ∀ j, avg w (fun i => (x i j)^2) ≤ r) :
    avg w (fun i => lengthSq (x i)) ≤ (n : ℝ)*r := by
  rw [average_length]
  calc
    (∑ j, avg w (fun i => (x i j)^2)) ≤ ∑ _j : Fin n, r :=
      Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp

/-!
# 8. Radial tails

Squared length is nonnegative. Applying Markov to squared length
gives a radius estimate in terms of the second moment. This crude
bound can be sharpened when more information about the distribution
is available.

Exercise 8. Bound the weight outside a squared radius.
-/
theorem lengthSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ lengthSq x := by
  exact Finset.sum_nonneg fun j _ => sq_nonneg (x j)

theorem radial_tail {ι : Type*} [Fintype ι] {n : ℕ}
    (w : ι → ℝ) (x : ι → Fin n → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : 0 < r) :
    tailWeight w (fun i => lengthSq (x i)) r ≤
      (∑ j, avg w (fun i => (x i j)^2)) / r := by
  rw [← average_length]
  exact markov w _ r hw (fun i => lengthSq_nonneg _) hr

/-!
# 9. Orthogonal coordinate changes

A rotation of the plane preserves squared length. This
polynomial identity is the two-dimensional form of invariance
under an orthogonal transformation.

Exercise 9. Verify the rotation identity.
-/
theorem rotation (a b x y : ℝ) (h : a^2+b^2=1) :
    (a*x-b*y)^2+(b*x+a*y)^2 = x^2+y^2 := by
  calc
    _ = (a^2+b^2)*(x^2+y^2) := by ring
    _ = _ := by rw [h, one_mul]

theorem rotation_average {ι : Type*} [Fintype ι] (w x y : ι → ℝ)
    (a b : ℝ) (h : a^2+b^2=1) :
    avg w (fun i => (a*x i-b*y i)^2+(b*x i+a*y i)^2) =
      avg w (fun i => (x i)^2+(y i)^2) := by
  congr 1
  funext i
  exact rotation a b (x i) (y i) h

/-!
# 10. From moments to concentration

A small variance gives a small tail at any fixed positive
threshold. To obtain exponential concentration one needs
stronger hypotheses, such as control of exponential moments.
The estimate here remains valid without independence.

Exercise 10. Combine variance and the tail inequality.
-/
theorem mean_tail {ι : Type*} [Fintype ι] (w f : ι → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : 0 < r) :
    tailWeight w (fun i => (f i - avg w f)^2) (r^2) ≤
      deviation w f (avg w f) / r^2 :=
  chebyshev w f (avg w f) r hw hr

end N46
