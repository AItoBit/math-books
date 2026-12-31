import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MathBooks.StatisticsFoundations

/-!
# Statistics

Undergraduate draft, 2026. We begin with the problem of summarizing a short
list of numerical observations. We use algebra and finite sums.

## 1. A center for measurements

Three repeats of a physical measurement give 2, 4 and 9. The arithmetic mean
is 5. The residuals from that value are −3, −1 and 4, and they add to zero.
The residual identity is a useful diagnostic before measuring spread.

**Theorem 1.1.** For a finite sample with n observations and mean m,
the sum of the residuals is zero. Sum the observation terms and the
constant terms separately. The first sum is nm by the mean equation,
and the second contains n copies of −m.

Lean expresses the mean condition as the sum equation. When the sample is
nonempty it uniquely fixes m. On an empty sample the identity still holds,
and no mean is specified by that equation.
-/

theorem sum_residuals_eq_zero {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ℝ)
    (hm : (∑ i ∈ s, x i) = (s.card : ℝ) * m) :
    (∑ i ∈ s, (x i - m)) = 0 := by
  simp [Finset.sum_sub_distrib, hm, nsmul_eq_mul]

/-!
## 2. Squared deviations and the least-squares center

For the same three measurements the sum of squared deviations from 5 is
26. Try the center 6 instead. The squared deviations add to 29. Moving the
center by one has added one squared unit per observation.

**Theorem 2.1.** At any candidate center a, the sum of squared deviations
equals the sum at the mean plus n times (a − m)². Expand each deviation as
the residual from m plus m − a. Summing the cross term gives twice m − a
times the sum of residuals, which vanishes by Theorem 1.1. The constant
square contributes one copy per observation.
-/

theorem sum_squares_decomposition {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (m a : ℝ) (hm : (∑ i ∈ s, x i) = (s.card : ℝ) * m) :
    (∑ i ∈ s, (x i - a)^2) =
      (∑ i ∈ s, (x i - m)^2) + (s.card : ℝ) * (a - m)^2 := by
  calc
    _ = ∑ i ∈ s, ((x i - m)^2 + (2 * (m - a)) * (x i - m) + (a - m)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_residuals_eq_zero s x m hm,
        mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-!
**Exercise 2.2.** Show that the mean minimizes the sum of squared deviations.

**Solution.** The sum at any other center is the sum at the mean plus a
nonnegative term. Both the sample size and the squared displacement from
the mean are nonnegative.
-/

theorem mean_minimizes_sum_squares {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (m a : ℝ) (hm : (∑ i ∈ s, x i) = (s.card : ℝ) * m) :
    (∑ i ∈ s, (x i - m)^2) ≤ ∑ i ∈ s, (x i - a)^2 := by
  rw [sum_squares_decomposition s x m a hm]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end MathBooks.StatisticsFoundations
