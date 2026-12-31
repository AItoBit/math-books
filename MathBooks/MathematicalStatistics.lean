import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MathBooks.MathematicalStatistics

/-!
# Mathematical Statistics

Undergraduate draft, 2026. This chapter assumes elementary probability and the
algebra of squares. Its finite model can be studied before measure theory.

## 1. Identifying a parameter from loss

A sensor reports either 0 or 1. If its chance of reporting 1 is p, how should
we quote a single prediction a before seeing the reading? With squared error,
the losses are a² when the reading is 0 and (1 − a)² when it is 1. Risk is the
expected loss under the distribution of that reading.

**Theorem 1.1.** The Bernoulli risk is the sum of p(1 − p) and (a − p)².
Expand the two terms of the weighted loss. The coefficient of a² is one,
the coefficient of a is −2p, and the constant is p. Completing the square
gives the identity. For a numerical check, at p = 1/4 the risk of predicting
zero is 1/4, while predicting 1/4 lowers it to 3/16.
-/

noncomputable def bernoulliRisk (p a : ℝ) : ℝ :=
  (1 - p) * a^2 + p * (1 - a)^2

theorem bernoulliRisk_decomposition (p a : ℝ) :
    bernoulliRisk p a = p * (1 - p) + (a - p)^2 := by
  unfold bernoulliRisk
  ring

/-!
**Corollary 1.2.** Predicting p minimizes the risk. In the decomposition the
first term is independent of the action. The square is nonnegative for
every action and equals zero at p. The algebraic theorem quantifies over
all real values of p. Its interpretation as an expectation applies for
p between zero and one.
-/

theorem bernoulliRisk_minimum (p a : ℝ) :
    bernoulliRisk p a ≥ bernoulliRisk p p := by
  rw [bernoulliRisk_decomposition p a, bernoulliRisk_decomposition p p]
  nlinarith [sq_nonneg (a - p)]

/-!
**Exercise 1.3.** Show that any action with the minimum risk must equal p.
Then show that an action whose risk exceeds the minimum by at most ε has
squared distance from p at most ε.

**Hint.** Use the exact excess risk in both parts.

**Solution.** Subtracting the risk at p leaves (a − p)². A zero square forces
a − p = 0. For the second claim expand the assumed risk inequality, cancel the
common term, and read off the bound.
-/

theorem bernoulliRisk_eq_minimum {p a : ℝ} :
    bernoulliRisk p a = bernoulliRisk p p ↔ a = p := by
  rw [bernoulliRisk_decomposition p a, bernoulliRisk_decomposition p p]
  constructor
  · intro h
    have hz : (a - p)^2 = 0 := by linarith
    rw [pow_two] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)
  · rintro rfl
    rfl

theorem square_error_le_of_risk_le {p a ε : ℝ}
    (h : bernoulliRisk p a ≤ bernoulliRisk p p + ε) :
    (a - p)^2 ≤ ε := by
  rw [bernoulliRisk_decomposition p a, bernoulliRisk_decomposition p p] at h
  linarith

/-!
## 2. Why a likelihood threshold is useful

For each outcome of a finite experiment let p be its mass under the null
hypothesis and q its mass under the alternative. A randomized test specifies
a rejection probability at each outcome. Let k be a nonnegative threshold.
Propose a test that rejects when q − kp is positive and accepts when it is
negative. At points where q − kp is zero, any rejection probability gives the
same contribution to the difference between power and k times test size.

**Theorem 2.1.** Suppose an alternative test has size at most that of the
proposed test. Its power is then at most the proposed test's power. At each
outcome multiply the signed difference q − kp by the difference in rejection
probabilities. The product is nonnegative: when the first factor is positive
the proposed test uses probability one, and when it is negative the proposed
test uses zero. At a tie it vanishes. Sum this pointwise inequality. The
result says the difference in power is at least k times the difference in
size, which is nonnegative by assumption.
-/

theorem finite_likelihood_threshold {ι : Type*} (s : Finset ι)
    (p q test proposed : ι → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (ht : ∀ i ∈ s, 0 ≤ test i ∧ test i ≤ 1)
    (hpos : ∀ i ∈ s, k * p i < q i → proposed i = 1)
    (hneg : ∀ i ∈ s, q i < k * p i → proposed i = 0)
    (hsize : (∑ i ∈ s, p i * test i) ≤ ∑ i ∈ s, p i * proposed i) :
    (∑ i ∈ s, q i * test i) ≤ ∑ i ∈ s, q i * proposed i := by
  have individual (i : ι) (hi : i ∈ s) :
      q i * test i - k * (p i * test i) ≤
        q i * proposed i - k * (p i * proposed i) := by
    have nonneg : 0 ≤ (q i - k * p i) * (proposed i - test i) := by
      rcases lt_trichotomy (k * p i) (q i) with h | h | h
      · rw [hpos i hi h]
        exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (ht i hi).2)
      · rw [h, sub_self, zero_mul]
      · rw [hneg i hi h, zero_sub]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (neg_nonpos.mpr (ht i hi).1)
    linarith
  have total := Finset.sum_le_sum individual
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at total
  linarith [mul_le_mul_of_nonneg_left hsize hk]

end MathBooks.MathematicalStatistics
