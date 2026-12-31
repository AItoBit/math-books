import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathBooks.StochasticProcessesFoundations

/-!
# Stochastic Processes

Undergraduate draft, 2026. A two-state Markov chain is the running example.
We assume familiarity with elementary conditional probability and powers.

## 1. Follow the probability of a state

A machine alternates between running and offline. From the running state it
goes offline with probability a. From the offline state it returns to running
with probability b. With current offline probability p, the next offline
probability is (1 − p)a + p(1 − b). This formula comes from the two disjoint
ways the next state can be offline.

**Theorem 1.1.** For a + b positive, the value a/(a + b) is a fixed point of
the update. Substitute this value. Multiplying the fixed-point equation by
the positive denominator reduces it to an identity in a and b. If the
transition rates lie between zero and one, the fixed point is a probability.
-/

noncomputable def offlineUpdate (a b p : ℝ) : ℝ := (1 - p) * a + p * (1 - b)

theorem offline_fixed_point {a b : ℝ} (h : 0 < a + b) :
    offlineUpdate a b (a / (a + b)) = a / (a + b) := by
  unfold offlineUpdate
  field_simp [h.ne']
  <;> ring

/-!
## 2. Compare different initial distributions

Suppose two maintenance teams disagree about the machine's initial status.
One team assigns offline probability p, the other q. Both use the same
transition rates. Their difference in offline forecasts evolves by a
one-step multiplier.

**Theorem 2.1.** After n steps the difference is (1 − a − b) to the power n
times the initial difference p − q. The one-step difference follows by
expanding the two updates and canceling the constant a. At step zero the
multiplier is one. In the induction step multiply the old difference by
one further factor.
-/

noncomputable def offlineAfter (a b p : ℝ) : ℕ → ℝ
  | 0 => p
  | n + 1 => offlineUpdate a b (offlineAfter a b p n)

theorem offlineAfter_difference (a b p q : ℝ) (n : ℕ) :
    offlineAfter a b p n - offlineAfter a b q n = (1 - a - b)^n * (p - q) := by
  induction n with
  | zero => simp [offlineAfter]
  | succ n ih =>
    rw [offlineAfter, offlineAfter, pow_succ]
    calc
      _ = (1 - a - b) * (offlineAfter a b p n - offlineAfter a b q n) := by
        unfold offlineUpdate
        ring
      _ = _ := by rw [ih]; ring

/-!
**Exercise 2.2.** Set a + b = 1. What happens to two forecasts after one update?

**Solution.** The one-step difference becomes zero because the multiplier
1 − a − b is zero. Thus both initial forecasts give the same one-step
probability.
-/

theorem offlineUpdate_eq_if_sum_eq_one {a b : ℝ} (h : a + b = 1) (p q : ℝ) :
    offlineUpdate a b p = offlineUpdate a b q := by
  have hstep := offlineAfter_difference a b p q 1
  have hzero : 1 - a - b = 0 := by linarith
  simpa [offlineAfter, hzero, sub_eq_zero] using hstep

end MathBooks.StochasticProcessesFoundations
