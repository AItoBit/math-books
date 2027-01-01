import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathBooks.InformationTheory

/-!
# Information Theory

Undergraduate draft, 2026. Familiarity with real logarithms and finite probability
is enough to read this chapter. Throughout, lengths are measured in nats.

## 1. Surprisal and two-point distributions

A sensor sends a pulse on one quarter of its readings. How much more surprising
is a pulse than a silence? Assign an event with positive probability {lit}`p`
the surprisal {lit}`-log p`. A pulse has surprisal {lit}`log 4`, whereas silence
has surprisal {lit}`log (4/3)`. The first is larger because the logarithm is
increasing.

If two events are independent, their joint probability is the product of their
probabilities. The logarithm of that product is the sum of the two logarithms.
Multiplying by minus one gives the following composition law. Positivity supplies
the nonzero hypotheses required by the logarithm identity.
-/

noncomputable def surprise (p : ℝ) : ℝ := -Real.log p

theorem surprise_mul {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    surprise (p * q) = surprise p + surprise q := by
  simp only [surprise, Real.log_mul hp.ne' hq.ne']
  ring

/-!
**Proposition 1.2.** An event with probability greater than zero and at most one has
nonnegative surprisal. Since log is increasing, its value at the probability
is at most log 1, which equals zero. Negating reverses the inequality.
-/

theorem surprise_nonneg {p : ℝ} (hp : 0 < p) (h₁ : p ≤ 1) :
    0 ≤ surprise p := by
  exact neg_nonneg.mpr (Real.log_nonpos hp.le h₁)

/-!
The entropy of a Bernoulli distribution is the weighted mean of the surprisals
of its two outcomes. We use the same formula at the endpoints, with zero
contribution for an outcome of mass zero.

**Exercise 1.3.** Prove that exchanging the labels of the outcomes leaves
entropy unchanged. Then prove entropy is nonnegative for a probability
strictly between zero and one.

**Hint.** Exchanging the labels replaces the parameter by its complement.
For the second assertion, check the sign of each weight and each surprisal.

**Solution.** The complement of the complement is the original parameter.
Expansion therefore swaps the two terms in the entropy sum. For the second
assertion both probabilities are positive and at most one. Each weighted term is a product
of nonnegative numbers by Proposition 1.2, so the sum is nonnegative.
-/

noncomputable def bernoulliEntropy (p : ℝ) : ℝ :=
  p * surprise p + (1 - p) * surprise (1 - p)

theorem bernoulliEntropy_compl (p : ℝ) :
    bernoulliEntropy (1 - p) = bernoulliEntropy p := by
  unfold bernoulliEntropy
  rw [show 1 - (1 - p) = p by ring]
  exact add_comm _ _

theorem bernoulliEntropy_nonneg {p : ℝ} (hp : 0 < p) (h₁ : p < 1) :
    0 ≤ bernoulliEntropy p := by
  have hq : 0 < 1 - p := sub_pos.mpr h₁
  exact add_nonneg
    (mul_nonneg hp.le (surprise_nonneg hp h₁.le))
    (mul_nonneg hq.le (surprise_nonneg hq (by linarith)))

/-!
## 2. Comparing two probability models

A model assigns probability q to a pulse, while calibration measurements give
probability p. Both are strictly between zero and one here. Acting on the
model incurs an expected logarithmic loss of −p log q − (1 − p) log(1 − q).
The excess over the loss under the calibrated model is the Bernoulli relative
entropy: p log(p/q) + (1 − p) log((1 − p)/(1 − q)).

**Theorem 2.1.** The excess loss is nonnegative. For positive x, log x ≤ x − 1
by the tangent bound to the logarithm at one. Use the bound at q/p and
multiply by the positive weight p to obtain p log(q/p) ≤ q − p. Apply the
same reasoning to the two complementary probabilities. The upper bounds add
to zero. Negating the resulting inequality gives the theorem.
-/

theorem bernoulli_relative_entropy_nonneg {p q : ℝ} (hp : 0 < p) (h₁p : p < 1)
    (hq : 0 < q) (h₁q : q < 1) :
    0 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have hp' : 0 < 1 - p := sub_pos.mpr h₁p
  have hq' : 0 < 1 - q := sub_pos.mpr h₁q
  have ha := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  have hb := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq' hp')) hp'.le
  have cancel (a b : ℝ) (hb : b ≠ 0) : b * (a / b - 1) = a - b := by
    field_simp
  rw [cancel q p hp.ne', Real.log_div hq.ne' hp.ne'] at ha
  rw [cancel (1 - q) (1 - p) hp'.ne', Real.log_div hq'.ne' hp'.ne'] at hb
  rw [Real.log_div hp.ne' hq.ne', Real.log_div hp'.ne' hq'.ne']
  nlinarith

end MathBooks.InformationTheory
