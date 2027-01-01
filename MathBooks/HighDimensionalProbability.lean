import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace MathBooks.HighDimensionalProbability

/-!
# High-Dimensional Probability

Undergraduate draft, 2026. This chapter assumes familiarity with expectation,
independence and exponentials. Its Lean proofs use the probability library's
formulation of moment-generating functions.

## 1. How independent noise adds

Suppose four channels report independent centered errors, each with variance
proxy one. A variance proxy controls the exponential moments of an error:
for every real t, the expectation of exp(tX) is bounded by exp(ct²/2),
where c is the proxy. The definition also requires integrability of the
exponential for every t. These hypotheses are packaged in
{lit}`HasSubgaussianMGF`.

**Theorem 1.1.** A finite sum of independent sub-Gaussian errors is
sub-Gaussian with proxy equal to the sum of the proxies. For each fixed t,
independence factors the exponential moment of the sum into a product of
moments. Apply the moment bound to each factor. Multiplying the resulting
exponentials adds the exponents and leaves the sum of the proxies multiplying
t²/2. Independence also gives integrability of the product. In Lean the
library theorem encapsulates these two steps.
-/

theorem sum_has_proxy {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} {c : ι → ℝ≥0} {s : Finset ι}
    (hind : iIndepFun X μ) (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, c i) μ :=
  HasSubgaussianMGF.sum_of_iIndepFun hind hX

/-!
**Theorem 1.2.** For a nonnegative threshold u and a positive total proxy C,
the probability that the sum reaches u is at most exp(−u²/(2C)). For
positive u, apply Markov's inequality to the positive exponential of the sum
with t = u/C. The resulting exponent is Ct²/2 − tu. Substituting t and
simplifying gives −u²/(2C). At u = 0 the estimate is the bound by one.
Lean uses Mathlib's Chernoff inequality after applying Theorem 1.1.

The Lean version also allows a zero proxy. In that case the quotient in the
exponent is zero under Lean's convention, and the theorem gives the bound
by one.
-/

theorem sum_upper_tail {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} {c : ι → ℝ≥0} {s : Finset ι}
    (hind : iIndepFun X μ) (hX : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-u^2 / (2 * ∑ i ∈ s, (c i : ℝ))) := by
  simpa only [NNReal.coe_sum] using (sum_has_proxy hind hX).measure_ge_le hu

/-!
**Exercise 1.3.** Compute the upper-tail estimate at threshold 4 for the
four-channel model. State the estimate using an exponential, then compare it
with the bound of one at threshold zero.

**Hint.** Add the four variance proxies before substituting the threshold.

**Solution.** The total proxy is 4, so the exponent becomes −16/8 = −2,
giving exp(−2). At zero the exponent is zero and the bound is one.
The threshold measures a deviation of the sum, in the same units as each
error.
-/

theorem four_channel_upper_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hX : ∀ i < 4, HasSubgaussianMGF (X i) 1 μ) :
    μ.real {ω | 4 ≤ ∑ i ∈ Finset.range 4, X i ω} ≤ Real.exp (-2) := by
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind hX
    (ε := 4) (by norm_num)
  norm_num at h ⊢
  exact h

/-!
## 2. Control both signs

An error may be large in either direction. A reported magnitude can exceed
u because the signed error exceeds u or because its negative exceeds u.
A sub-Gaussian variable with proxy c also has a sub-Gaussian negative with
the same proxy. Replacing t by −t in the exponential moment bound proves
this since (−t)² = t².

**Theorem 2.1.** The probability of magnitude at least u is at most twice
the one-sided bound. The event is the union of the two tail events, by the
formula for absolute value as the maximum of a number and its negative.
Bound the measure of the union by the sum of the measures and use Chernoff
on both terms. The estimate applies even when the two tail events overlap,
as they can at u = 0.
-/

theorem absolute_upper_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ |X ω|} ≤ 2 * Real.exp (-u^2 / (2 * c)) := by
  have events : {ω | u ≤ |X ω|} = {ω | u ≤ X ω} ∪ {ω | u ≤ (-X) ω} := by
    ext ω
    simp [abs_eq_max_neg, le_max_iff]
  rw [events, two_mul]
  exact (measureReal_union_le _ _).trans
    (add_le_add (hX.measure_ge_le hu) (hX.neg.measure_ge_le hu))

end MathBooks.HighDimensionalProbability
