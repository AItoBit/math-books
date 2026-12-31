import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathBooks.ProbabilityFoundations

/-!
# Probability

Undergraduate draft, 2026. All calculations take place on a population with
two types and a binary observation. The only prerequisites are fractions
and elementary inequalities.

## 1. Updating a base rate

A greenhouse sensor reports a warning. A leak occurs on one day in a hundred.
The sensor reports a warning on nine of every ten leak days and on one in ten
days without a leak. Across a thousand representative days, expect about nine
true warnings and ninety-nine false warnings. Among the days with warnings,
the chance of a leak is therefore one in twelve.

Let p be the probability of a leak, s the probability of a warning given a
leak, and f the probability of a warning given no leak. A warning can arise
from either of the two cases. Their probabilities are ps and (1 − p)f,
so the total is their sum. Divide the first term by that total to obtain
the conditional probability.
-/

noncomputable def warningRate (p s f : ℝ) : ℝ := p * s + (1 - p) * f

noncomputable def posterior (p s f : ℝ) : ℝ := p * s / warningRate p s f

theorem greenhouse_posterior :
    posterior (1 / 100) (9 / 10) (1 / 10) = 1 / 12 := by
  norm_num [posterior, warningRate]

/-!
**Exercise 1.2.** Derive an inequality saying that the posterior is at most
one, assuming the prior is a probability, the false warning rate is
nonnegative, and the total warning rate is positive.

**Solution.** The denominator is positive and is the numerator plus the
nonnegative contribution from days without a leak. Dividing by the
denominator gives the bound.
-/

theorem posterior_le_one {p s f : ℝ} (hp : p ≤ 1) (hf : 0 ≤ f)
    (hw : 0 < warningRate p s f) : posterior p s f ≤ 1 := by
  unfold posterior
  apply (div_le_iff₀ hw).2
  have h := mul_nonneg (sub_nonneg.mpr hp) hf
  unfold warningRate
  linarith

/-!
## 2. Compare prior and posterior

A warning suggests a leak if it is more common on leak days than on other
days. If the warning rates are equal, the observation carries no information
about leaks. The claimed comparison holds specifically on observations that
have positive probability.

**Theorem 2.1.** If the warning rate on leak days is at least the warning
rate on other days, the posterior is at least the prior. Subtract the prior
from the posterior over a common denominator. The numerator becomes
p(1 − p)(s − f), which is nonnegative by the assumptions.
-/

theorem posterior_ge_prior {p s f : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hrates : f ≤ s) (hw : 0 < warningRate p s f) : p ≤ posterior p s f := by
  unfold posterior
  apply (le_div_iff₀ hw).2
  have h := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp₁)) (sub_nonneg.mpr hrates)
  have heq : p * warningRate p s f + p * (1 - p) * (s - f) = p * s := by
    unfold warningRate
    ring
  linarith only [h, heq]

end MathBooks.ProbabilityFoundations
