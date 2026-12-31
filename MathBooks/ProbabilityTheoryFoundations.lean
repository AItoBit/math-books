import Mathlib.Probability.Moments.Basic

open MeasureTheory ProbabilityTheory

namespace MathBooks.ProbabilityTheoryFoundations

/-!
# Probability Theory

Undergraduate draft, 2026. This chapter moves from elementary probability
tables to measures on a sample space. We use measurable events, integrals
and real-valued random variables.

## 1. Expectation as an integral

A volunteer travels a distance X on a random day, measured in kilometers.
Multiplying every distance by a constant gives a change of units. Averaging
after that conversion agrees with converting the original average.

**Theorem 1.1.** The expectation of cX is c times the expectation of X.
This follows from pulling the constant out of the integral. The statement
uses the library integral, which assigns zero to a nonintegrable function.
When X is integrable, the same statement applies to ordinary expectations.
-/

theorem expectation_mul_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (c : ℝ) :
    (∫ ω, c * X ω ∂μ) = c * ∫ ω, X ω ∂μ := by
  exact integral_const_mul c X

/-!
A reading Y may differ from X only on a set of probability zero, for
example when the instrument's convention at a continuous distribution's
single exceptional point changes.

**Exercise 1.2.** If two readings agree almost everywhere, show their
integrals agree.

**Solution.** The integral is invariant under modification on a null set.
The almost-everywhere hypothesis is exactly the equality required by the
integral's congruence theorem.
-/

theorem expectation_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (h : X =ᵐ[μ] Y) :
    (∫ ω, X ω ∂μ) = ∫ ω, Y ω ∂μ :=
  integral_congr_ae h

/-!
## 2. Centering a random variable

If a scale has an average reading c under a given load, a centered reading
records the deviation from c. The original observation and the deviation
have different meanings, although they encode the same information once c
is known.

**Theorem 2.1.** Every integrable real random variable on a probability
space has centered expectation zero. Subtract its expectation as a constant.
Linearity says the resulting average is the original average minus the
integral of that constant. The latter is the constant times the total
mass, and a probability measure has total mass one.
-/

theorem expectation_sub_expectation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) :
    (∫ ω, (X ω - ∫ z, X z ∂μ) ∂μ) = 0 := by
  rw [integral_sub hX (integrable_const _), integral_const]
  simp

end MathBooks.ProbabilityTheoryFoundations
