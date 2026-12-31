import Std

namespace MathBooks.NumericalError

/-!
# Numerical Analysis · Certified error bounds

Undergraduate, year two. December 2026 study edition for Lean 4.36.0.
These lessons extend the existing numerical analysis course through
rational interval bounds. Any real approximation algorithm must also
justify its arithmetic model and its root-existence assumptions.
-/

/-!
## 1. Bracketing and bisection

A bracket consists of endpoints L and R enclosing a target x. If x
is a root known to exist in that interval, choosing the half that
contains x gives a new interval. The arithmetic result here bounds
the location error of returning the midpoint m = (L + R)/2.
-/

/-!
**C1.1.1. Midpoint error.** From L ≤ x ≤ R, subtract m from both
bounds. Since 2m = L + R, the two resulting bounds are
−(R − L)/2 and (R − L)/2. We state the scaled form of the inequality.
-/
theorem midpoint_error (left right target midpoint : Rat)
    (lower : left ≤ target) (upper : target ≤ right)
    (center : 2 * midpoint = left + right) :
    -(right - left) ≤ 2 * (target - midpoint) ∧
      2 * (target - midpoint) ≤ right - left := by
  constructor <;> grind

/-!
**Exercise C1.1.E1.** Compare the lengths of the two new brackets.
Solution. Both lengths equal half the old one: doubling m − L or R − m
gives R − L after substituting 2m = L + R.
-/
theorem half_widths (left right midpoint : Rat)
    (center : 2 * midpoint = left + right) :
    2 * (midpoint - left) = right - left ∧
      2 * (right - midpoint) = right - left := by
  constructor <;> grind

/-!
## 2. Propagation of absolute error

An interval of radius r centered at zero represents errors satisfying
−r ≤ e ≤ r. When adding two computations, the errors add as signed
numbers. The bounds add even when the actual errors cancel.

**C1.2.1. Additive error budget.** Add both lower bounds and add both
upper bounds. The result gives a radius of r₁ + r₂ for e₁ + e₂.
-/
theorem sum_error_budget (e₁ e₂ r₁ r₂ : Rat)
    (first : -r₁ ≤ e₁ ∧ e₁ ≤ r₁) (second : -r₂ ≤ e₂ ∧ e₂ ≤ r₂) :
    -(r₁ + r₂) ≤ e₁ + e₂ ∧ e₁ + e₂ ≤ r₁ + r₂ := by
  constructor <;> grind

/-!
**Exercise C1.2.E1.** Show the upper bound is attained when both
errors equal their bounds. Solution. Choose e₁ = r₁ and e₂ = r₂ with
nonnegative radii. Each lies in its interval and their sum is r₁ + r₂.
-/
theorem budget_attained (r₁ r₂ : Rat) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) :
    ∃ e₁ e₂ : Rat, (-r₁ ≤ e₁ ∧ e₁ ≤ r₁) ∧
      (-r₂ ≤ e₂ ∧ e₂ ≤ r₂) ∧ e₁ + e₂ = r₁ + r₂ := by
  refine ⟨r₁, r₂, ?_, ?_, rfl⟩ <;> constructor <;> grind

end MathBooks.NumericalError
