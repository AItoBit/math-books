import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false
noncomputable section

/-!
# Riemann Surfaces

## The reciprocal overlap

Two coordinates on the Riemann sphere can be chosen so that their overlap is the punctured complex plane. The transition is z ↦ 1/z. Its inverse is itself. The point zero is excluded from the overlap.

### Argument

For nonzero z, the complex derivative is −1/z², which is nonzero. Thus this transition is holomorphic with holomorphic inverse on its domain. The formal function in the code is total, while the derivative theorem explicitly requires z ≠ 0.

### Worked exercise

Compute the transition and derivative at z = 2.

### Solution

The transition is 1/2 and the derivative is −1/4. Applying the transition again returns 2.

## Scope and next work

The full development remains to be written and formalized. Topics include Branched coverings, divisors, Riemann–Roch, Abel–Jacobi and uniformization.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G6: Riemann Surfaces*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G6

def transition (z : ℂ) : ℂ := z⁻¹

theorem transition_twice (z : ℂ) : transition (transition z) = z := by
  simp [transition]

theorem transition_nonzero {z : ℂ} (hz : z ≠ 0) : transition z ≠ 0 := by
  exact inv_ne_zero hz

theorem transition_product (z w : ℂ) :
    transition (z*w) = transition z * transition w := by
  simp [transition, mul_comm]

theorem transition_derivative {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt transition (-(z^2)⁻¹) z := by
  exact hasDerivAt_inv hz

end MathBooks.Graduate.G6
