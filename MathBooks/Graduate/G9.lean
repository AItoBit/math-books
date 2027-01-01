import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Differential Topology

## Regularity in one dimension

A differentiable real function is regular at a point when its derivative there is nonzero. This is the one-dimensional surjectivity condition for the derivative. Regularity of a value requires the condition at every point in its inverse image.

### Argument

The chain rule multiplies derivatives. If g is regular at x and f is regular at g(x), their composite is regular at x because a product of nonzero real numbers is nonzero.

### Worked exercise

For f(x) = x², determine the regular points and decide whether 0 is a regular value.

### Solution

The derivative is 2x, so precisely the nonzero points are regular. The value 0 has preimage 0, where the derivative vanishes, and is therefore not regular.

## Scope and next work

The full development remains to be written and formalized. Topics include Sard, transversality, degree, Morse theory and cobordism.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G9: Differential Topology*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G9

def RegularAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ d : ℝ, HasDerivAt f d x ∧ d ≠ 0

theorem regular_comp {f g : ℝ → ℝ} {x : ℝ}
    (hf : RegularAt f (g x)) (hg : RegularAt g x) :
    RegularAt (f ∘ g) x := by
  obtain ⟨a, ha, ha0⟩ := hf
  obtain ⟨b, hb, hb0⟩ := hg
  exact ⟨a*b, ha.comp x hb, mul_ne_zero ha0 hb0⟩

theorem square_regular (x : ℝ) (hx : x ≠ 0) :
    RegularAt (fun y : ℝ => y^2) x := by
  refine ⟨2*x, ?_, mul_ne_zero (by norm_num) hx⟩
  simpa using (hasDerivAt_pow 2 x)

theorem square_not_regular_zero : ¬ RegularAt (fun y : ℝ => y^2) 0 := by
  rintro ⟨d, hd, hn⟩
  have he : d = 0 := by
    have := hd.unique (hasDerivAt_pow 2 (0 : ℝ))
    simpa using this
  exact hn he

end MathBooks.Graduate.G9
