import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

/-!
# Classical Geometry

## Oriented area

A triangle has two possible orientations. For points a, b and c in the plane, form the displacement vectors b − a and c − a. Their determinant is twice the signed area. The sign records the orientation and the absolute value gives twice the ordinary area.

### Argument

Translation adds the same vector to each point, so both displacements remain unchanged. Swapping the last two vertices exchanges the determinant columns and negates the value.

### Worked exercise

Compute the signed double area of (0,0), (2,0), (0,3). What happens when the last two points are exchanged?

### Solution

The determinant is 2·3 − 0·0 = 6. Exchanging the points gives −6. The ordinary area is 3 in either order.

## Scope and next work

The full development remains to be written and formalized. Topics include Synthetic axioms, isometry classification, conics, projective and hyperbolic geometry.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G2: Classical Geometry*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G2
abbrev Point := ℝ × ℝ

def det (u v : Point) : ℝ := u.1*v.2 - u.2*v.1

def doubleArea (a b c : Point) : ℝ := det (b-a) (c-a)

theorem det_swap (u v : Point) : det u v = -det v u := by
  unfold det
  ring

theorem area_repeat (a b : Point) : doubleArea a b b = 0 := by
  unfold doubleArea det
  ring

theorem area_translate (a b c t : Point) :
    doubleArea (a+t) (b+t) (c+t) = doubleArea a b c := by
  unfold doubleArea
  have h₁ : b+t-(a+t) = b-a := by abel
  have h₂ : c+t-(a+t) = c-a := by abel
  rw [h₁, h₂]

theorem area_swap (a b c : Point) : doubleArea a c b = -doubleArea a b c := by
  exact det_swap _ _

end MathBooks.Graduate.G2
