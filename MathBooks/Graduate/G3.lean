import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Curves and Surfaces

## The unit circle

The curve γ(t) = (cos t, sin t) traces the unit circle. Its velocity is (−sin t, cos t). The position vector has norm one and the velocity also has norm one, so t measures arc length locally.

### Argument

The identity sin² t + cos² t = 1 gives both norm calculations. The dot product of position and velocity vanishes because the two products cancel. This is the coordinate expression of tangency to a level set.

### Worked exercise

At t = 0 find the position and velocity. Verify their orthogonality.

### Solution

The position is (1,0) and the velocity is (0,1). Their dot product is zero.

## Scope and next work

The full development remains to be written and formalized. Topics include Space-curve torsion, surface curvature, geodesics and Gauss–Bonnet.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G3: Curves and Surfaces*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G3

noncomputable def circle (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)
noncomputable def velocity (t : ℝ) : ℝ × ℝ := (-Real.sin t, Real.cos t)

theorem circle_unit (t : ℝ) : (circle t).1^2 + (circle t).2^2 = 1 := by
  dsimp [circle]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem velocity_unit (t : ℝ) :
    (velocity t).1^2 + (velocity t).2^2 = 1 := by
  dsimp [velocity]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem radius_orthogonal (t : ℝ) :
    (circle t).1 * (velocity t).1 + (circle t).2 * (velocity t).2 = 0 := by
  dsimp [circle, velocity]
  ring

end MathBooks.Graduate.G3
