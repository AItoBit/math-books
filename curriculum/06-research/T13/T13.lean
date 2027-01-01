import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace T13

/-!
# Rational Points

A study edition on the rational unit circle, 2026

A rational point on a curve has rational coordinates. The unit
circle admits a parametrization by lines through a known point.
This edition proves the parametrization and its inverse over
the rationals. Higher-genus curves and height estimates require
additional methods and remain outside the draft.
-/

/-!
# 1. The unit circle

The equation x squared plus y squared equals one defines the
unit circle. We work with rational coordinates throughout.

Exercise 1. Verify the base point.
-/
def OnCircle (p : ℚ × ℚ) : Prop := p.1^2 + p.2^2 = 1

theorem base_point : OnCircle (-1,0) := by norm_num [OnCircle]

theorem denominator_positive (t : ℚ) : 0 < 1+t^2 := by
  nlinarith [sq_nonneg t]

/-!
# 2. Parametrization

A line of slope t through the base point meets the circle at
a second point, counted with multiplicity. Solving the
quadratic gives the two coordinates below.

Exercise 2. Check that the parametrized point lies on the circle.
-/
def point (t : ℚ) : ℚ × ℚ :=
  ((1-t^2)/(1+t^2), 2*t/(1+t^2))

theorem point_on_circle (t : ℚ) : OnCircle (point t) := by
  have hn : 1+t^2 ≠ 0 := ne_of_gt (denominator_positive t)
  unfold OnCircle point
  dsimp
  field_simp [hn] <;> ring

/-!
# 3. The line equation

The slope of the line from the base point to the parametrized
point is t. The denominator is nonzero for rational t.

Exercise 3. Recover the slope.
-/
theorem point_not_base (t : ℚ) : 1+(point t).1 ≠ 0 := by
  have hn : 1+t^2 ≠ 0 := ne_of_gt (denominator_positive t)
  unfold point
  dsimp
  intro h
  field_simp [hn] at h
  nlinarith

theorem parameter_recovered (t : ℚ) :
    (point t).2 / (1+(point t).1) = t := by
  have hn : 1+t^2 ≠ 0 := ne_of_gt (denominator_positive t)
  unfold point
  dsimp
  field_simp [hn] <;> ring

/-!
# 4. Every non-base point occurs

If a point on the circle has x different from minus one,
the line through the base point has slope y divided by 1+x.
The circle equation identifies the original coordinates.

Exercise 4. Prove the inverse formula.
-/
theorem inverse_formula (x y : ℚ) (h : x^2+y^2=1) (hx : x ≠ -1) :
    point (y/(1+x)) = (x,y) := by
  have hn : 1+x ≠ 0 := by intro he; apply hx; linarith
  have hd : 1+(y/(1+x))^2 = 2/(1+x) := by
    field_simp [hn] <;> nlinarith [h]
  apply Prod.ext
  · change (1-(y/(1+x))^2)/(1+(y/(1+x))^2) = x
    rw [hd]
    field_simp [hn] <;> nlinarith [h]
  · change 2*(y/(1+x))/(1+(y/(1+x))^2) = y
    rw [hd]
    field_simp [hn]

/-!
# 5. The exceptional point

When x equals minus one, the circle equation forces y to
vanish. This point is the one omitted by the affine parameter.

Exercise 5. Identify the exceptional point.
-/
theorem exceptional (y : ℚ) (h : (-1:ℚ)^2 + y^2 = 1) : y = 0 := by
  nlinarith [sq_nonneg y]

theorem parametrization (x y : ℚ) (h : x^2+y^2=1) :
    (x,y) = (-1,0) ∨ ∃ t : ℚ, point t = (x,y) := by
  by_cases hx : x = -1
  · left
    subst x
    have hy := exceptional y h
    rw [hy]
  · right
    exact ⟨y/(1+x), inverse_formula x y h hx⟩

/-!
# 6. Uniqueness of the parameter

Recovering the slope shows that distinct parameters give
distinct points.

Exercise 6. Prove injectivity.
-/
theorem point_injective : Function.Injective point := by
  intro s t h
  have hh := congrArg (fun p : ℚ × ℚ => p.2 / (1+p.1)) h
  simpa only [parameter_recovered] using hh

/-!
# 7. Worked examples

The slopes zero, one and two give familiar rational points.
Their coordinates can be checked by direct arithmetic.

Exercise 7. Evaluate the parametrization.
-/
theorem at_zero : point 0 = (1,0) := by norm_num [point]
theorem at_one : point 1 = (0,1) := by norm_num [point]
theorem at_two : point 2 = (-3/5,4/5) := by norm_num [point]

/-!
# 8. Scope

The parametrization solves the rational-point problem for this
conic. It gives no general method for curves of higher genus.
Height bounds, descent and local obstructions require separate
arguments.

Exercise 8. Check the example at slope minus one.
-/
theorem at_neg_one : point (-1) = (0,-1) := by norm_num [point]

/-!
# 9. Reflection of rational points

Negating the slope reflects the parametrized point across the
horizontal axis. The first coordinate depends on the square of
the slope, and the second changes sign.

Exercise 9. Prove the reflection identity.

Solution. Simplify the square of the negative parameter and move
the sign through the numerator and denominator of the second coordinate.
-/
theorem point_neg (t : ℚ) : point (-t) = ((point t).1, -(point t).2) := by
  apply Prod.ext <;> simp [point, mul_neg, neg_div]

/-!
# 10. Reflected examples

The negative slope minus two gives the reflection of the
point calculated at slope two.

Exercise 10. Evaluate the reflected point.

Solution. Apply the reflection identity and the worked value at two.
-/
theorem at_neg_two : point (-2) = (-3/5,-4/5) := by
  rw [point_neg, at_two]
  norm_num

end T13
