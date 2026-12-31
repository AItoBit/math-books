import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option warningAsError true
namespace EllipticCurvesStudy

/-!
# Elliptic Curves

**## 1. A short Weierstrass equation**

Over a field of characteristic different from two and three, a
short Weierstrass model has equation y²=x³+ax+b. We start with the
polynomial equation, without asserting that every choice of a and b
defines a nonsingular curve. The discriminant detects singularity.

The calculations below hold over any field, although the usual
elliptic-curve interpretation requires additional hypotheses.-/

def rhs {K : Type*} [Field K] (a b x : K) : K := x^3+a*x+b
def onCurve {K : Type*} [Field K] (a b x y : K) : Prop := y^2 = rhs a b x
def discriminant {K : Type*} [Field K] (a b : K) : K := -16*(4*a^3+27*b^2)

theorem reflection {K : Type*} [Field K] {a b x y : K} (h : onCurve a b x y) :
    onCurve a b x (-y) := by
  unfold onCurve at *
  rw [neg_sq]
  exact h

theorem reflection_twice {K : Type*} [Field K] (y : K) : -(-y) = y := by simp

theorem discriminant_example : discriminant (0 : ℚ) 0 = 0 := by
  norm_num [discriminant]

theorem nonsingular_example : discriminant (-1 : ℚ) 0 ≠ 0 := by
  norm_num [discriminant]

theorem point_example : onCurve (-1 : ℚ) 0 1 0 := by
  norm_num [onCurve, rhs]

/-!
**## 2. Intersections with lines**

Substituting y=mx+c into the curve equation produces a monic cubic
whose coefficient of x² is -m². If two roots are x₁ and x₂, the
third is m²-x₁-x₂. Reflection of the third intersection gives the
usual chord construction. The identity below isolates the polynomial
calculation behind the formula.-/

def residual {K : Type*} [Field K] (a b m c x : K) : K :=
  rhs a b x - (m*x+c)^2

theorem cubic_difference {K : Type*} [Field K] (a b m c x z : K) :
    residual a b m c z - residual a b m c x =
      (z-x)*(z^2+z*x+x^2+a-m*(m*z+m*x+2*c)) := by
  unfold residual rhs
  ring

theorem third_root_identity {K : Type*} [Field K] (a b m c x₁ x₂ : K) :
    let z := m^2-x₁-x₂
    residual a b m c z - residual a b m c x₁ =
      (z-x₁)*(x₂^2+x₁*x₂+x₁^2+a-m*(m*x₂+m*x₁+2*c)) := by
  dsimp
  unfold residual rhs
  ring

theorem third_root {K : Type*} [Field K] (a b m c x₁ x₂ : K)
    (h₁ : residual a b m c x₁ = 0)
    (h₂ : x₂^2+x₁*x₂+x₁^2+a-m*(m*x₂+m*x₁+2*c) = 0) :
    residual a b m c (m^2-x₁-x₂) = 0 := by
  have h := third_root_identity a b m c x₁ x₂
  dsimp at h
  rw [h₁, h₂] at h
  simpa using h

theorem secant_factor {K : Type*} [Field K] (a b m c x₁ x₂ : K)
    (h₁ : residual a b m c x₁ = 0) (h₂ : residual a b m c x₂ = 0)
    (hne : x₂ ≠ x₁) :
    x₂^2+x₁*x₂+x₁^2+a-m*(m*x₂+m*x₁+2*c) = 0 := by
  have hp : (x₂-x₁)*(x₂^2+x₁*x₂+x₁^2+a-m*(m*x₂+m*x₁+2*c)) = 0 := by
    calc
      _ = residual a b m c x₂ - residual a b m c x₁ := by
        unfold residual rhs
        ring
      _ = 0 := by rw [h₂, h₁, sub_self]
  exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)

theorem secant_third {K : Type*} [Field K] (a b m c x₁ x₂ : K)
    (h₁ : residual a b m c x₁ = 0) (h₂ : residual a b m c x₂ = 0)
    (hne : x₂ ≠ x₁) : residual a b m c (m^2-x₁-x₂) = 0 :=
  third_root a b m c x₁ x₂ h₁ (secant_factor a b m c x₁ x₂ h₁ h₂ hne)

/-!
**## 3. The secant slope**

When x₁ differs from x₂, the line through two points has a unique
slope. The denominator must be nonzero. Vertical lines and tangent
lines require their own cases in a complete group-law construction.-/

theorem secant_passes {K : Type*} [Field K] (x₁ x₂ y₁ y₂ : K)
    (hx : x₂ ≠ x₁) :
    y₁ + ((y₂-y₁)/(x₂-x₁))*(x₂-x₁) = y₂ := by
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  ring

theorem slope_unique {K : Type*} [Field K] (x₁ x₂ y₁ y₂ m : K)
    (hx : x₂ ≠ x₁) (h : y₁+m*(x₂-x₁) = y₂) :
    m = (y₂-y₁)/(x₂-x₁) := by
  apply (eq_div_iff (sub_ne_zero.mpr hx)).2
  linear_combination h

/-!
**### Worked problems**

On y²=x³-x, the points (0,0) and (1,0) lie on a horizontal line.
The third root is 0²-0-1=-1, giving the point (-1,0).
For a=0 and b=0 the discriminant vanishes and the cubic is singular
at the origin.

**### Coverage**

Subject reference is Duc-Tam Nguyen, *Math 3.0, T4: Elliptic Curves*,
version 0.1.93 (2026), CC BY-NC-SA 4.0. This draft covers selected
Weierstrass identities. Associativity of the group law, rank,
isogenies, modularity and the Birch–Swinnerton-Dyer conjecture
remain outside its formal scope. Original prose and local code are
offered under CC BY-NC-SA 4.0.-/
end EllipticCurvesStudy

/-!

**## 4. A worked chord calculation**

For y²=x³-x, take P=(0,0) and Q=(1,0) over the rationals.
The line through the points has slope zero and intercept zero.
Substitution gives x³-x=x(x-1)(x+1), so the remaining
intersection has x=-1. Its y-coordinate is zero. Reflection
across the x-axis leaves this point unchanged.

For two distinct x-coordinates, the slope is (y₂-y₁)/(x₂-x₁).
The secant passes through both points because multiplying by
the nonzero denominator recovers the difference of the
y-coordinates. The sum of the three roots of the intersection
cubic is m², which explains the third x-coordinate in Section 2.

**### Problems with solutions**

1. Check that (-1,0) lies on y²=x³-x. The right side is -1+1=0.
2. Why does the secant formula fail when x₁=x₂? Its denominator
   vanishes. For opposite y-coordinates the line is vertical.
   For a repeated point a tangent calculation is needed.
3. For y²=x³, both partial derivatives of y²-x³ vanish at
   (0,0). The point is singular, and this equation does not
   define an elliptic curve in the usual nonsingular sense.

The theorem secant\_factor derives the second factor's vanishing
from two distinct roots. The theorem secant\_third then obtains
the third intersection. A complete group law still requires the
vertical and tangent cases and associativity.
-/
