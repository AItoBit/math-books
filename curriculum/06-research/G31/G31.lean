import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G31

/-!
# Hyperbolic 3-Manifolds

A study edition on the hyperboloid model, 2026

Hyperbolic three-space can be modeled by one sheet of a
quadratic hypersurface in four-dimensional Minkowski space.
This edition proves the algebraic invariance of the
quadratic form under a coordinate boost. Quotients by
discrete groups require additional geometry.
-/

/-!
# 1. Minkowski coordinates

A point has one time coordinate and three spatial coordinates.
The quadratic form has one positive and three negative terms.

Exercise 1. Define the form and its unit locus.
-/
structure Point where
  t : ℚ
  x : ℚ
  y : ℚ
  z : ℚ

def form (p : Point) : ℚ := p.t^2 - p.x^2 - p.y^2 - p.z^2

def OnSheet (p : Point) : Prop := form p = 1 ∧ 0 < p.t

/-!
# 2. Coordinate boosts

A boost mixes the first two coordinates. Its parameters
satisfy a hyperbolic identity. The remaining coordinates
stay fixed.

Exercise 2. Prove preservation of the form.
-/
def boost (a b : ℚ) (p : Point) : Point :=
  ⟨a*p.t+b*p.x, b*p.t+a*p.x, p.y, p.z⟩

theorem boost_form (a b : ℚ) (p : Point) (h : a^2-b^2=1) :
    form (boost a b p) = form p := by
  unfold form boost
  dsimp
  linear_combination (p.t^2 - p.x^2) * h

theorem boost_unit (a b : ℚ) (p : Point) (h : a^2-b^2=1)
    (hp : form p = 1) : form (boost a b p) = 1 := by
  rw [boost_form a b p h, hp]

/-!
# 3. Inverse boosts

Changing the sign of the off-diagonal parameter reverses
the boost when the hyperbolic identity holds.

Exercise 3. Recover each coordinate.
-/
theorem boost_inverse (a b : ℚ) (p : Point) (h : a^2-b^2=1) :
    boost a (-b) (boost a b p) = p := by
  cases p with
  | mk t x y z =>
    have ht : a * (a*t+b*x) + (-b) * (b*t+a*x) = t := by
      linear_combination t * h
    have hx : (-b) * (a*t+b*x) + a * (b*t+a*x) = x := by
      linear_combination x * h
    change Point.mk (a*(a*t+b*x)+(-b)*(b*t+a*x))
      ((-b)*(a*t+b*x)+a*(b*t+a*x)) y z = Point.mk t x y z
    rw [ht, hx]


theorem boost_identity (p : Point) : boost 1 0 p = p := by
  cases p
  simp [boost]

/-!
# 4. Scope

The rational coordinates give an algebraic model of the
identities. The real positive sheet, its metric and the
construction of hyperbolic manifolds require further work.
-/

end G31
