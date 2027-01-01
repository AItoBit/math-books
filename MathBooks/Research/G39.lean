import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G39

/-!
# Tropical Geometry

A study edition on min-plus arithmetic, 2026

Tropical geometry replaces ordinary addition and multiplication
with minimum and addition in a basic model. The resulting
piecewise-linear expressions encode tropical polynomials.
This edition develops elementary identities for two-term
expressions over the integers.
-/

/-!
# 1. Two terms

A tropical linear expression in two variables is the minimum
of two affine expressions. A tie occurs when both attain
the minimum.

Exercise 1. Characterize ties and establish the bounds.
-/
def value (a b x y : ℤ) : ℤ := min (a+x) (b+y)

def Tie (a b x y : ℤ) : Prop := a+x = b+y

theorem value_left (a b x y : ℤ) (h : a+x ≤ b+y) :
    value a b x y = a+x := min_eq_left h

theorem value_right (a b x y : ℤ) (h : b+y ≤ a+x) :
    value a b x y = b+y := min_eq_right h

theorem value_le_left (a b x y : ℤ) : value a b x y ≤ a+x :=
  min_le_left _ _

theorem value_le_right (a b x y : ℤ) : value a b x y ≤ b+y :=
  min_le_right _ _

theorem tie_iff (a b x y : ℤ) :
    Tie a b x y ↔ x-y = b-a := by
  unfold Tie
  omega

/-!
# 2. Translation

Adding the same amount to both variables translates the value
by that amount. This is the degree-one homogeneity property
of the expression in min-plus coordinates.

Exercise 2. Prove the translation rule and tie invariance.
-/
theorem value_translate (a b x y c : ℤ) :
    value a b (x+c) (y+c) = value a b x y + c := by
  unfold value
  omega

theorem tie_translate (a b x y c : ℤ) :
    Tie a b (x+c) (y+c) ↔ Tie a b x y := by
  unfold Tie
  omega

theorem value_shift_coefficients (a b x y c : ℤ) :
    value (a+c) (b+c) x y = value a b x y + c := by
  unfold value
  omega

/-!
# 3. Monotonicity and scaling

Increasing either input cannot decrease the minimum.
Multiplying all coordinates by a nonnegative integer
commutes with taking the minimum.

Exercise 3. Verify both properties.
-/
theorem value_mono (a b : ℤ) {x y x' y' : ℤ}
    (hx : x ≤ x') (hy : y ≤ y') :
    value a b x y ≤ value a b x' y' := by
  unfold value
  exact min_le_min (add_le_add_right hx _) (add_le_add_right hy _)

theorem value_scale (a b x y c : ℤ) (hc : 0 ≤ c) :
    value (c*a) (c*b) (c*x) (c*y) = c * value a b x y := by
  unfold value
  rw [← mul_add, ← mul_add, ← mul_min_of_nonneg _ _ hc]

/-!
# 4. The tie locus

The tie locus of two terms is a line of fixed coordinate
difference. Translation moves points along that line.

Exercise 4. Recover the second coordinate from the first.
-/
theorem tie_parameter (a b t : ℤ) : Tie a b (t+b) (t+a) := by
  unfold Tie
  ring

theorem tie_decompose {a b x y : ℤ} (h : Tie a b x y) :
    ∃ t : ℤ, x = t+b ∧ y = t+a := by
  refine ⟨x-b, by ring, ?_⟩
  unfold Tie at h
  omega

/-!
# 5. Scope

For a general tropical polynomial the tropical locus consists
of points where the minimum is attained by multiple terms.
The present two-term identities provide the simplest example.
-/

end G39
