import Mathlib.Data.Int.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace T21

/-!
# Heights and Unlikely Intersections

A study edition on integral coordinate heights, 2026

Height measures arithmetic complexity of coordinates. In
Diophantine geometry it is used to distinguish small points
and to formulate finiteness statements. This edition develops
the elementary size of a pair of integer coordinates and its
behavior under scaling. The relation to projective heights
requires a choice of primitive coordinates.
-/

/-!
# 1. Coordinate size

For a pair of integers take the larger absolute value. The
result is a natural number, so zero has a special role.

Exercise 1. Establish the basic bounds and the zero criterion.
-/
def size (v : ℤ × ℤ) : ℕ := max v.1.natAbs v.2.natAbs

theorem first_le (v : ℤ × ℤ) : v.1.natAbs ≤ size v :=
  le_max_left _ _

theorem second_le (v : ℤ × ℤ) : v.2.natAbs ≤ size v :=
  le_max_right _ _

theorem size_le {v : ℤ × ℤ} {n : ℕ}
    (h₁ : v.1.natAbs ≤ n) (h₂ : v.2.natAbs ≤ n) : size v ≤ n :=
  max_le h₁ h₂

theorem size_zero : size (0, 0) = 0 := by
  rfl

theorem size_eq_zero {v : ℤ × ℤ} (h : size v = 0) : v = (0, 0) := by
  have h₁ : v.1.natAbs = 0 := by
    have := first_le v
    omega
  have h₂ : v.2.natAbs = 0 := by
    have := second_le v
    omega
  have h₁' : v.1 = 0 := Int.natAbs_eq_zero.mp h₁
  have h₂' : v.2 = 0 := Int.natAbs_eq_zero.mp h₂
  exact Prod.ext h₁' h₂'

theorem size_swap (v : ℤ × ℤ) : size (v.2, v.1) = size v :=
  max_comm _ _

/-!
# 2. Signs and scaling

Changing signs preserves size. Scaling both coordinates by
an integer multiplies size by its absolute value.

Exercise 2. Prove the scaling identity.
-/
def scale (a : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (a*v.1, a*v.2)

theorem size_neg (v : ℤ × ℤ) : size (-v.1, -v.2) = size v := by
  simp [size]

theorem size_scale (a : ℤ) (v : ℤ × ℤ) :
    size (scale a v) = a.natAbs * size v := by
  simp only [size, scale, Int.natAbs_mul, mul_max]

theorem scale_one (v : ℤ × ℤ) : scale 1 v = v := by
  cases v
  simp [scale]

theorem scale_comp (a b : ℤ) (v : ℤ × ℤ) :
    scale a (scale b v) = scale (a*b) v := by
  apply Prod.ext <;> simp [scale, mul_assoc]

theorem size_scale_nonzero {a : ℤ} (ha : a ≠ 0) {v : ℤ × ℤ}
    (hv : size v ≠ 0) : size (scale a v) ≠ 0 := by
  rw [size_scale]
  exact mul_ne_zero (fun h => ha (Int.natAbs_eq_zero.mp h)) hv

/-!
# 3. Addition

The triangle inequality bounds the size of a coordinate
sum by the sum of the sizes. It is often useful when
estimating heights of polynomial expressions.

Exercise 3. Prove the bound coordinate by coordinate.
-/
theorem size_add (v w : ℤ × ℤ) :
    size (v.1+w.1, v.2+w.2) ≤ size v + size w := by
  apply size_le
  · exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (first_le v) (first_le w))
  · exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (second_le v) (second_le w))

theorem size_bound_iff (v : ℤ × ℤ) (n : ℕ) :
    size v ≤ n ↔ v.1.natAbs ≤ n ∧ v.2.natAbs ≤ n := by
  exact max_le_iff

/-!
# 4. Primitive representatives

For a rational projective point, proportional nonzero
integer pairs represent the same point. Multiplying by
a common factor changes coordinate size. A primitive
representative removes that ambiguity up to sign.

Exercise 4. Show the common scaling formula for the
cross-product relation.
-/
def proportional (v w : ℤ × ℤ) : Prop := v.1*w.2 = v.2*w.1

theorem proportional_refl (v : ℤ × ℤ) : proportional v v := by
  exact mul_comm _ _

theorem proportional_symm {v w : ℤ × ℤ}
    (h : proportional v w) : proportional w v := by
  unfold proportional at *
  calc
    w.1 * v.2 = v.2 * w.1 := mul_comm _ _
    _ = v.1 * w.2 := h.symm
    _ = w.2 * v.1 := mul_comm _ _

theorem proportional_scale (a b : ℤ) {v w : ℤ × ℤ}
    (h : proportional v w) : proportional (scale a v) (scale b w) := by
  unfold proportional scale at *
  calc
    a*v.1*(b*w.2) = (a*b)*(v.1*w.2) := by ring
    _ = (a*b)*(v.2*w.1) := by rw [h]
    _ = a*v.2*(b*w.1) := by ring

/-!
# 5. Scope

The relation defined above also holds for a zero vector,
which must be excluded in a projective construction.
Height on projective space requires primitive coordinates.
Height inequalities for varieties and unlikely intersections
are beyond this elementary development.
-/

end T21
