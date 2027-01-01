import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C44

/-!
# Geophysical Fluid Dynamics

Research study draft · 2026

Rotation changes the motion of a fluid through the Coriolis term.
In a horizontal plane, a quarter turn is perpendicular to velocity.
This draft proves the corresponding algebraic identities and a
simple balance relation. Stratification, waves and circulation
theory remain to be developed.
-/

/-!
# 1. Horizontal velocity

Write the two horizontal components of velocity as an integer pair.
The same algebraic identities hold over real numbers.

Exercise 1. A quarter turn takes the eastward unit vector north.
-/
abbrev Velocity := Int × Int
def turn (v : Velocity) : Velocity := (-v.2, v.1)
def dot (u v : Velocity) : Int := u.1*v.1 + u.2*v.2
def sq (v : Velocity) : Int := dot v v

theorem exercise_turn : turn (1,0) = (0,1) := by decide

/-!
# 2. Two quarter turns

Two quarter turns reverse the velocity. Four quarter turns restore it.

Exercise 2. Check reversal for an arbitrary velocity.
-/
theorem turn_twice (v : Velocity) : turn (turn v) = (-v.1,-v.2) := by
  cases v
  simp [turn]
theorem turn_four (v : Velocity) : turn (turn (turn (turn v))) = v := by
  cases v
  simp [turn]
theorem exercise_reverse (v : Velocity) : turn (turn v) = (-v.1,-v.2) :=
  turn_twice v

/-!
# 3. Orthogonality

The dot product of a velocity and its quarter turn vanishes.
The Coriolis force therefore contributes no instantaneous
work in this model.

Exercise 3. Verify orthogonality at velocity (3,4).
-/
theorem perpendicular (v : Velocity) : dot v (turn v) = 0 := by
  cases v with
  | mk x y =>
    simp [dot, turn, Int.mul_neg, Int.mul_comm] <;> grind

theorem exercise_perpendicular : dot (3,4) (turn (3,4)) = 0 := by decide

/-!
# 4. Preservation of speed

A quarter turn preserves squared speed. This identity does
not require taking a square root.

Exercise 4. Check the speed of a rotated (3,4) velocity.
-/
theorem speed_turn (v : Velocity) : sq (turn v) = sq v := by
  cases v with
  | mk x y =>
    simp [sq, dot, turn, Int.mul_neg, Int.neg_mul, Int.neg_neg] <;> grind
theorem exercise_speed : sq (turn (3,4)) = 25 := by decide

/-!
# 5. Skew symmetry

Rotating the second vector in a dot product is equivalent to
rotating the first vector and reversing the sign.

Exercise 5. Check the sign in a pair of unit directions.
-/
theorem skew (u v : Velocity) : dot u (turn v) = -(dot (turn u) v) := by
  cases u with
  | mk a b =>
    cases v with
    | mk c d =>
      simp [dot, turn, Int.mul_neg, Int.neg_mul] <;> omega
theorem exercise_skew : dot (1,0) (turn (0,1)) = -(dot (turn (1,0)) (0,1)) :=
  skew _ _

/-!
# 6. Rotation coefficient

A scalar multiple of the quarter turn models the horizontal
Coriolis term. Its dot product with velocity still vanishes.

Exercise 6. The coefficient can be negative.
-/
def scale (k : Int) (v : Velocity) : Velocity := (k*v.1, k*v.2)

theorem scaled_perpendicular (k : Int) (v : Velocity) :
    dot v (scale k (turn v)) = 0 := by
  cases v with
  | mk x y =>
    simp [dot, scale, turn, Int.mul_neg, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] <;> grind
theorem exercise_coefficient (v : Velocity) : dot v (scale (-2) (turn v)) = 0 :=
  scaled_perpendicular _ _

/-!
# 7. A balanced acceleration

If acceleration is perpendicular to velocity, the first-order
change in squared speed is zero. A finite explicit step can
still introduce a second-order change.

Exercise 7. The explicit step adds the squared acceleration.
-/
def plus (u v : Velocity) : Velocity := (u.1+v.1, u.2+v.2)

theorem square_add (u v : Velocity) :
    sq (plus u v) = sq u + 2 * dot u v + sq v := by
  cases u with
  | mk a b =>
    cases v with
    | mk c d =>
      simp [sq, dot, plus, Int.mul_add, Int.add_mul, Int.mul_comm,
        Int.mul_left_comm, Int.mul_assoc] <;> grind

theorem perpendicular_step (u v : Velocity) (h : dot u v = 0) :
    sq (plus u v) = sq u + sq v := by
  rw [square_add, h]
  omega

theorem exercise_step : sq (plus (3,4) (turn (3,4))) = 50 := by decide

/-!
# 8. Geostrophic balance

A simplified horizontal balance sets a pressure-gradient term
equal to the rotated velocity multiplied by a coefficient.
The balance can be checked component by component.

Exercise 8. Recover the pressure-gradient components in a balanced pair.
-/
def Balanced (k : Int) (v pressure : Velocity) : Prop :=
  pressure = scale k (turn v)

theorem balanced_components (k : Int) (v p : Velocity) (h : Balanced k v p) :
    p.1 = k * (-v.2) ∧ p.2 = k * v.1 := by
  unfold Balanced at h
  rw [h]
  exact ⟨rfl, rfl⟩

theorem balanced_no_work (k : Int) (v p : Velocity) (h : Balanced k v p) :
    dot v p = 0 := by
  unfold Balanced at h
  rw [h]
  exact scaled_perpendicular k v

theorem exercise_balance : Balanced 2 (3,4) (-8,6) := rfl

/-!
# 9. Reversing the sign

Changing the sign of the rotation coefficient reverses the
Coriolis contribution. Both signs remain perpendicular to velocity.

Exercise 9. Check the opposite coefficient.
-/
theorem negative_coefficient (k : Int) (v : Velocity) :
    scale (-k) (turn v) = (-(scale k (turn v)).1, -(scale k (turn v)).2) := by
  cases v
  simp [scale, turn, Int.neg_mul, Int.mul_neg]

theorem exercise_negative (v : Velocity) : dot v (scale (-3) (turn v)) = 0 :=
  scaled_perpendicular _ _

/-!
# 10. Scope

These identities describe the algebra of horizontal rotation.
The continuous equations require a reference frame, density,
pressure and boundary conditions. A geophysical treatment also
needs spatial variation of the rotation coefficient.

Exercise 10. A balanced pressure term is perpendicular to velocity.
-/
theorem exercise_balanced (k : Int) (v p : Velocity) (h : Balanced k v p) :
    dot v p = 0 := balanced_no_work _ _ _ h

end C44
