import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C43

/-!
# Celestial Mechanics

Research study draft · 2026

Angular momentum is conserved under a central force. This draft
establishes the algebraic identity for a planar discrete central
impulse and a position update. Continuous orbital dynamics,
Kepler's laws and perturbation theory need further development.
-/

/-!
# 1. Planar vectors

The determinant of two planar vectors measures their oriented
area. Integer coordinates suffice for its algebraic identities.

Exercise 1. The coordinate unit vectors span oriented area one.
-/
abbrev Vec := Int × Int
def cross (u v : Vec) : Int := u.1*v.2 - u.2*v.1
def add (u v : Vec) : Vec := (u.1+v.1, u.2+v.2)
def scale (k : Int) (u : Vec) : Vec := (k*u.1, k*u.2)

theorem exercise_unit : cross (1,0) (0,1) = 1 := by decide
theorem cross_self (u : Vec) : cross u u = 0 := by
  simp [cross] <;> grind

/-!
# 2. Orientation

Exchanging the vectors reverses the sign of their oriented area.

Exercise 2. Reverse the coordinate unit vectors.
-/
theorem cross_reverse (u v : Vec) : cross v u = -(cross u v) := by
  simp [cross] <;> grind
theorem exercise_reverse : cross (0,1) (1,0) = -1 := by decide

/-!
# 3. Linearity

The determinant is additive and homogeneous in each argument.
These identities let us separate an impulse into contributions.

Exercise 3. Scale the second vector.
-/
theorem cross_add (u v w : Vec) :
    cross u (add v w) = cross u v + cross u w := by
  simp [cross, add, Int.mul_add] <;> grind
theorem cross_scale (k : Int) (u v : Vec) :
    cross u (scale k v) = k * cross u v := by
  simp [cross, scale] <;> grind
theorem exercise_scale (u v : Vec) : cross u (scale 2 v) = 2 * cross u v :=
  cross_scale _ _ _

/-!
# 4. Central impulses

An impulse parallel to position has zero torque about the
origin. Subtracting it from velocity preserves angular momentum.

Exercise 4. Establish zero torque for a radial impulse.
-/
theorem radial_zero (k : Int) (u : Vec) : cross u (scale k u) = 0 := by
  rw [cross_scale, cross_self]
  simp
def kick (k : Int) (position velocity : Vec) : Vec :=
  add velocity (scale (-k) position)

theorem kick_momentum (k : Int) (x v : Vec) :
    cross x (kick k x v) = cross x v := by
  unfold kick
  rw [cross_add, radial_zero]
  simp
theorem exercise_kick (k : Int) (x v : Vec) :
    cross x (kick k x v) = cross x v := kick_momentum _ _ _

/-!
# 5. Position updates

Advancing position in the direction of velocity leaves the
cross product with that velocity unchanged.

Exercise 5. Verify the drift identity.
-/
def drift (x v : Vec) : Vec := add x v
theorem drift_momentum (x v : Vec) : cross (drift x v) v = cross x v := by
  simp [cross, drift, add] <;> grind
theorem exercise_drift : cross (drift (1,0) (0,2)) (0,2) = 2 := by decide

/-!
# 6. A complete step

The step first changes velocity by a central impulse, then
moves position using the new velocity. Angular momentum is
preserved by both operations.

Exercise 6. Check a concrete step.
-/
def advance (k : Int) (state : Vec × Vec) : Vec × Vec :=
  let v := kick k state.1 state.2
  (drift state.1 v, v)
def angular (state : Vec × Vec) : Int := cross state.1 state.2

theorem advance_angular (k : Int) (s : Vec × Vec) :
    angular (advance k s) = angular s := by
  change cross (drift s.1 (kick k s.1 s.2)) (kick k s.1 s.2) = cross s.1 s.2
  rw [drift_momentum, kick_momentum]

theorem exercise_advance : angular (advance 2 ((1,0),(0,3))) = 3 := by decide

/-!
# 7. Iteration

A one-step invariant remains constant under repeated updates.
The coefficient may vary between steps.

Exercise 7. Preserve angular momentum over any number of steps.
-/
def orbit (coeff : Nat → Int) (s : Vec × Vec) : Nat → Vec × Vec
  | 0 => s
  | n+1 => advance (coeff n) (orbit coeff s n)

theorem orbit_angular (coeff : Nat → Int) (s : Vec × Vec) (n : Nat) :
    angular (orbit coeff s n) = angular s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change angular (advance (coeff n) (orbit coeff s n)) = angular s
    rw [advance_angular, ih]
theorem exercise_orbit (k : Int) (s : Vec × Vec) :
    angular (orbit (fun _ => k) s 5) = angular s := orbit_angular _ _ _

/-!
# 8. Equal areas

The oriented area swept by a straight position segment is half
the cross product of its endpoints. We record twice the area
to keep the formula integral.

Exercise 8. Compute twice the area swept from (1,0) to (1,2).
-/
def twiceArea (a b : Vec) : Int := cross a b
theorem swept_area (x v : Vec) : twiceArea x (drift x v) = cross x v := by
  simp [twiceArea, cross, drift, add, Int.mul_add] <;> grind
theorem exercise_area : twiceArea (1,0) (1,2) = 2 := by decide

/-!
# 9. Consecutive areas

The signed area of a step is the same at each time in this
unit-step model, provided the impulse remains central.

Exercise 9. Relate the swept area to angular momentum.
-/
theorem step_area (k : Int) (s : Vec × Vec) :
    twiceArea s.1 (advance k s).1 = angular s := by
  change twiceArea s.1 (drift s.1 (kick k s.1 s.2)) = cross s.1 s.2
  rw [swept_area, kick_momentum]

theorem exercise_equal_area (k j : Int) (s : Vec × Vec) :
    twiceArea s.1 (advance k s).1 =
      twiceArea (advance k s).1 (advance j (advance k s)).1 := by
  rw [step_area, step_area, advance_angular]

/-!
# 10. Scope

This algebra explains the area invariant of a central-force step.
A physical orbit also requires a force law, units, error bounds and
a limit as the time step tends to zero.

Exercise 10. Angular momentum is independent of the number of steps.
-/
theorem exercise_invariant (c : Nat → Int) (s : Vec × Vec) (n : Nat) :
    angular (orbit c s n) = angular s := orbit_angular _ _ _

end C43
