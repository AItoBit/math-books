import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C40

/-!
# Black Hole Stability

Research study draft · 2026

The axial Regge–Wheeler potential for a Schwarzschild black hole
has a nonnegative numerator outside the horizon for angular modes
of degree at least two. This draft proves the corresponding
integer inequalities after clearing positive denominators.
A stability theorem needs evolution estimates and control of
continuous fields, which remain to be developed.
-/

/-!
# 1. Radial parameters

Let M be a mass parameter and r a radius. The exterior condition
in this model is r greater than twice M.

Exercise 1. Check an exterior radius.
-/
def Exterior (m r : Nat) : Prop := 2*m < r
theorem exercise_exterior : Exterior 3 7 := by unfold Exterior; decide
theorem exterior_radius {m r : Nat} (h : Exterior m r) : 0 < r := by
  unfold Exterior at h
  omega

/-!
# 2. Angular modes

The angular factor for a mode of degree l is l times l+1.
For the axial gravitational modes considered here l is at
least two.

Exercise 2. Compute the factor for degree two.
-/
def angular (l : Nat) : Nat := l*(l+1)
theorem angular_lower {l : Nat} (h : 2 ≤ l) : 6 ≤ angular l := by
  exact Nat.mul_le_mul h (Nat.add_le_add_right h 1)
theorem exercise_angular : angular 2 = 6 := by decide

/-!
# 3. Comparing radii

An exterior radius exceeds the mass parameter. Multiplication
by a positive coefficient preserves the strict comparison.

Exercise 3. Compare the scaled radius and mass.
-/
theorem exterior_mass {m r : Nat} (h : Exterior m r) : m < r := by
  unfold Exterior at h
  omega
theorem scaled_exterior {m r : Nat} (h : Exterior m r) : 6*m < 6*r :=
  Nat.mul_lt_mul_of_pos_left (exterior_mass h) (by decide)
theorem exercise_scaled : 6*3 < 6*7 := by decide

/-!
# 4. The angular contribution

The angular factor times the radius dominates six times the
radius for the modes under consideration.

Exercise 4. Bound the degree-three contribution.
-/
theorem angular_radius {l r : Nat} (h : 2 ≤ l) :
    6*r ≤ angular l*r := Nat.mul_le_mul_right r (angular_lower h)
theorem exercise_radius : 6*7 ≤ angular 3*7 := by decide

/-!
# 5. Positive numerator

The second factor in the cleared potential is the angular
contribution minus six times the mass. It is strictly positive
in the exterior region.

Exercise 5. Establish positivity of the second factor.
-/
theorem radial_positive {m r l : Nat} (hr : Exterior m r) (hl : 2 ≤ l) :
    0 < angular l*r - 6*m := by
  have a := scaled_exterior hr
  have b := angular_radius (r := r) hl
  omega
theorem exercise_radial : 0 < angular 2*7 - 6*3 :=
  radial_positive (m := 3) (r := 7) (l := 2) (by unfold Exterior; decide) (by decide)

/-!
# 6. The horizon factor

The first factor in the cleared potential is r minus twice
the mass. It is positive outside the horizon.

Exercise 6. Compute the factor at an exterior radius.
-/
theorem horizon_positive {m r : Nat} (h : Exterior m r) : 0 < r-2*m := by
  unfold Exterior at h
  omega
theorem exercise_horizon : 0 < 7-2*3 := horizon_positive (m := 3) (by unfold Exterior; decide)

/-!
# 7. The cleared potential

The potential multiplied by r to the fourth power has
the product below as its numerator. Both factors are positive
in the stated exterior regime.

Exercise 7. Prove strict positivity.
-/
def numerator (m r l : Nat) : Nat := (r-2*m)*(angular l*r-6*m)
theorem numerator_positive {m r l : Nat} (hr : Exterior m r) (hl : 2 ≤ l) :
    0 < numerator m r l :=
  Nat.mul_pos (horizon_positive hr) (radial_positive hr hl)
theorem exercise_numerator : numerator 3 7 2 = 24 := by decide

/-!
# 8. At the horizon

The first factor vanishes at the horizon. The cleared potential
therefore vanishes independently of the angular degree.

Exercise 8. Evaluate the numerator at r=2M.
-/
theorem numerator_horizon (m l : Nat) : numerator m (2*m) l = 0 := by
  simp [numerator]
theorem exercise_horizon_zero : numerator 4 8 3 = 0 := numerator_horizon 4 3

/-!
# 9. Comparing modes

Increasing the angular degree increases the angular factor.
At a fixed exterior radius this also increases the cleared
potential numerator.

Exercise 9. Compare two angular factors.
-/
theorem angular_mono {l k : Nat} (h : l ≤ k) : angular l ≤ angular k :=
  Nat.mul_le_mul h (Nat.add_le_add_right h 1)
theorem numerator_mono {m r l k : Nat} (h : l ≤ k) :
    numerator m r l ≤ numerator m r k := by
  unfold numerator
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (Nat.mul_le_mul_right r (angular_mono h)) _)
theorem exercise_modes (m r : Nat) : numerator m r 2 ≤ numerator m r 3 :=
  numerator_mono (by decide)

/-!
# 10. Scope

Positivity of a potential is one ingredient in an energy
argument. The full black-hole stability problem includes
geometric gauge choices, coupled equations and decay estimates.

Exercise 10. Apply strict positivity to any exterior mode.
-/
theorem exercise_positive (m r l : Nat) (hr : Exterior m r) (hl : 2 ≤ l) :
    0 < numerator m r l := numerator_positive hr hl

end C40
