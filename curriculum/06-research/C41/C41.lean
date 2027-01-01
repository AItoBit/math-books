import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C41

/-!
# Mathematics of Materials

Research study draft · 2026

A linear spring network models elastic interactions between
neighboring sites. This draft develops the algebra of bond
energy and finite networks. Continuum elasticity, constitutive
laws and homogenization need further development.
-/

/-!
# 1. Bond displacement

A bond is stretched by the difference of the endpoint
displacements. Reversing its orientation changes the sign.

Exercise 1. A uniform translation produces zero stretch.
-/
def stretch (u v : Int) : Int := v-u
theorem stretch_reverse (u v : Int) : stretch v u = -(stretch u v) := by
  simp [stretch] <;> omega
theorem stretch_translate (u v c : Int) :
    stretch (u+c) (v+c) = stretch u v := by
  simp [stretch] <;> omega
theorem exercise_translation (u c : Int) : stretch u (u+c) = c := by
  simp [stretch] <;> omega

/-!
# 2. Bond energy

Twice the energy of a spring with unit stiffness is the square
of its stretch. The square is unchanged by reversal.

Exercise 2. A stretch of three has squared energy nine.
-/
def bond (u v : Int) : Int := stretch u v * stretch u v
theorem bond_reverse (u v : Int) : bond v u = bond u v := by
  unfold bond
  rw [stretch_reverse] <;> grind
theorem bond_translate (u v c : Int) : bond (u+c) (v+c) = bond u v := by
  unfold bond
  rw [stretch_translate]
theorem exercise_bond : bond 2 5 = 9 := by decide

/-!
# 3. Nonnegative energy

The square of an integer is nonnegative. This expresses
stability for a single spring in the unit-stiffness model.

Exercise 3. A compressed bond has nonnegative energy.
-/
theorem square_nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : x ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn
theorem bond_nonnegative (u v : Int) : 0 ≤ bond u v :=
  square_nonnegative _
theorem exercise_compressed : 0 ≤ bond 4 1 := bond_nonnegative _ _

/-!
# 4. Series of bonds

For three sites, the two stretches add to the total displacement.
This telescoping identity extends to a chain.

Exercise 4. Recover the end-to-end displacement.
-/
theorem stretch_chain (u v w : Int) :
    stretch u v + stretch v w = stretch u w := by
  simp [stretch] <;> omega
theorem exercise_chain : stretch 1 4 + stretch 4 8 = 7 := by decide

/-!
# 5. Two-bond energy

The sum of two bond squares is twice the square of their
average plus a contribution from their difference. We use a
scaled identity to avoid division.

Exercise 5. Check the identity for stretches two and four.
-/
theorem two_square (a b : Int) :
    2*(a*a + b*b) = (a+b)*(a+b) + (a-b)*(a-b) := by
  grind
theorem exercise_squares : 2*((2 : Int)*2 + 4*4) = (2+4)*(2+4) + (2-4)*(2-4) := by
  decide

/-!
# 6. A uniform chain

A chain with a fixed total stretch has lower energy when
its two bonds have similar stretches. The following inequality
is the integer version of that statement.

Exercise 6. Bound energy using total stretch.
-/
theorem energy_lower_bound (a b : Int) :
    (a+b)*(a+b) ≤ 2*(a*a+b*b) := by
  have h := square_nonnegative (a-b)
  have e := two_square a b
  omega
theorem exercise_lower : (2+4 : Int)*(2+4) ≤ 2*(2*2+4*4) := by decide

/-!
# 7. Equality of stretches

Equal stretches attain the lower bound. Conversely, equality
forces their difference to vanish.

Exercise 7. Equal stretches attain the bound.
-/
theorem equal_stretches (a : Int) :
    (a+a)*(a+a) = 2*(a*a+a*a) := by grind
theorem square_zero (x : Int) (h : x*x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with e | e
  · exact e
  · exact e
theorem equality_stretches (a b : Int)
    (h : (a+b)*(a+b) = 2*(a*a+b*b)) : a = b := by
  have e := two_square a b
  have z : (a-b)*(a-b) = 0 := by omega
  have q := square_zero _ z
  omega
theorem exercise_equal (a : Int) : (a+a)*(a+a) = 2*(a*a+a*a) :=
  equal_stretches a

/-!
# 8. Networks of bonds

A finite network is represented by a list of endpoint pairs.
Each listed bond contributes once to the total energy.

Exercise 8. Compute a two-bond network energy.
-/
def networkEnergy : List (Int × Int) → Int
  | [] => 0
  | (u,v) :: bs => bond u v + networkEnergy bs
theorem exercise_network : networkEnergy [(0,2),(2,5)] = 13 := by decide

theorem network_nonnegative (bs : List (Int × Int)) :
    0 ≤ networkEnergy bs := by
  induction bs with
  | nil => exact Int.le_refl _
  | cons p bs ih =>
    cases p with
    | mk u v =>
      change 0 ≤ bond u v + networkEnergy bs
      have h := bond_nonnegative u v
      omega

/-!
# 9. Combining networks

Concatenating two lists adds their energies. Shared endpoints
do not change this identity because the sum is over bonds.

Exercise 9. Join two networks.
-/
theorem network_append (a b : List (Int × Int)) :
    networkEnergy (a ++ b) = networkEnergy a + networkEnergy b := by
  induction a with
  | nil => simp [networkEnergy]
  | cons p a ih =>
    cases p with
    | mk u v =>
      simp only [List.cons_append, networkEnergy, ih]
      omega
theorem exercise_join (a b : List (Int × Int)) :
    networkEnergy (a ++ b) = networkEnergy a + networkEnergy b :=
  network_append _ _

/-!
# 10. Scope

These identities describe a simple scalar elastic model.
A full material theory needs vector displacements, geometry,
constitutive coefficients and variational analysis.

Exercise 10. Reversing a bond preserves energy.
-/
theorem exercise_reversal (u v : Int) : bond u v = bond v u :=
  (bond_reverse _ _).symm

end C41
