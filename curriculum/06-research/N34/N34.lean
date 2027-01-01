import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace N34

/-!
# Minimal Surfaces and Min-Max Theory

Research study draft · 2026

The Dirichlet energy of a discrete graph is a quadratic model
for variational arguments. This draft proves the local
minimization identity for a harmonic vertex on a path.
Area functionals, minimal surfaces and min-max constructions
require further development.
-/

/-!
# 1. Edge energy

An edge with endpoint values a and b contributes the square
of their difference. We omit a common factor of one half.

Exercise 1. Compute an edge energy.
-/
def edgeEnergy (a b : Int) : Int := (b-a)*(b-a)
theorem edge_symmetric (a b : Int) : edgeEnergy a b = edgeEnergy b a := by
  simp [edgeEnergy] <;> grind
theorem exercise_edge : edgeEnergy 2 5 = 9 := by decide
theorem edge_constant (a : Int) : edgeEnergy a a = 0 := by simp [edgeEnergy]

/-!
# 2. Positivity

Every squared integer is nonnegative. Thus each edge makes
a nonnegative contribution to the energy.

Exercise 2. Check a negative displacement.
-/
theorem square_nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have q : x ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos q q
theorem edge_nonnegative (a b : Int) : 0 ≤ edgeEnergy a b :=
  square_nonnegative _
theorem exercise_positive : 0 ≤ edgeEnergy 5 2 := edge_nonnegative _ _

/-!
# 3. A path with one interior vertex

Fix the values a and b at the endpoints of a two-edge path.
The interior value x determines its total energy.

Exercise 3. Evaluate the energy at a midpoint.
-/
def pathEnergy (a x b : Int) : Int := edgeEnergy a x + edgeEnergy x b
theorem exercise_path : pathEnergy 0 2 4 = 8 := by decide

/-!
# 4. Harmonicity

A harmonic interior value is the average of its neighbors.
The equation avoids division and remains meaningful over
integer data even when the average is not an integer.

Exercise 4. Check a harmonic value.
-/
def Harmonic (a x b : Int) : Prop := 2*x = a+b
theorem exercise_harmonic : Harmonic 1 4 7 := by unfold Harmonic; decide
theorem harmonic_unique (a x y b : Int) (hx : Harmonic a x b)
    (hy : Harmonic a y b) : x = y := by
  unfold Harmonic at *
  omega

/-!
# 5. First variation

Perturb the interior value by d. Expanding the two squares
separates the term linear in d from the quadratic term.

Exercise 5. Compute the energy change for a perturbation.
-/
theorem variation (a x b d : Int) :
    pathEnergy a (x+d) b =
      pathEnergy a x b + 2*d*(2*x-a-b) + 2*d*d := by
  simp [pathEnergy, edgeEnergy] <;> grind
theorem exercise_variation : pathEnergy 0 3 4 = 10 := by decide

/-!
# 6. Minimization at a harmonic vertex

When x is harmonic, the linear term in the variation vanishes.
The remaining term is nonnegative.

Exercise 6. Compare the energy after a displacement.
-/
theorem harmonic_variation (a x b d : Int) (h : Harmonic a x b) :
    pathEnergy a (x+d) b = pathEnergy a x b + 2*d*d := by
  have q : 2*x-a-b = 0 := by unfold Harmonic at h; omega
  rw [variation, q]
  simp
theorem harmonic_min (a x b y : Int) (h : Harmonic a x b) :
    pathEnergy a x b ≤ pathEnergy a y b := by
  have q := harmonic_variation a x b (y-x) h
  have z := square_nonnegative (y-x)
  have e : x+(y-x) = y := by omega
  rw [e] at q
  have t : 0 ≤ 2*(y-x)*(y-x) := by
    have f : 2*(y-x)*(y-x) = 2*((y-x)*(y-x)) := by grind
    rw [f]
    omega
  omega
theorem exercise_min : pathEnergy 0 2 4 ≤ pathEnergy 0 3 4 :=
  harmonic_min _ _ _ _ (by unfold Harmonic; decide)

/-!
# 7. Strictness

If the perturbed value differs from the harmonic value,
the squared difference is positive. Equality of energies
therefore forces the same interior value.

Exercise 7. Recover the minimizer from equality.
-/
theorem square_zero (d : Int) (h : d*d = 0) : d = 0 := by
  rcases Int.mul_eq_zero.mp h with e | e
  · exact e
  · exact e
theorem minimizer_unique (a x b y : Int) (h : Harmonic a x b)
    (he : pathEnergy a y b = pathEnergy a x b) : y = x := by
  have q := harmonic_variation a x b (y-x) h
  have e : x+(y-x) = y := by omega
  rw [e, he] at q
  have z : (y-x)*(y-x) = 0 := by
    have f : 2*(y-x)*(y-x) = 2*((y-x)*(y-x)) := by grind
    rw [f] at q
    omega
  have t := square_zero _ z
  omega
theorem exercise_unique (y : Int) (h : pathEnergy 0 y 4 = pathEnergy 0 2 4) :
    y = 2 := minimizer_unique _ _ _ _ (by unfold Harmonic; decide) h

/-!
# 8. Boundary shifts

Adding a constant to all vertex values preserves edge
differences and the total path energy.

Exercise 8. Shift a path by a constant.
-/
theorem energy_shift (a x b c : Int) :
    pathEnergy (a+c) (x+c) (b+c) = pathEnergy a x b := by
  simp [pathEnergy, edgeEnergy] <;> grind
theorem exercise_shift (a x b : Int) :
    pathEnergy (a+2) (x+2) (b+2) = pathEnergy a x b := energy_shift _ _ _ _

/-!
# 9. The midpoint identity

Even without an integer midpoint, the scaled identity
expresses the excess energy through the imbalance of the
two edge stretches.

Exercise 9. Verify the midpoint identity.
-/
theorem midpoint (a x b : Int) :
    2*pathEnergy a x b = (b-a)*(b-a) + (2*x-a-b)*(2*x-a-b) := by
  simp [pathEnergy, edgeEnergy] <;> grind
theorem exercise_midpoint : 2*pathEnergy 0 3 4 = 20 := by decide

/-!
# 10. Scope

This quadratic model illustrates the role of energy
minimization. A minimal surface minimizes or is stationary
for an area functional, and min-max theory needs a
space of competing families and a deformation argument.

Exercise 10. Apply harmonic minimization.
-/
theorem exercise_harmonic_min (a x b y : Int) (h : Harmonic a x b) :
    pathEnergy a x b ≤ pathEnergy a y b := harmonic_min _ _ _ _ h

end N34
