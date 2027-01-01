import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open scoped BigOperators
noncomputable section
namespace N50

/-!
# Pluripotential Theory and Complex Monge-Ampère Equations

A study edition on positive quadratic energies, 2026

The complex Monge-Ampère operator is built from a complex
Hessian. Positive quadratic potentials provide elementary
examples for the positivity underlying this theory. This
edition treats their coordinate energy and its basic
inequalities. The nonlinear operator and weak solutions
require further development.
-/

variable {ι : Type*} [Fintype ι]

/-!
# 1. Coordinate energy

For a finite list of complex coordinates, sum the squares of
their norms. Every summand is nonnegative.

Exercise 1. Prove nonnegativity and the coordinate bounds.
-/
def energy (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2

theorem energy_nonneg (z : ι → ℂ) : 0 ≤ energy z := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg ‖z i‖)

theorem coordinate_le (z : ι → ℂ) (i : ι) :
    ‖z i‖ ^ 2 ≤ energy z := by
  classical
  exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖z j‖)
    (Finset.mem_univ i)

theorem energy_zero : energy (0 : ι → ℂ) = 0 := by
  simp [energy]

theorem energy_eq_zero {z : ι → ℂ} (h : energy z = 0) : z = 0 := by
  funext i
  have hi := coordinate_le z i
  have hz : ‖z i‖ ^ 2 = 0 := le_antisymm (h ▸ hi) (sq_nonneg _)
  have hn : ‖z i‖ = 0 := sq_eq_zero_iff.mp hz
  simpa using (norm_eq_zero.mp hn)

/-!
# 2. Scaling

Multiplication by a complex scalar scales the energy by
the square of its norm. In particular multiplication by
a scalar of norm one preserves energy.

Exercise 2. Derive the scaling formula.
-/
theorem energy_scale (a : ℂ) (z : ι → ℂ) :
    energy (fun i => a * z i) = ‖a‖ ^ 2 * energy z := by
  simp only [energy, norm_mul, mul_pow, Finset.mul_sum]

theorem energy_neg (z : ι → ℂ) :
    energy (fun i => -z i) = energy z := by
  simp [energy]

theorem energy_conj (z : ι → ℂ) :
    energy (fun i => star (z i)) = energy z := by
  simp [energy]

/-!
# 3. Adding coordinates

The norm triangle inequality gives an elementary bound on
the energy of a sum. The scalar estimate follows by
expanding a square.

Exercise 3. Prove the bound coordinate by coordinate.
-/
theorem square_bound (a b : ℂ) :
    ‖a+b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := norm_add_le a b
  have h' : ‖a+b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem energy_add (z w : ι → ℂ) :
    energy (fun i => z i + w i) ≤ 2 * (energy z + energy w) := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => square_bound (z i) (w i))

/-!
# 4. Scope

This energy is the simplest positive quadratic example.
General Hermitian forms, complex Hessians, plurisubharmonic
functions and Monge-Ampère measures require additional theory.
-/

end N50
