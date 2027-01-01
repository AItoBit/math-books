import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace X2

/-!
# Derived Algebraic Geometry

A study edition on square-zero extensions, 2026

Infinitesimal extensions are a basic ingredient in the
study of deformation problems. The dual numbers describe
a first-order extension with a square-zero direction.
This edition verifies the arithmetic of that extension.
Derived rings and geometric stacks require further structure.
-/

variable {R : Type*} [CommRing R]

/-!
# 1. First-order coordinates

A pair consists of a base coefficient and an infinitesimal
coefficient. Multiplication discards the product of two
infinitesimal terms.

Exercise 1. Define multiplication and verify associativity.
-/
def times (x y : R × R) : R × R :=
  (x.1*y.1, x.1*y.2 + x.2*y.1)

theorem times_assoc (x y z : R × R) :
    times (times x y) z = times x (times y z) := by
  apply Prod.ext <;> dsimp [times] <;> ring

theorem times_comm (x y : R × R) : times x y = times y x := by
  apply Prod.ext <;> dsimp [times] <;> ring

def epsilon : R × R := (0, 1)

theorem epsilon_square : times (epsilon : R × R) epsilon = (0, 0) := by
  apply Prod.ext <;> simp [times, epsilon]

/-!
# 2. Units and coefficients

Multiplying by the pair one and zero leaves both coefficients
unchanged. A pure infinitesimal has zero base coefficient.

Exercise 2. Prove the identity and pure-product rules.
-/
theorem times_one (x : R × R) : times x (1, 0) = x := by
  cases x
  simp [times]

theorem pure_product (a b : R) : times (0, a) (0, b) = (0, 0) := by
  simp [times]

theorem scalar_product (a b c d : R) :
    times (a, b) (c, d) = (a*c, a*d+b*c) := rfl

/-!
# 3. Projection

Taking the first coordinate respects multiplication.
The second coordinate satisfies the product rule relative
to the first-coordinate projection.

Exercise 3. Recover both coordinate equations.
-/
theorem base_product (x y : R × R) :
    (times x y).1 = x.1*y.1 := rfl

theorem infinitesimal_product (x y : R × R) :
    (times x y).2 = x.1*y.2 + x.2*y.1 := rfl

theorem scalar_associativity (a b c : R) :
    times (a, 0) (times (b, 0) (0, c)) =
      times (times (a, 0) (b, 0)) (0, c) := by
  exact (times_assoc _ _ _).symm

/-!
# 4. Scope

These formulas model ordinary square-zero extensions.
Derived algebraic geometry also uses homotopical information
that is absent from this pair construction.
-/

end X2
