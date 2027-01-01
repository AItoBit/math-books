import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G21

/-!
# Gauge Theory

A study edition on abelian gauge transformations, 2026

In an abelian model a connection is represented by a
one-form and a gauge parameter by a function. Adding the
differential of the parameter changes the connection while
preserving its curvature. This edition proves the algebraic
identities for consecutive differentials. Nonabelian gauge
fields require additional structures.
-/

variable {K A B C : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

/-!
# 1. Gauge shifts

Let d take parameters to changes in the connection. A shift
adds such a change to the original connection.

Exercise 1. Prove the composition rule.
-/
def shift (d : A →ₗ[K] B) (a : B) (u : A) : B := a + d u

theorem shift_zero (d : A →ₗ[K] B) (a : B) : shift d a 0 = a := by
  simp [shift]

theorem shift_comp (d : A →ₗ[K] B) (a : B) (u v : A) :
    shift d (shift d a u) v = shift d a (u+v) := by
  simp [shift, map_add, add_assoc]

theorem shift_inverse (d : A →ₗ[K] B) (a : B) (u : A) :
    shift d (shift d a u) (-u) = a := by
  rw [shift_comp, add_neg_cancel, shift_zero]

/-!
# 2. Curvature

Let D take a connection to its curvature. In a complex,
the composite of consecutive differentials vanishes.
The curvature then remains unchanged by a gauge shift.

Exercise 2. Prove gauge invariance.
-/
def curvature (D : B →ₗ[K] C) (a : B) : C := D a

theorem curvature_invariant (d : A →ₗ[K] B) (D : B →ₗ[K] C)
    (h : D.comp d = 0) (a : B) (u : A) :
    curvature D (shift d a u) = curvature D a := by
  have hz : D (d u) = 0 :=
    congrArg (fun f : A →ₗ[K] C => f u) h
  simp [curvature, shift, map_add, hz]

theorem curvature_equal_of_shift (d : A →ₗ[K] B) (D : B →ₗ[K] C)
    (h : D.comp d = 0) {a b : B} (u : A)
    (hu : b = shift d a u) : curvature D b = curvature D a := by
  rw [hu, curvature_invariant d D h]

/-!
# 3. Gauge parameters with zero differential

A parameter in the kernel of d leaves every connection
unchanged. Conversely, fixing one connection forces the
parameter into the kernel.

Exercise 3. Characterize these parameters.
-/
theorem shift_fixed_iff (d : A →ₗ[K] B) (a : B) (u : A) :
    shift d a u = a ↔ u ∈ d.ker := by
  change a + d u = a ↔ d u = 0
  exact add_eq_left

/-!
# 4. Scope

This model uses linear maps and a vanishing composite.
Gauge theory on bundles also involves changes of
trivialization and nonlinear terms for nonabelian groups.
-/

end G21
