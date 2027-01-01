import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace N49

/-!
# Noncommutative Geometry

A study edition on commutators, 2026

Noncommutative geometry studies algebras as coordinate
objects even when multiplication is noncommutative.
The commutator measures the failure of two elements
to commute. This edition proves its basic identities.
Spectral triples and cyclic cohomology require further work.
-/

variable {A : Type*} [Ring A]

/-!
# 1. Commutators

For elements a and b the commutator is their product
in one order minus their product in the other order.

Exercise 1. Establish antisymmetry and additivity.
-/
def bracket (a b : A) : A := a*b - b*a

theorem self (a : A) : bracket a a = 0 := by
  simp [bracket]

theorem antisymmetric (a b : A) : bracket a b = - bracket b a := by
  unfold bracket
  abel

theorem add_left (a b c : A) :
    bracket (a+b) c = bracket a c + bracket b c := by
  unfold bracket
  noncomm_ring

theorem add_right (a b c : A) :
    bracket a (b+c) = bracket a b + bracket a c := by
  unfold bracket
  noncomm_ring

/-!
# 2. Product rule

The commutator with a fixed element is a derivation.
The order of factors matters in the product rule.

Exercise 2. Expand both products.
-/
theorem leibniz (a b c : A) :
    bracket a (b*c) = bracket a b * c + b * bracket a c := by
  unfold bracket
  noncomm_ring

theorem leibniz_left (a b c : A) :
    bracket (a*b) c = a * bracket b c + bracket a c * b := by
  unfold bracket
  noncomm_ring

/-!
# 3. Jacobi identity

The cyclic sum of nested commutators vanishes.
This is the identity that makes the commutator a Lie bracket.

Exercise 3. Expand and cancel the terms.
-/
theorem jacobi (a b c : A) :
    bracket a (bracket b c) + bracket b (bracket c a) +
      bracket c (bracket a b) = 0 := by
  unfold bracket
  noncomm_ring

theorem zero_iff_commute (a b : A) :
    bracket a b = 0 ↔ a*b=b*a := sub_eq_zero

/-!
# 4. Scope

These are identities in any associative ring. Operator
algebras, topologies and spectral data supply the additional
structure used in noncommutative geometry.
-/

end N49
