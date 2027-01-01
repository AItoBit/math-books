import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace X7

/-!
# Topological Field Theory

A study edition on trace pairings, 2026

A two-dimensional oriented topological field theory is related
to a commutative Frobenius algebra. The multiplication and
trace give a pairing on the algebra. This edition proves the
associativity and symmetry identities of that pairing.
The categorical classification requires further development.
-/

variable {R S : Type*} [CommRing R] [AddCommGroup S]

/-!
# 1. Trace pairing

An additive functional on a commutative ring defines a
pairing by evaluating a product. Associativity of multiplication
makes the pairing compatible with multiplication.

Exercise 1. Prove symmetry and the associativity rule.
-/
def pairing (τ : R →+ S) (a b : R) : S := τ (a*b)

theorem pairing_symm (τ : R →+ S) (a b : R) :
    pairing τ a b = pairing τ b a := by
  unfold pairing
  rw [mul_comm a b]

theorem pairing_assoc (τ : R →+ S) (a b c : R) :
    pairing τ (a*b) c = pairing τ a (b*c) := by
  unfold pairing
  rw [mul_assoc]

theorem pairing_add_left (τ : R →+ S) (a b c : R) :
    pairing τ (a+b) c = pairing τ a c + pairing τ b c := by
  simp [pairing, add_mul]

theorem pairing_add_right (τ : R →+ S) (a b c : R) :
    pairing τ a (b+c) = pairing τ a b + pairing τ a c := by
  simp [pairing, mul_add]

/-!
# 2. Units and zero

The unit identifies the trace with pairing against one.
Zero pairs to zero with every element.

Exercise 2. Verify these identities.
-/
theorem pairing_unit (τ : R →+ S) (a : R) : pairing τ 1 a = τ a := by
  simp [pairing]

theorem pairing_zero (τ : R →+ S) (a : R) : pairing τ 0 a = 0 := by
  simp [pairing]

/-!
# 3. Nondegeneracy

A pairing is nondegenerate on the left when only zero
pairs to zero with every element. Symmetry gives the
corresponding right-hand statement.

Exercise 3. Transfer the criterion to the other side.
-/
def LeftNondegenerate (τ : R →+ S) : Prop :=
  ∀ a, (∀ b, pairing τ a b = 0) → a = 0

theorem right_nondegenerate (τ : R →+ S) (h : LeftNondegenerate τ)
    (b : R) (hb : ∀ a, pairing τ a b = 0) : b = 0 := by
  apply h b
  intro a
  rw [pairing_symm]
  exact hb a

/-!
# 4. Scope

A Frobenius algebra requires an appropriate nondegenerate
bilinear pairing over a field. The identities here describe
the elementary trace pairing and its multiplicative laws.
-/

end X7
