import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G37

/-!
# Hodge Theory

A study edition on symmetries of Hodge numbers, 2026

For a compact Kähler manifold, Hodge numbers describe
dimensions of components of cohomology. Two familiar
symmetries come from complex conjugation and duality.
This edition studies consequences of those symmetries at
the level of numerical arrays. The geometric construction
of the decomposition requires further development.
-/

/-!
# 1. Numerical symmetries

Write h(p,q) for a natural number indexed by two degrees.
Conjugation exchanges the degrees. Duality reflects both
degrees about the dimension.

Exercise 1. Prove the combined symmetry.
-/
structure Diamond (n : ℤ) where
  number : ℤ → ℤ → ℕ
  conjugate : ∀ p q, number p q = number q p
  dual : ∀ p q, number p q = number (n-p) (n-q)

theorem antiDiagonal {n : ℤ} (h : Diamond n) (p q : ℤ) :
    h.number p q = h.number (n-q) (n-p) := by
  rw [h.dual p q, h.conjugate]

theorem dual_twice {n : ℤ} (h : Diamond n) (p q : ℤ) :
    h.number (n-(n-p)) (n-(n-q)) = h.number p q := by
  have hp : n-(n-p) = p := by omega
  have hq : n-(n-q) = q := by omega
  rw [hp, hq]

theorem diagonal_dual {n : ℤ} (h : Diamond n) (p : ℤ) :
    h.number p p = h.number (n-p) (n-p) :=
  h.dual p p

/-!
# 2. Total degree

The component indexed by p and q contributes to total
degree p + q. Duality takes that degree to 2n − (p + q).
Conjugation preserves total degree.

Exercise 2. Verify both index identities.
-/
theorem dual_degree (n p q : ℤ) :
    (n-p)+(n-q) = 2*n-(p+q) := by ring

theorem conjugate_degree (p q : ℤ) : p+q=q+p := add_comm _ _

theorem degree_middle {n p q : ℤ} (h : p+q=n) :
    (n-p)+(n-q)=n := by omega

/-!
# 3. Primitive indices

The inequalities 0 ≤ p,q ≤ n define the square of possible
bidegrees for a complex n-dimensional manifold. Both
symmetries preserve this square.

Exercise 3. Verify preservation under reflection.
-/
def inSquare (n p q : ℤ) : Prop :=
  0 ≤ p ∧ p ≤ n ∧ 0 ≤ q ∧ q ≤ n

theorem square_swap {n p q : ℤ} (h : inSquare n p q) :
    inSquare n q p := by
  unfold inSquare at *
  omega

theorem square_dual {n p q : ℤ} (h : inSquare n p q) :
    inSquare n (n-p) (n-q) := by
  unfold inSquare at *
  omega

theorem square_dual_iff (n p q : ℤ) :
    inSquare n (n-p) (n-q) ↔ inSquare n p q := by
  constructor
  · intro h
    unfold inSquare at *
    omega
  · exact square_dual

/-!
# 4. Examples

A constant array satisfies the two numerical symmetries.
This illustrates that the symmetries alone do not characterize
Hodge numbers of a particular manifold.

Exercise 4. Construct the constant example.
-/
def constant (n : ℤ) (c : ℕ) : Diamond n where
  number _ _ := c
  conjugate _ _ := rfl
  dual _ _ := rfl

theorem constant_value (n : ℤ) (c : ℕ) (p q : ℤ) :
    (constant n c).number p q = c := rfl

/-!
# 5. Scope

The numerical identities follow directly from the stated
symmetries. Hodge decomposition, the Hodge star and the
Lefschetz theorem are needed to obtain deeper geometric
constraints on these numbers.
-/

end G37
