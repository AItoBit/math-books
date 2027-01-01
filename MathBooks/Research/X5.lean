import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace X5

/-!
# Mirror Symmetry

A study edition on reflected bidegrees, 2026

Mirror symmetry relates geometric invariants of different
spaces. For Calabi–Yau varieties, a familiar numerical
prediction exchanges certain Hodge numbers by reflecting
one degree. This edition studies the index reflection.
The construction of mirror varieties requires further geometry.
-/

/-!
# 1. Reflection of indices

Reflect the first index about the dimension n. Applying the
reflection twice restores the original index.

Exercise 1. Prove involutivity.
-/
def reflect (n p : ℤ) : ℤ := n-p

theorem reflect_twice (n p : ℤ) : reflect n (reflect n p) = p := by
  unfold reflect
  ring

theorem reflect_injective (n : ℤ) : Function.Injective (reflect n) := by
  intro p q h
  have he := congrArg (reflect n) h
  simpa only [reflect_twice] using he

theorem reflect_bounds {n p : ℤ} (h₁ : 0 ≤ p) (h₂ : p ≤ n) :
    0 ≤ reflect n p ∧ reflect n p ≤ n := by
  unfold reflect
  omega

/-!
# 2. Reflected arrays

An array of numbers can be reflected in its first index.
This operation is itself an involution on arrays.

Exercise 2. Recover the original array.
-/
def mirror (n : ℤ) (h : ℤ → ℤ → ℕ) : ℤ → ℤ → ℕ :=
  fun p q => h (reflect n p) q

theorem mirror_twice (n : ℤ) (h : ℤ → ℤ → ℕ) :
    mirror n (mirror n h) = h := by
  funext p q
  exact congrArg (fun t => h t q) (reflect_twice n p)

theorem mirror_value (n : ℤ) (h : ℤ → ℤ → ℕ) (p q : ℤ) :
    mirror n h p q = h (n-p) q := rfl

theorem mirror_middle (n p : ℤ) (h : ℤ → ℤ → ℕ) (q : ℤ)
    (hp : 2*p=n) : mirror n h p q = h p q := by
  have he : n-p=p := by omega
  exact congrArg (fun t => h t q) he

/-!
# 3. Total degrees

Reflection changes the total degree by n minus twice the
first index. It exchanges the two endpoints of a row.

Exercise 3. Verify both statements.
-/
theorem degree_reflected (n p q : ℤ) :
    reflect n p + q = (p+q) + (n-2*p) := by
  unfold reflect
  ring

theorem reflect_endpoints (n : ℤ) : reflect n 0 = n ∧ reflect n n = 0 := by
  simp [reflect]

/-!
# 4. Scope

These index identities express the numerical reflection.
Mirror symmetry involves far more than a reflected array,
including geometric and categorical equivalences.
-/

end X5
