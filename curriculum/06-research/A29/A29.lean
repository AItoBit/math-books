import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace A29

/-!
# Noncommutative Projective Geometry

A study edition on homogeneous degrees, 2026

A graded ring organizes elements by degree. Products of
homogeneous elements add degrees, even when the ring is
noncommutative. This edition studies the multiplicative
part of a grading. Quotient categories and noncommutative
projective schemes require further development.
-/

variable {R : Type*} [Ring R]

/-!
# 1. Degree rules

We record the degree rules used in products and powers.
A full grading also includes an additive decomposition.

Exercise 1. Prove the degree of a power.
-/
structure Degrees (R : Type*) [Ring R] where
  homogeneous : ℕ → R → Prop
  one : homogeneous 0 1
  product : ∀ {i j x y}, homogeneous i x → homogeneous j y →
    homogeneous (i+j) (x*y)

theorem power_degree (D : Degrees R) {n : ℕ} {x : R}
    (hx : D.homogeneous n x) (m : ℕ) :
    D.homogeneous (n*m) (x^m) := by
  induction m with
  | zero => simpa using D.one
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact D.product ih hx

theorem product_power_degree (D : Degrees R) {i j : ℕ} {x y : R}
    (hx : D.homogeneous i x) (hy : D.homogeneous j y) (m n : ℕ) :
    D.homogeneous (i*m+j*n) (x^m*y^n) :=
  D.product (power_degree D hx m) (power_degree D hy n)

/-!
# 2. Words

The order of factors matters in a noncommutative ring.
A list of homogeneous elements has degree given by the sum
of its assigned degrees.

Exercise 2. Verify the rule for concatenating words.
-/
def word (l : List R) : R := l.prod

theorem word_append (l m : List R) :
    word (l++m) = word l * word m := by
  exact List.prod_append

theorem word_cons (x : R) (l : List R) :
    word (x::l) = x * word l := rfl

theorem degree_word (D : Degrees R) (l : List (ℕ × R))
    (h : ∀ p ∈ l, D.homogeneous p.1 p.2) :
    D.homogeneous (l.map Prod.fst).sum (word (l.map Prod.snd)) := by
  induction l with
  | nil => exact D.one
  | cons p l ih =>
    change D.homogeneous (p.1 + (l.map Prod.fst).sum)
      (p.2 * word (l.map Prod.snd))
    exact D.product (h p (by simp)) (ih (by
      intro q hq
      exact h q (by simp [hq])))

/-!
# 3. Scope

Homogeneous degree is compatible with ordered multiplication.
An Artin-Zhang construction also requires graded modules and
a quotient by torsion modules. Those categories are outside
the present development.
-/

end A29
