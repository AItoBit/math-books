import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace X10

/-!
# Chromatic Homotopy Theory

A study edition on prime-power scales, 2026

Chromatic homotopy theory organizes phenomena by height at a
prime. The integers p to the power n occur in height
calculations for formal groups. This edition develops their
elementary order and multiplication properties. Spectra and
chromatic localization require further development.
-/

def scale (p n : ℕ) : ℕ := p^n

theorem scale_zero (p : ℕ) : scale p 0 = 1 := by simp [scale]

theorem scale_add (p m n : ℕ) :
    scale p (m+n) = scale p m * scale p n := by
  exact pow_add _ _ _

theorem scale_positive {p : ℕ} (hp : 0 < p) (n : ℕ) :
    0 < scale p n := by
  exact pow_pos hp _

theorem scale_strict {p : ℕ} (hp : 1 < p) :
    StrictMono (scale p) := by
  intro m n h
  exact Nat.pow_lt_pow_right hp h

theorem height_unique {p m n : ℕ} (hp : 1 < p)
    (h : scale p m = scale p n) : m = n :=
  (scale_strict hp).injective h

/-!
# 2. Iterating scales

Taking a prime-power scale repeatedly multiplies the
exponents. This distinguishes iteration from addition.

Exercise 2. Prove the iteration formula.
-/
theorem scale_iterate (p m n : ℕ) :
    scale (scale p m) n = scale p (m*n) := by
  exact (pow_mul _ _ _).symm

theorem scale_successor (p n : ℕ) :
    scale p (n+1) = scale p n * p := by
  exact pow_succ _ _

/-!
# 3. Scope

These arithmetic identities describe the indexing scales.
A formal group has a p-series whose first nonzero term
determines height under suitable hypotheses. The p-series
and its connection to spectra are outside this edition.
-/

end X10
