import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G40

/-!
# K-Stability

A study edition on numerical invariants, 2026

K-stability tests degenerations of a polarized variety using
numerical invariants. A common convention for the leading
Futaki expression compares coefficients of Hilbert and
weight polynomials. Here we study that rational expression
and its sign under a positive leading coefficient.
Geometric test configurations require further development.
-/

variable {K : Type*} [Field K]

/-!
# 1. Numerical data

The coefficients a₀ and a₁ come from the Hilbert polynomial.
The coefficients b₀ and b₁ come from the weight polynomial.
We work with a positive a₀ and use one explicit sign convention.

Exercise 1. Clear the denominator in the invariant.
-/
structure Data (K : Type*) where
  a₀ : K
  a₁ : K
  b₀ : K
  b₁ : K

def futaki (d : Data K) : K := (d.b₀*d.a₁ - d.b₁*d.a₀) / d.a₀

theorem futaki_numerator (d : Data K) (h : d.a₀ ≠ 0) :
    futaki d * d.a₀ = d.b₀*d.a₁ - d.b₁*d.a₀ := by
  exact div_mul_cancel₀ _ h

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem futaki_sign (d : Data K) (h : 0 < d.a₀) :
    0 < futaki d ↔ 0 < d.b₀*d.a₁ - d.b₁*d.a₀ := by
  unfold futaki
  exact div_pos_iff_of_pos_right h

theorem futaki_nonneg (d : Data K) (h : 0 < d.a₀) :
    0 ≤ futaki d ↔ 0 ≤ d.b₀*d.a₁ - d.b₁*d.a₀ := by
  constructor
  · intro hh
    have ht := mul_nonneg hh (le_of_lt h)
    rw [futaki_numerator d (ne_of_gt h)] at ht
    exact ht
  · intro hh
    exact div_nonneg hh (le_of_lt h)

end Ordered

/-!
# 2. Vanishing

A zero invariant means the two coefficient pairs are
proportional when the leading Hilbert coefficient is nonzero.

Exercise 2. Express vanishing as an equality of products.
-/
theorem futaki_zero (d : Data K) (h : d.a₀ ≠ 0) :
    futaki d = 0 ↔ d.b₀*d.a₁ = d.b₁*d.a₀ := by
  unfold futaki
  rw [div_eq_zero_iff, sub_eq_zero]
  simp [h]

theorem proportional_zero (d : Data K) (c : K)
    (h₀ : d.b₀ = c*d.a₀) (h₁ : d.b₁ = c*d.a₁) (ha : d.a₀ ≠ 0) :
    futaki d = 0 := by
  apply (futaki_zero d ha).2
  rw [h₀, h₁]
  ring

/-!
# 3. Changing the weight

Adding a scalar multiple of the Hilbert coefficients to the
weight coefficients leaves the expression unchanged. Multiplying
all weights by a scalar multiplies the invariant by that scalar.

Exercise 3. Verify both transformation rules.
-/
def twist (d : Data K) (c : K) : Data K :=
  ⟨d.a₀, d.a₁, d.b₀+c*d.a₀, d.b₁+c*d.a₁⟩

def rescale (d : Data K) (c : K) : Data K :=
  ⟨d.a₀, d.a₁, c*d.b₀, c*d.b₁⟩

theorem futaki_twist (d : Data K) (c : K) :
    futaki (twist d c) = futaki d := by
  unfold futaki twist
  dsimp
  congr 1
  ring

theorem futaki_rescale (d : Data K) (c : K) :
    futaki (rescale d c) = c * futaki d := by
  unfold futaki rescale
  dsimp
  rw [← mul_div_assoc]
  congr 1
  ring

/-!
# 4. Scope

These calculations establish numerical invariance under the
specified coefficient changes. Defining K-stability also
requires the admissible test configurations and a choice of
polarization. Those constructions remain to be developed.
-/

end G40
