import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace A30

/-!
# Cluster Algebras

A study edition on exchange relations, 2026

Cluster mutation replaces one variable using an exchange
relation. The simplest relation has two exchange monomials.
This edition develops the field arithmetic behind an exchange
and its reversal. Seeds, exchange matrices and Laurent
phenomena require further development.
-/

variable {K : Type*} [Field K]

/-!
# 1. Exchange

An exchange relation specifies the product of the old and new
variables. If the old variable is nonzero, the new one is
uniquely determined by the numerator.

Exercise 1. Prove existence and uniqueness.
-/
def exchange (x u v : K) : K := (u+v)/x

theorem exchange_relation {x : K} (hx : x ≠ 0) (u v : K) :
    x * exchange x u v = u+v := by
  unfold exchange
  exact mul_div_cancel₀ _ hx

theorem exchange_unique {x y u v : K} (hx : x ≠ 0)
    (h : x*y = u+v) : y = exchange x u v := by
  unfold exchange
  apply (eq_div_iff hx).2
  rw [← h]
  ring

theorem exchange_nonzero {x u v : K} (hx : x ≠ 0)
    (hs : u+v ≠ 0) : exchange x u v ≠ 0 :=
  div_ne_zero hs hx

/-!
# 2. Reversing an exchange

When the numerator and old variable are nonzero, the new
variable is nonzero as well. Applying the same exchange
again recovers the original variable.

Exercise 2. Prove involutivity on this domain.
-/
theorem exchange_twice {x u v : K} (hx : x ≠ 0)
    (hs : u+v ≠ 0) : exchange (exchange x u v) u v = x := by
  unfold exchange
  field_simp [hx, hs]

theorem exchange_injective {x y u v : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (hs : u+v ≠ 0)
    (h : exchange x u v = exchange y u v) : x = y := by
  have he := congrArg (fun z => exchange z u v) h
  rw [exchange_twice hx hs, exchange_twice hy hs] at he
  exact he

/-!
# 3. Symmetry and scaling

Interchanging the two exchange monomials preserves the
result. Scaling both monomials and the old variable by
the same nonzero scalar also preserves it.

Exercise 3. Verify both identities.
-/
theorem exchange_comm (x u v : K) :
    exchange x u v = exchange x v u := by
  unfold exchange
  rw [add_comm u v]

theorem exchange_scale {c : K} (hc : c ≠ 0) (x u v : K) :
    exchange (c*x) (c*u) (c*v) = exchange x u v := by
  unfold exchange
  rw [← mul_add]
  exact mul_div_mul_left _ _ hc

/-!
# 4. A numerical example

For x equal to two and exchange terms three and five,
the new variable is four. Repeating the exchange returns two.

Exercise 4. Check the calculation over the rationals.
-/
theorem example_exchange : exchange (2 : ℚ) 3 5 = 4 := by
  norm_num [exchange]

theorem example_reverse : exchange (4 : ℚ) 3 5 = 2 := by
  norm_num [exchange]

/-!
# 5. Scope

The reversal proof assumes the exchange numerator is
unchanged. In a general seed the matrix changes during
mutation. Establishing seed mutation and the Laurent
phenomenon requires further definitions and proofs.
-/

end A30
