import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G22

/-!
# Birational Geometry

A study edition on rational transformations of the line, 2026

Birational maps admit rational inverses on suitable open
sets. On the affine line, inversion followed by scaling and
translation gives an elementary example. This edition
proves the inverse identities on the domains where the
denominators are nonzero.
-/

variable {K : Type*} [Field K]

/-!
# 1. Rational transformations

For nonzero a, the function a divided by x, then translated
by b, is defined geometrically away from zero. Lean's field
division is total, so the hypotheses in the inverse formulas
make the geometric domain explicit.

Exercise 1. Recover x from its image.
-/
def transform (a b x : K) : K := a / x + b

def recover (a b y : K) : K := a / (y - b)

theorem recover_transform {a b x : K} (ha : a ≠ 0) (hx : x ≠ 0) :
    recover a b (transform a b x) = x := by
  unfold recover transform
  have he : a / x + b - b = a / x := by ring
  rw [he]
  field_simp [ha, hx] <;> ring

theorem transform_recover {a b y : K} (ha : a ≠ 0)
    (hy : y - b ≠ 0) : transform a b (recover a b y) = y := by
  unfold transform recover
  have he : a / (a / (y - b)) = y - b := by
    field_simp [ha, hy] <;> ring
  rw [he]
  ring

/-!
# 2. Domain conditions

The image of a nonzero coordinate avoids the translated
origin. Conversely, recovering a point different from that
origin yields a nonzero coordinate.

Exercise 2. Establish both nonvanishing statements.
-/
theorem transform_avoids {a b x : K} (ha : a ≠ 0) (hx : x ≠ 0) :
    transform a b x - b ≠ 0 := by
  have he : transform a b x - b = a / x := by
    unfold transform
    ring
  rw [he]
  exact div_ne_zero ha hx

theorem recover_nonzero {a b y : K} (ha : a ≠ 0) (hy : y - b ≠ 0) :
    recover a b y ≠ 0 :=
  div_ne_zero ha hy

/-!
# 3. Injectivity and surjectivity on the open domains

Equal images of two nonzero coordinates give equal coordinates
by applying the recovery map. Every point away from b has a
preimage supplied by that map.

Exercise 3. Prove the two assertions.
-/
theorem transform_injective {a b x z : K} (ha : a ≠ 0)
    (hx : x ≠ 0) (hz : z ≠ 0)
    (he : transform a b x = transform a b z) : x = z := by
  have h := congrArg (recover a b) he
  rw [recover_transform ha hx, recover_transform ha hz] at h
  exact h

theorem transform_hits {a b y : K} (ha : a ≠ 0) (hy : y - b ≠ 0) :
    ∃ x : K, x ≠ 0 ∧ transform a b x = y :=
  ⟨recover a b y, recover_nonzero ha hy, transform_recover ha hy⟩

/-!
# 4. Composition

Two such transformations need not have the same form
after composition. Their inverse identities still compose
on any domain where the intermediate conditions hold.

Exercise 4. State the composed recovery identity.
-/
theorem recover_twice {a b c d x : K} (ha : a ≠ 0) (hc : c ≠ 0)
    (hx : x ≠ 0) (hy : transform a b x ≠ 0) :
    recover a b (recover c d (transform c d (transform a b x))) = x := by
  rw [recover_transform hc hy, recover_transform ha hx]

/-!
# 5. Scope

This example exhibits rational inverse formulas on open
subsets of the affine line. General birational maps require
the language of varieties and rational maps.
-/

end G22
