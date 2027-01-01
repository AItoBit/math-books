import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open Polynomial
namespace T22

/-!
# Transcendence and Periods

A study edition on polynomial certificates, 2026

A number is algebraic over a coefficient ring when a nonzero
polynomial vanishes at it. Transcendence asserts that no such
certificate exists. This edition develops elementary certificate
manipulations. Period integrals and transcendence estimates
require further analytic and arithmetic tools.
-/

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-!
# 1. Certificates

A certificate consists of a nonzero polynomial together with
its vanishing equation. The negation of existence can be
expressed as injectivity at zero of evaluation.

Exercise 1. Convert between the two descriptions.
-/
theorem certificate {x : A} (p : R[X]) (hp : p ≠ 0)
    (hx : aeval x p = 0) : IsAlgebraic R x :=
  ⟨p, hp, hx⟩

theorem transcendence_test (x : A) :
    Transcendental R x ↔ ∀ p : R[X], aeval x p = 0 → p = 0 :=
  transcendental_iff

theorem certificate_excludes_transcendence {x : A} {p : R[X]}
    (hp : p ≠ 0) (hx : aeval x p = 0) : ¬ Transcendental R x := by
  intro ht
  exact hp ((transcendence_test x).1 ht p hx)

/-!
# 2. Products of certificates

If a polynomial vanishes at x, multiplying it by any
polynomial preserves vanishing. In a domain, multiplication
by a nonzero polynomial also preserves nonzeroness.

Exercise 2. Construct the resulting certificate.
-/
theorem multiply_vanishing {x : A} {p : R[X]} (hp : aeval x p = 0)
    (q : R[X]) : aeval x (q*p) = 0 := by
  rw [map_mul, hp, mul_zero]

theorem multiply_certificate [IsDomain R] {x : A} {p : R[X]}
    (hp : p ≠ 0) (hx : aeval x p = 0) {q : R[X]} (hq : q ≠ 0) :
    q*p ≠ 0 ∧ aeval x (q*p) = 0 :=
  ⟨mul_ne_zero hq hp, multiply_vanishing hx q⟩

theorem transcendental_product_test [IsDomain R] {x : A}
    (ht : Transcendental R x) {p q : R[X]}
    (h : aeval x (p*q) = 0) : p = 0 ∨ q = 0 := by
  have hpq : p*q = 0 := (transcendence_test x).1 ht _ h
  exact mul_eq_zero.mp hpq

/-!
# 3. Elements of the base ring

For a field of coefficients, an element coming from the base
ring has a linear certificate. The polynomial X minus the
constant coefficient vanishes at that element.

Exercise 3. Prove the linear certificate.
-/
theorem base_algebraic [Nontrivial R] (r : R) :
    IsAlgebraic R (algebraMap R A r) := by
  refine ⟨X - C r, ?_, ?_⟩
  · exact (monic_X_sub_C r).ne_zero
  · simp

theorem base_not_transcendental [Nontrivial R] (r : R) :
    ¬ Transcendental R (algebraMap R A r) := by
  intro h
  exact h (base_algebraic r)

/-!
# 4. Translating a certificate

Evaluation respects subtraction. If x satisfies p, then x
also satisfies p plus a polynomial whose evaluation is zero.
This gives a way to combine independently obtained relations.

Exercise 4. Verify closure of vanishing under addition.
-/
theorem add_vanishing {x : A} {p q : R[X]}
    (hp : aeval x p = 0) (hq : aeval x q = 0) :
    aeval x (p+q) = 0 := by
  rw [map_add, hp, hq, add_zero]

theorem sub_vanishing {x : A} {p q : R[X]}
    (hp : aeval x p = 0) (hq : aeval x q = 0) :
    aeval x (p-q) = 0 := by
  rw [map_sub, hp, hq, sub_zero]

theorem zero_algebraic [Nontrivial R] : IsAlgebraic R (0 : A) := by
  simpa using (base_algebraic (A := A) (0 : R))

/-!
# 5. Scope

A vanishing polynomial is useful only after checking that it
is nonzero. The zero polynomial vanishes everywhere and gives
no information about algebraicity. Periods arise from integrals
of algebraic forms over suitable domains, and determining their
algebraic relations requires additional results.
-/

end T22
