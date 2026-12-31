import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.Tactic.Tauto

set_option autoImplicit false
noncomputable section

/-!
# Schemes

## Principal opens in a spectrum

The prime spectrum of a commutative ring R has prime ideals as points. For a ∈ R, the principal open D(a) consists of prime ideals that do not contain a. Every prime ideal is proper, so D(1) is the whole spectrum and D(0) is empty.

### Argument

Primality says ab belongs to a prime ideal exactly when a or b does. Negating that statement yields D(ab) = D(a) ∩ D(b). For positive n, D(aⁿ) = D(a).

### Worked exercise

Show that if a divides b, then D(b) is contained in D(a).

### Solution

Write b = ac. If a prime ideal contained a, closure under multiplication would force it to contain b. A point of D(b) therefore cannot contain a.

## Scope and next work

The full development remains to be written and formalized. Topics include Structure sheaves, gluing, morphisms, properness, Proj and flatness.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G13: Schemes*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G13
variable {R : Type*} [CommRing R]

def principal (a : R) : Set (PrimeSpectrum R) := {p | a ∉ p.asIdeal}

theorem principal_one : principal (1 : R) = Set.univ := by
  ext p
  change (1 ∉ p.asIdeal) ↔ True
  exact iff_true_intro p.isPrime.one_notMem

theorem principal_zero : principal (0 : R) = ∅ := by
  ext p
  simp [principal]

theorem principal_mul (a b : R) :
    principal (a*b) = principal a ∩ principal b := by
  ext p
  change (a*b ∉ p.asIdeal) ↔ (a ∉ p.asIdeal ∧ b ∉ p.asIdeal)
  rw [p.isPrime.mul_mem_iff_mem_or_mem]
  tauto

theorem principal_pow (a : R) (n : ℕ) (hn : n ≠ 0) :
    principal (a^n) = principal a := by
  ext p
  change (a^n ∉ p.asIdeal) ↔ (a ∉ p.asIdeal)
  exact not_congr (p.isPrime.pow_mem_iff_mem n (Nat.pos_of_ne_zero hn))

theorem principal_subset_of_dvd {a b : R} (h : a ∣ b) :
    principal b ⊆ principal a := by
  intro p hp ha
  obtain ⟨c, rfl⟩ := h
  exact hp (p.asIdeal.mul_mem_right c ha)

end MathBooks.Graduate.G13
