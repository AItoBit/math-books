import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

noncomputable section
namespace T17

/-!
# Automorphic L-Functions

A study edition on finite Euler products, 2026

An Euler product combines local factors indexed by primes.
Automorphic L-functions require additional representation-theoretic
and analytic data. This edition treats the algebra of finite
products and the elementary quadratic local factor.
-/

/-!
# 1. Finite products

A finite set of primes selects a partial product. We initially
allow arbitrary natural indices and complex local factors.
This keeps the algebra independent of the choice of primes.

Exercise 1. Compute the empty and singleton products.
-/
def partialProduct (f : ℕ → ℂ) (s : Finset ℕ) : ℂ := s.prod f

theorem empty (f : ℕ → ℂ) : partialProduct f ∅ = 1 := by
  simp [partialProduct]

theorem singleton (f : ℕ → ℂ) (p : ℕ) :
    partialProduct f {p} = f p := by
  simp [partialProduct]

theorem insert_product (f : ℕ → ℂ) (s : Finset ℕ) {p : ℕ} (hp : p ∉ s) :
    partialProduct f (insert p s) = f p * partialProduct f s :=
  Finset.prod_insert hp

theorem union (f : ℕ → ℂ) {s t : Finset ℕ} (h : Disjoint s t) :
    partialProduct f (s ∪ t) = partialProduct f s * partialProduct f t :=
  Finset.prod_union h

/-!
# 2. Enlarging a set

The difference between two nested sets isolates the new
factors. This identity is useful when comparing truncations.

Exercise 2. Split the larger product into old and new factors.
-/
theorem enlargement (f : ℕ → ℂ) {s t : Finset ℕ} (h : s ⊆ t) :
    partialProduct f t = partialProduct f (t \ s) * partialProduct f s := by
  exact (Finset.prod_sdiff h).symm

theorem multiplicative (f g : ℕ → ℂ) (s : Finset ℕ) :
    partialProduct (fun p => f p * g p) s =
      partialProduct f s * partialProduct g s := by
  exact Finset.prod_mul_distrib

theorem inverse (f : ℕ → ℂ) (s : Finset ℕ) :
    partialProduct (fun p => (f p)⁻¹) s = (partialProduct f s)⁻¹ := by
  change s.prod (fun p => (f p)⁻¹) = (s.prod f)⁻¹
  rw [Finset.prod_inv_distrib]

theorem nonzero (f : ℕ → ℂ) (s : Finset ℕ)
    (h : ∀ p ∈ s, f p ≠ 0) : partialProduct f s ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr h

/-!
# 3. Quadratic local factors

A degree-two denominator has the form 1 − a t + b t².
When it is nonzero its inverse defines a local factor.
The parameter t can later be specialized to p raised to −s.

Exercise 3. Verify the inverse identity.
-/
def quadratic (a b t : ℂ) : ℂ := 1 - a*t + b*t^2

def localFactor (a b t : ℂ) : ℂ := (quadratic a b t)⁻¹

theorem local_cancel (a b t : ℂ) (h : quadratic a b t ≠ 0) :
    localFactor a b t * quadratic a b t = 1 := by
  exact inv_mul_cancel₀ h

theorem quadratic_zero (a b : ℂ) : quadratic a b 0 = 1 := by
  simp [quadratic]

theorem factor_zero (a b : ℂ) : localFactor a b 0 = 1 := by
  simp [localFactor, quadratic_zero]

theorem quadratic_split (u v t : ℂ) :
    quadratic (u+v) (u*v) t = (1-u*t)*(1-v*t) := by
  unfold quadratic
  ring

theorem factor_split (u v t : ℂ) :
    localFactor (u+v) (u*v) t = (1-u*t)⁻¹ * (1-v*t)⁻¹ := by
  unfold localFactor
  rw [quadratic_split, mul_inv_rev]
  exact mul_comm _ _

/-!
# 4. Combining local factors

The split identity gives a factorization for any finite
selection of local parameters. Passing to an infinite
Euler product requires convergence estimates.

Exercise 4. Prove the finite factorization.
-/
theorem finite_split (u v t : ℕ → ℂ) (s : Finset ℕ) :
    partialProduct (fun p => localFactor (u p+v p) (u p*v p) (t p)) s =
    partialProduct (fun p => (1-u p*t p)⁻¹) s *
      partialProduct (fun p => (1-v p*t p)⁻¹) s := by
  unfold partialProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  exact factor_split _ _ _

/-!
# 5. Scope

The formal results concern finite algebraic identities.
Analytic continuation, functional equations and the
construction of automorphic representations require
further definitions and proofs.
-/

end T17
