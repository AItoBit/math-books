/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RingTheory.Nullstellensatz
import Math3.Core

section


namespace Math3.Exercises.A7

open MvPolynomial

 

@[book "exr:nlst-lean"]
def NlstLean : Prop :=
  ∀ {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ} (J : Ideal (MvPolynomial (Fin n) k))
    (f : MvPolynomial (Fin n) k), (∀ a ∈ zeroLocus k J, aeval a f = 0) → ∃ m : ℕ, f ^ m ∈ J

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

open MvPolynomial

 

@[book "exr:nlst-lean"]
theorem nlstLean : NlstLean := by
  delta NlstLean
  intro k _ _ n J f hf
  have h : f ∈ vanishingIdeal k (zeroLocus k J) := fun a ha => hf a ha
  rw [vanishingIdeal_zeroLocus_eq_radical (K := k) J] at h
  exact h

end Math3.Solutions.A7

end
