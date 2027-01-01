/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RingTheory.MvPolynomial.Groebner
import Math3.Core

section


namespace Math3.Exercises.A7

open scoped MonomialOrder

universe w

 

@[book "exr:grob-lean"]
def GrobLean : Prop :=
  ∀ (F σ : Type*) [Field F] (m : MonomialOrder.{_, w} σ) (s : ℕ)
    (b : Fin s → MvPolynomial σ F), (∀ i, b i ≠ 0) → ∀ f : MvPolynomial σ F,
      ∃ (q : Fin s → MvPolynomial σ F) (r : MvPolynomial σ F),
        f = ∑ i, q i * b i + r ∧
        (∀ i, m.degree (b i * q i) ≼[m] m.degree f) ∧
        ∀ c ∈ r.support, ∀ i, ¬ m.degree (b i) ≤ c

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:grob-lean"]
theorem grobLean : GrobLean := by
  delta GrobLean
  intro F σ _ m s b hb f
  have hu : ∀ i, IsUnit (m.leadingCoeff (b i)) := fun i =>
    (m.leadingCoeff_ne_zero_iff.mpr (hb i)).isUnit
  obtain ⟨q, r, hf, hq, hr⟩ := m.div hu f
  refine ⟨q, r, ?_, hq, hr⟩
  rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

end Math3.Solutions.A7

end
