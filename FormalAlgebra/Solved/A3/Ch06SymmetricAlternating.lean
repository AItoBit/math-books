/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.GroupTheory.Perm.Fin
import Math3.A3.Ch06SymmetricAlternating
import Mathlib.GroupTheory.Perm.Closure

section


namespace Math3.Exercises.A3

open Equiv Equiv.Perm Math3.A3

 

@[book "exr:alt-sign-cycle-type"]
def AltOddOrderEven : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (σ : Perm α), Odd (orderOf σ) → sign σ = 1

 


 

@[book "exr:alt-two-generators"]
def AltTwoGenerators : Prop :=
  ∀ n : ℕ, Subgroup.closure ({finRotate (n + 2), swap 0 1} : Set (Perm (Fin (n + 2)))) = ⊤

 


 

@[book "exr:alt-inverse-conjugate"]
def AltInverseConjugate : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (σ : Perm α), IsConj σ σ⁻¹

 


 

@[book "exr:alt-commutator-sn"]
def AltCommutatorSn : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], 5 ≤ Nat.card α →
    commutator (Perm α) = altGroup α ∧ ⁅altGroup α, altGroup α⁆ = altGroup α

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Equiv Equiv.Perm Math3.A3 Math3.Exercises.A3

 

@[book "exr:alt-sign-cycle-type"]
theorem altOddOrderEven : AltOddOrderEven := by
  intro α _ _ σ h
  have h1 : sign σ ^ orderOf σ = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (sign σ) with h2 | h2
  · exact h2
  · rw [h2, h.neg_one_pow] at h1
    exact absurd h1 (by decide)

 

@[book "exr:alt-two-generators"]
theorem altTwoGenerators : AltTwoGenerators := by
  intro n
  have h := closure_cycle_adjacent_swap (isCycle_finRotate (n := n)) support_finRotate 0
  have h0 : finRotate (n + 2) 0 = 1 := finRotate_apply_zero
  rwa [h0] at h

 

@[book "exr:alt-inverse-conjugate"]
theorem altInverseConjugate : AltInverseConjugate := by
  intro α _ _ σ
  exact isConj_iff_cycleType_eq.mpr (cycleType_inv σ).symm

 
@[book "exr:alt-commutator-sn"]
theorem altCommutatorSn : AltCommutatorSn := by
  intro α _ _ h5
  exact ⟨alternatingGroup.commutator_perm_eq h5, commutator_alternatingGroup_eq_self h5⟩

end Math3.Solutions.A3

end
