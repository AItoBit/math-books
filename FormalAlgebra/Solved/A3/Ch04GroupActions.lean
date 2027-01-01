/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Math3.A3.Ch04GroupActions
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

section


namespace Math3.Exercises.A3

open Math3.A3
open scoped Pointwise

 

@[book "exr:act-order-p-cubed"]
def ActOrderPCubed : Prop :=
  ∀ (p : ℕ) (G : Type) [Group G], p.Prime → Nat.card G = p ^ 3 → ¬IsAbelian G →
    Nat.card (Subgroup.center G) = p

 


 

@[book "exr:act-smallest-prime-proof"]
def ActSmallestPrimeProof : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (p : ℕ), p.Prime → p ∣ Nat.card G →
    (∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) → H.index = p → H.Normal

 


 

@[book "exr:act-stabilizer-conjugate"]
def ActStabilizerConjugate : Prop :=
  ∀ (G X : Type) [Group G] [MulAction G X] (x : X) (g h : G),
    MulAction.stabilizer G (g • x) = (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom ∧
      MulAction.fixedBy X (h * g * h⁻¹) = h • MulAction.fixedBy X g

 


 

@[book "exr:act-commuting-probability"]
def ActCommutingProbability : Prop :=
  ∀ (G : Type) [Group G],
    Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1} = Nat.card (ConjClasses G) * Nat.card G

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:act-order-p-cubed"]
theorem actOrderPCubed : ActOrderPCubed := by
  intro p G _ hp hG hna
  have : Fact p.Prime := ⟨hp⟩
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero 3 hp.ne_zero)
  have hab_of_top : Subgroup.center G = ⊤ → IsAbelian G := fun h a b => by
    have ha : a ∈ Subgroup.center G := h ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.1 ha b).symm
  obtain ⟨k, hk3, hk⟩ :=
    (Nat.dvd_prime_pow hp).1 (hG ▸ (Subgroup.center G).card_subgroup_dvd_card)
  interval_cases k
  · have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1
      (by rw [hG]; exact Nat.one_lt_pow (by norm_num) hp.one_lt)
    have h1 := Finite.one_lt_card_iff_nontrivial.2 (IsPGroup.of_card hG).center_nontrivial
    rw [hk] at h1
    simp at h1
  · exact hk.trans (pow_one p)
  · have hq := (Subgroup.center G).card_eq_card_quotient_mul_card_subgroup
    rw [hG, hk] at hq
    have hq' : Nat.card (G ⧸ Subgroup.center G) = p := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2)
      rw [← hq]
      ring
    have := isCyclic_of_prime_card hq'
    have hc := isMulCommutative_of_isCyclic_quotient_center_self G
    exact (hna fun a b => hc.is_comm.comm a b).elim
  · exact absurd (hab_of_top (Subgroup.eq_top_of_card_eq _ (hk.trans hG.symm))) hna

 

@[book "exr:act-smallest-prime-proof"]
theorem actSmallestPrimeProof : ActSmallestPrimeProof :=
  fun _ _ H _ hp hdvd hmin hH => smallest_prime_index_normal H hp hdvd hmin hH

 

@[book "exr:act-stabilizer-conjugate"]
theorem actStabilizerConjugate : ActStabilizerConjugate := fun _ X _ _ x g h =>
  ⟨MulAction.stabilizer_smul_eq_stabilizer_map_conj g x, (MulAction.smul_fixedBy X g h).symm⟩

 

@[book "exr:act-commuting-probability"]
theorem actCommutingProbability : ActCommutingProbability := fun G _ =>
  card_comm_eq_card_conjClasses_mul_card G

end Math3.Solutions.A3

end
