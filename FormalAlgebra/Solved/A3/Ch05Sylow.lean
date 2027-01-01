/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Math3.A3.Ch05Sylow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:syl-order-45"]
def SylOrder45 : Prop :=
  ∀ (G : Type) [Group G], Nat.card G = 45 → sylowNumber 3 G = 1 ∧ sylowNumber 5 G = 1

 


 

@[book "exr:syl-pq-examples"]
def SylPqExamples : Prop :=
  ∀ (G : Type) [Group G], Nat.card G = 15 ∨ Nat.card G = 33 ∨ Nat.card G = 35 → IsCyclic G

 


 

@[book "exr:syl-normalizer-overgroup"]
def SylNormalizerOvergroup : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) (H : Subgroup G),
    Subgroup.normalizer ((P : Subgroup G) : Set G) ≤ H → Subgroup.normalizer (H : Set G) = H

 


 

@[book "exr:syl-p-subgroup-normalizer"]
def SylPSubgroupNormalizer : Prop :=
  ∀ (G : Type) [Group G] (p : ℕ) (P : Sylow p G) (Q : Subgroup G), IsPGroup p Q →
    Q ≤ Subgroup.normalizer ((P : Subgroup G) : Set G) → Q ≤ P

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:syl-order-45"]
theorem sylOrder45 : SylOrder45 := by
  intro G _ hG
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 5 G))
  obtain ⟨_, hP2, hP3⟩ := sylow_third (k := 2) (m := 5) (hG.trans (by norm_num)) (by norm_num) P
  obtain ⟨_, hQ2, hQ3⟩ := sylow_third (k := 1) (m := 3 ^ 2) (hG.trans (by norm_num)) (by norm_num) Q
  constructor
  · rcases (Nat.dvd_prime (by norm_num)).mp hP2 with h | h
    · exact h
    · rw [h] at hP3
      exact absurd hP3 (by decide)
  · obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hQ2
    rw [h] at hQ3 ⊢
    interval_cases i
    · rfl
    · exact absurd hQ3 (by decide)
    · exact absurd hQ3 (by decide)

 

@[book "exr:syl-pq-examples"]
theorem sylPqExamples : SylPqExamples := by
  intro G _ hG
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rcases hG with h | h | h
  · exact order_pq_cyclic (p := 3) (q := 5) (by norm_num) (by norm_num) (h.trans (by norm_num))
  · exact order_pq_cyclic (p := 3) (q := 11) (by norm_num) (by norm_num) (h.trans (by norm_num))
  · exact order_pq_cyclic (p := 5) (q := 7) (by norm_num) (by norm_num) (h.trans (by norm_num))

 

@[book "exr:syl-normalizer-overgroup"]
theorem sylNormalizerOvergroup : SylNormalizerOvergroup := by
  intro G _ _ p _ P H hH
  have hHK : H ≤ Subgroup.normalizer (H : Set G) := Subgroup.le_normalizer
  have hPH : (P : Subgroup G) ≤ H := Subgroup.le_normalizer.trans hH
  have hPK : (P : Subgroup G) ≤ Subgroup.normalizer (H : Set G) := hPH.trans hHK
  have hQ : ((P.subtype hPK : Sylow p _) : Subgroup _) ≤
      H.subgroupOf (Subgroup.normalizer (H : Set G)) := fun x hx => hPH hx
  have h : Subgroup.normalizer
      (((P : Subgroup G).subgroupOf (Subgroup.normalizer (H : Set G)) : Subgroup _) : Set _) ⊔
        H.subgroupOf (Subgroup.normalizer (H : Set G)) = ⊤ :=
    Sylow.normalizer_sup_eq_top' (P.subtype hPK) hQ
  have hle : (Subgroup.normalizer ((P : Subgroup G) : Set G)).subgroupOf
      (Subgroup.normalizer (H : Set G)) ≤ H.subgroupOf (Subgroup.normalizer (H : Set G)) :=
    fun x hx => hH hx
  rw [← Subgroup.subgroupOf_normalizer_eq hPK, sup_eq_right.mpr hle] at h
  exact le_antisymm (Subgroup.subgroupOf_eq_top.mp h) hHK

 

@[book "exr:syl-p-subgroup-normalizer"]
theorem sylPSubgroupNormalizer : SylPSubgroupNormalizer := by
  intro G _ p P Q hQ hle
  have h : Q ⊓ Subgroup.normalizer ((P : Subgroup G) : Set G) = Q ⊓ P :=
    hQ.inf_normalizer_sylow P
  rw [inf_eq_left.mpr hle] at h
  exact h.le.trans inf_le_right

end Math3.Solutions.A3

end
