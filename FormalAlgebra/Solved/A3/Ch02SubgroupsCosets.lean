/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Math3.A3.Ch02SubgroupsCosets
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.IntegralDomain

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:cos-union"]
def CosUnion : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G), IsSubgroup ((H : Set G) ∪ K) ↔ H ≤ K ∨ K ≤ H

 


 

@[book "exr:cos-finite-order-test"]
def CosFiniteOrderTest : Prop :=
  (∀ (G : Type) [Group G] (H : Set G), H.Nonempty → (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) →
      (∀ a ∈ H, IsOfFinOrder a) → IsSubgroup H) ∧
    (∀ a b : ℤ, 0 < a → 0 < b → 0 < a + b) ∧
    (¬∃ K : AddSubgroup ℤ, (K : Set ℤ) = {n : ℤ | 0 < n}) ∧ ¬IsOfFinAddOrder (1 : ℤ)

 


 

@[book "exr:cos-even-order"]
def CosEvenOrder : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) → ∃ g : G, orderOf g = 2

 


 

@[book "exr:cos-wilson"]
def CosWilson : Prop :=
  ∀ p : ℕ, p.Prime → (∀ x : (ZMod p)ˣ, x⁻¹ = x ↔ x = 1 ∨ x = -1) ∧
    ((p - 1).factorial : ZMod p) = -1

 


 

@[book "exr:cos-finite-field-cyclic"]
def CosFiniteFieldCyclic : Prop :=
  ∀ (F : Type) [Field F] (G : Subgroup Fˣ), Finite G → IsCyclic G

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:cos-union"]
theorem cosUnion : CosUnion := by
  intro G _ H K
  constructor
  · rintro ⟨-, hmul, -⟩
    by_contra hne
    rw [not_or] at hne
    obtain ⟨h, hH, hK⟩ := IsConcreteLE.not_le_iff_exists.1 hne.1
    obtain ⟨k, kK, kH⟩ := IsConcreteLE.not_le_iff_exists.1 hne.2
    rcases hmul h (Set.mem_union_left _ hH) k (Set.mem_union_right _ kK) with hk | hk
    · exact kH (by simpa using H.mul_mem (H.inv_mem hH) hk)
    · exact hK (by simpa using K.mul_mem hk (K.inv_mem kK))
  · rintro (h | h)
    · rw [Set.union_eq_right.2 (SetLike.coe_subset_coe.2 h)]
      exact (isSubgroup_iff _).2 ⟨K, rfl⟩
    · rw [Set.union_eq_left.2 (SetLike.coe_subset_coe.2 h)]
      exact (isSubgroup_iff _).2 ⟨H, rfl⟩

 

@[book "exr:cos-finite-order-test"]
theorem cosFiniteOrderTest : CosFiniteOrderTest := by
  refine ⟨?_, fun a b ha hb => add_pos ha hb, ?_,
    not_isOfFinAddOrder_of_isAddTorsionFree one_ne_zero⟩
  · intro G _ H hne hmul hfin
    have hinv : ∀ a ∈ H, a⁻¹ ∈ H := by
      intro a ha
      have hm := (hfin a ha).orderOf_pos
      have he : a⁻¹ = a ^ (2 * orderOf a - 2 + 1) := by
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [← pow_succ, show 2 * orderOf a - 2 + 1 + 1 = orderOf a * 2 by omega, pow_mul,
          pow_orderOf_eq_one, one_pow]
      rw [he]
      exact pow_succ_mem_of_mul_closed hmul ha _
    obtain ⟨x, hx⟩ := hne
    have h1 : (1 : G) ∈ H := by simpa using hmul x hx _ (hinv x hx)
    exact ⟨h1, hmul, hinv⟩
  · rintro ⟨K, hK⟩
    have h1 : (1 : ℤ) ∈ (K : Set ℤ) := by
      rw [hK]
      exact Int.one_pos
    have h2 : (-1 : ℤ) ∈ (K : Set ℤ) := K.neg_mem h1
    rw [hK] at h2
    have h3 : (0 : ℤ) < -1 := h2
    omega

 
@[book "exr:cos-even-order"]
theorem cosEvenOrder : CosEvenOrder := by
  intro G _ _ h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.1 h)

 

@[book "exr:cos-wilson"]
theorem cosWilson : CosWilson := by
  intro p hp
  have := Fact.mk hp
  refine ⟨fun x => ?_, ZMod.wilsons_lemma (p := p)⟩
  rw [inv_eq_iff_mul_eq_one, Units.ext_iff, Units.ext_iff, Units.ext_iff, Units.val_mul,
    Units.val_neg, Units.val_one]
  exact mul_self_eq_one_iff

 

@[book "exr:cos-finite-field-cyclic"]
theorem cosFiniteFieldCyclic : CosFiniteFieldCyclic := by
  intro F _ G _
  infer_instance

end Math3.Solutions.A3

end
