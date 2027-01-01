/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Math3.A3.Ch08AbelianGroups
import Mathlib.GroupTheory.Nilpotent

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:fab-units-two"]
def FabUnitsTwo : Prop :=
  (∀ j : ℕ, (5 : ℤ) ^ (2 ^ j) ≡ 1 + 2 ^ (j + 2) [ZMOD 2 ^ (j + 3)]) ∧
    ∀ n : ℕ, orderOf (5 : ZMod (2 ^ (n + 2))) = 2 ^ n

 


 

@[book "exr:fab-subgroups-all-orders"]
def FabSubgroupsAllOrders : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (m : ℕ), m ∣ Nat.card G →
    ∃ H : Subgroup G, Nat.card H = m

 


 

@[book "exr:fab-exponent-element"]
def FabExponentElement : Prop :=
  ∀ (G : Type) [CommGroup G] (g h : G), (orderOf g).Coprime (orderOf h) →
    orderOf (g * h) = orderOf g * orderOf h

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:fab-units-two"]
theorem fabUnitsTwo : FabUnitsTwo := by
  refine ⟨fun j => ?_, ZMod.orderOf_five⟩
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := (4 : ℤ)) (v := (2 : ℤ))
    Nat.prime_two (by norm_num) (by norm_num) 1 j
  have h5 : (5 : ℤ) = 1 + 4 * 1 := by norm_num
  rw [h5, hy, Int.modEq_iff_dvd]
  exact ⟨-y, by push_cast; ring⟩

 

@[book "exr:fab-subgroups-all-orders"]
theorem fabSubgroupsAllOrders : FabSubgroupsAllOrders := by
  intro G _ _ m hm
  obtain ⟨H, hH, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hm
  exact ⟨H, hH⟩

 

@[book "exr:fab-exponent-element"]
theorem fabExponentElement : FabExponentElement :=
  fun _ _ g h hc => (Commute.all g h).orderOf_mul_eq_mul_orderOf_of_coprime hc

end Math3.Solutions.A3

end
