/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Math3.A3.Ch07Products

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:sdp-orders"]
def SdpOrders : Prop :=
  ¬IsAddCyclic (ZMod 2 × ZMod 4) ∧ IsAddCyclic (ZMod 4 × ZMod 9)

 


 

@[book "exr:sdp-normal-sylow"]
def SdpNormalSylow : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q →
    ∀ (P : Sylow p G), (P : Subgroup G).Normal → ∀ b : ℕ, (P : Subgroup G).index = q ^ b →
      ∀ Q : Sylow q G, Subgroup.IsComplement' (P : Subgroup G) Q

 


 

@[book "exr:sdp-coprime-split"]
def SdpCoprimeSplit : Prop :=
  ∀ (G : Type) [CommGroup G] [Finite G] (m n : ℕ), m.Coprime n → Nat.card G = m * n →
    (∀ g : G, g ^ m = 1 → g ^ n = 1 → g = 1) ∧
      ∀ g : G, ∃ h k : G, h ^ m = 1 ∧ k ^ n = 1 ∧ g = h * k

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:sdp-orders"]
theorem sdpOrders : SdpOrders :=
  ⟨fun h => absurd ((zmod_prod_isAddCyclic_iff 2 4).1.mp h) (by decide),
    (zmod_prod_isAddCyclic_iff 4 9).1.mpr (by decide)⟩

 

@[book "exr:sdp-normal-sylow"]
theorem sdpNormalSylow : SdpNormalSylow := by
  intro G _ _ p q hp hq hpq P _ b hb Q
  have hG : Nat.card G = q ^ b * Nat.card P := by
    rw [← hb, mul_comm]
    exact (Subgroup.card_mul_index (P : Subgroup G)).symm
  have hqP : ¬q ∣ Nat.card P := by
    rw [Sylow.card_eq_multiplicity]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp
      (hq.out.dvd_of_dvd_pow h)).symm
  have hQ : Nat.card Q = q ^ b := by
    rw [Sylow.card_eq_multiplicity, factorization_eq_of_eq_pow_mul hq.out hG hqP]
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
  · rw [hQ, hG, mul_comm]
  · exact IsPGroup.disjoint_of_ne p q hpq _ _ P.isPGroup Q.isPGroup

 

@[book "exr:sdp-coprime-split"]
theorem sdpCoprimeSplit : SdpCoprimeSplit := by
  intro G _ _ m n hmn hcard
  have hb := Nat.gcd_eq_gcd_ab m n
  rw [Nat.Coprime.gcd_eq_one hmn, Nat.cast_one] at hb
  have hsplit : ∀ g : G, g = g ^ ((m : ℤ) * m.gcdA n) * g ^ ((n : ℤ) * m.gcdB n) := by
    intro g
    rw [← zpow_add, ← hb, zpow_one]
  have hmn1 : ∀ g : G, g ^ (m * n) = 1 := fun g => hcard ▸ pow_card_eq_one'
  refine ⟨fun g h1 h2 => ?_, fun g => ⟨g ^ ((n : ℤ) * m.gcdB n), g ^ ((m : ℤ) * m.gcdA n),
    ?_, ?_, ?_⟩⟩
  · rw [hsplit g, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h1, h2, one_zpow, one_zpow,
      mul_one]
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, ← mul_assoc, mul_comm (m : ℤ), ← Nat.cast_mul,
      mul_comm n, zpow_mul, zpow_natCast, hmn1, one_zpow]
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, ← mul_assoc, ← Nat.cast_mul, mul_comm n,
      zpow_mul, zpow_natCast, hmn1, one_zpow]
  · rw [mul_comm]
    exact hsplit g

end Math3.Solutions.A3

end
