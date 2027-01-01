import Mathlib.GroupTheory.Sylow

/-!
# Finite groups and Sylow subgroups

A selective study edition for Duc-Tam Nguyen, *Math 3.0*, A15,
*Finite Group Theory*, version 0.1.93 (2026). Source and adaptation are
licensed CC BY-NC-SA 4.0. The prose and exercises are newly written.
-/
namespace AItoBit.FiniteGroupsStudy2026

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

/-!
## 1. Sylow subgroups and divisibility

A Sylow subgroup collects the full power of a prime dividing the
order of a finite group. Its index is therefore coprime to its order.
These facts can be used to rule out candidate subgroup sizes.
-/
theorem sylowIsPGroup (P : Sylow p G) : IsPGroup p P := P.isPGroup

theorem fullPrimePower [Finite G] (P : Sylow p G) {n : ℕ}
    (h : p^n ∣ Nat.card G) : p^n ∣ Nat.card P :=
  P.pow_dvd_card_of_pow_dvd_card h

theorem orderFormula [Finite G] (P : Sylow p G) :
    Nat.card P = p ^ (Nat.factorization (Nat.card G) p) :=
  P.card_eq_multiplicity

theorem orderCoprimeIndex [Finite G] (P : Sylow p G) :
    (Nat.card P).Coprime P.index := P.card_coprime_index

/-! Exercise. If the prime divides the group order, a Sylow subgroup
cannot be the trivial subgroup. -/
theorem exerciseNontrivial [Finite G] (P : Sylow p G)
    (h : p ∣ Nat.card G) : (P : Subgroup G) ≠ ⊥ :=
  P.ne_bot_of_dvd_card h

/-!
## 2. Counting conjugates

Conjugation permutes the Sylow subgroups. The number of these
subgroups is the index of the normalizer of any one of them.
The congruence modulo p is a second restriction on that number.
-/
variable [Finite (Sylow p G)]

theorem countByNormalizer (P : Sylow p G) :
    Nat.card (Sylow p G) = (Subgroup.normalizer (P : Set G)).index :=
  P.card_eq_index_normalizer

theorem countDividesIndex (P : Sylow p G) :
    Nat.card (Sylow p G) ∣ P.index := P.card_dvd_index

theorem countCongruence : Nat.card (Sylow p G) ≡ 1 [MOD p] :=
  card_sylow_modEq_one p G

theorem countNotDivisible : ¬ p ∣ Nat.card (Sylow p G) :=
  not_dvd_card_sylow p G

theorem uniqueIsNormal [Subsingleton (Sylow p G)] (P : Sylow p G) :
    (P : Subgroup G).Normal := P.normal_of_subsingleton

/-! Exercise. A normal Sylow subgroup is characteristic, so every
automorphism preserves it. -/
theorem exerciseCharacteristic (P : Sylow p G) (h : (P : Subgroup G).Normal) :
    (P : Subgroup G).Characteristic := P.characteristic_of_normal h

end AItoBit.FiniteGroupsStudy2026
