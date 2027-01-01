import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Sylow

/-!
# Finite groups and Sylow subgroups

A selective study edition for Duc-Tam Nguyen, *Math 3.0*, A15,
*Finite Group Theory*, version 0.1.93 (2026). Source and adaptation are
licensed CC BY-NC-SA 4.0. The prose and exercises are newly written.
-/
open scoped Pointwise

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


/-!
## 3. Blocks and primitive actions

A block is a subset whose translates either coincide or are disjoint.
For a transitive action, it is enough to test blocks containing a
chosen point when checking primitivity.
-/

theorem blockCriterion {X : Type*} [MulAction G X] (B : Set X) :
    MulAction.IsBlock G B ↔
      ∀ g h : G, g • B = h • B ∨ Disjoint (g • B) (h • B) :=
  MulAction.isBlock_iff_smul_eq_smul_or_disjoint

theorem primitiveAtPoint {X : Type*} [MulAction G X]
    [MulAction.IsPretransitive G X] (x : X)
    (h : ∀ {B : Set X}, x ∈ B → MulAction.IsBlock G B →
      MulAction.IsTrivialBlock B) : MulAction.IsPreprimitive G X :=
  MulAction.IsPreprimitive.of_isTrivialBlock_base x h

theorem singletonTrivial {X : Type*} {B : Set X}
    (h : B.Subsingleton) : MulAction.IsTrivialBlock B :=
  Or.inl h

/-!
## 4. Fixed points of p-group actions

When a finite p-group acts on a finite set, the number of fixed
points is congruent to the size of the set modulo p. A known fixed
point and divisibility by p force a second fixed point. Applying
this principle to conjugation gives a nontrivial center.
-/

theorem pGroupFixedCount (hG : IsPGroup p G) (X : Type*)
    [Finite X] [MulAction G X] :
    Nat.card X ≡ Nat.card (MulAction.fixedPoints G X) [MOD p] :=
  hG.card_modEq_card_fixedPoints X

theorem pGroupAnotherFixedPoint (hG : IsPGroup p G) (X : Type*)
    [Finite X] [MulAction G X] (hp : p ∣ Nat.card X)
    {x : X} (hx : x ∈ MulAction.fixedPoints G X) :
    ∃ y, y ∈ MulAction.fixedPoints G X ∧ x ≠ y :=
  hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point X hp hx

theorem pGroupCenter [Nontrivial G] [Finite G] (hG : IsPGroup p G) :
    Nontrivial (Subgroup.center G) :=
  hG.center_nontrivial

/-!
## 5. Complements of normal Hall subgroups

A normal subgroup of finite order coprime to its index admits a
complement. The two versions below describe the same factorization
with the order of the subgroups reversed.
-/

theorem normalHallRightComplement {N : Subgroup G} [N.Normal]
    (hN : (Nat.card N).Coprime N.index) :
    ∃ H : Subgroup G, Subgroup.IsComplement' N H :=
  Subgroup.exists_right_complement'_of_coprime hN

theorem normalHallLeftComplement {N : Subgroup G} [N.Normal]
    (hN : (Nat.card N).Coprime N.index) :
    ∃ H : Subgroup G, Subgroup.IsComplement' H N :=
  Subgroup.exists_left_complement'_of_coprime hN


/-!
## 6. Burnside's normal complement criterion

The transfer homomorphism sends the ambient group to a Sylow
subgroup when its normalizer centralizes it. Its kernel supplies
the complementary subgroup.
-/

theorem burnsideTransfer [Finite G] [Finite (Sylow p G)]
    (P : Sylow p G) [P.FiniteIndex]
    (hP : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G)) :
    Subgroup.IsComplement' (MonoidHom.transferSylow P hP).ker (P : Subgroup G) :=
  MonoidHom.ker_transferSylow_isComplement' P hP

end AItoBit.FiniteGroupsStudy2026
