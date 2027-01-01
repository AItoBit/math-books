import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Sylow

/-!
# Finite Groups through Actions

An English study book in the AItoBit Mathematics Series, 2026 edition.

This book develops selected results from Duc-Tam Nguyen's Math 3.0, A15, Finite Group Theory, version 0.1.93. The source text and adaptation are distributed under CC BY-NC-SA 4.0. The Lean statements use Mathlib. The explanations and exercises in this edition are newly written.

The chapters assume elementary group theory, including subgroup indices and conjugation. Each displayed Lean declaration is checked by the project build. This book covers selected topics from the source volume.
-/
open scoped Pointwise

namespace AItoBit.FiniteGroupsBook2026

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

/-!
## 1. Sylow subgroups and divisibility

Write the order of a finite group as p^a m, where p does not divide m. A Sylow p-subgroup has order p^a. Every power of p dividing the group order therefore divides the subgroup order. Its index is m, so the order and index are coprime.

The first declaration identifies a Sylow subgroup as a p-group. The next three express divisibility, the order formula and coprimality using Mathlib's Sylow interface. Factorization records the exponent of p in the group order.

Exercise. Show that a Sylow p-subgroup is nontrivial when p divides the order of the group. The order condition rules out the bottom subgroup.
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

example [Finite G] (P : Sylow p G) (h : p ∣ Nat.card G) :
    (P : Subgroup G) ≠ ⊥ := exerciseNontrivial P h

/-!
## 2. Counting conjugates

The group acts by conjugation on its Sylow p-subgroups. The stabilizer of P is the normalizer of P. Orbit-stabilizer explains why the number of Sylow subgroups equals the index of the normalizer.

The Sylow congruence says that this number is one modulo p. For example, a group of order 12 has either one or four Sylow 3-subgroups, since the number divides 4 and is one modulo 3. The congruence alone does not determine which case occurs.

A unique Sylow subgroup is normal because conjugation cannot move it to a different Sylow subgroup. A normal Sylow subgroup is characteristic because automorphisms preserve the Sylow property.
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


example : ¬ p ∣ Nat.card (Sylow p G) := countNotDivisible

/-!
## 3. Blocks and primitive actions

Let G act on X. A nonempty subset B is a block when each translate of B either equals B or is disjoint from it. The two-translate criterion compares gB and hB. Applying h inverse reduces the comparison to the defining condition.

A trivial block is a subsingleton or the whole set. In a transitive action, to prove primitivity it suffices to check blocks containing one chosen point. Translate any nonempty block to contain that point, then translate back.

Exercise. Show that a subsingleton is a trivial block. This follows directly from the first alternative in the definition.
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

example {X : Type*} {B : Set X} (h : B.Subsingleton) :
    MulAction.IsTrivialBlock B := singletonTrivial h

/-!
## 4. Fixed points of p-group actions

For a finite set acted on by a p-group, each orbit has size a power of p. Orbits of size one contribute fixed points. Every other orbit contributes a multiple of p, so the size of the set and the number of fixed points agree modulo p.

If p divides the size of the set and one fixed point is known, the fixed-point count is a positive multiple of p. There must be another fixed point. Applied to conjugation on a nontrivial finite p-group, fixed points are precisely the elements of its center.

Exercise. Deduce that the center of a nontrivial finite p-group is nontrivial. The final declaration packages the fixed-point argument from Mathlib.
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

example [Nontrivial G] [Finite G] (hG : IsPGroup p G) :
    Nontrivial (Subgroup.center G) := pGroupCenter hG

/-!
## 5. Complements of normal Hall subgroups

Two subgroups are complementary when every group element can be written uniquely as a product of an element from the first subgroup and an element from the second. For a normal subgroup N of order coprime to its index, the Schur-Zassenhaus theorem supplies a complement.

The two declarations express the existence result with the factors in either order. The order matters for the product notation. Normality makes the corresponding product sets agree.

Exercise. Given the coprimality hypothesis, obtain a complement with N as the second factor. Use the left-complement existence statement below.
-/

theorem normalHallRightComplement {N : Subgroup G} [N.Normal]
    (hN : (Nat.card N).Coprime N.index) :
    ∃ H : Subgroup G, Subgroup.IsComplement' N H :=
  Subgroup.exists_right_complement'_of_coprime hN

theorem normalHallLeftComplement {N : Subgroup G} [N.Normal]
    (hN : (Nat.card N).Coprime N.index) :
    ∃ H : Subgroup G, Subgroup.IsComplement' H N :=
  Subgroup.exists_left_complement'_of_coprime hN


example {N : Subgroup G} [N.Normal]
    (hN : (Nat.card N).Coprime N.index) :
    ∃ H : Subgroup G, Subgroup.IsComplement' H N :=
  normalHallLeftComplement hN

/-!
## 6. Burnside's normal complement criterion

Let P be a Sylow p-subgroup of a finite group. Suppose every element of its normalizer centralizes P. Burnside's transfer argument gives a homomorphism to P whose kernel is complementary to P.

The final declaration states the kernel conclusion using Mathlib's transfer homomorphism. The normalizer hypothesis is essential to this construction. The result uses the library's transfer theorem, whose proof is imported with the Lean source.

Exercise. Under the same hypothesis, exhibit a complementary subgroup. Choose the kernel of transfer and apply the preceding theorem.
-/

theorem burnsideTransfer [Finite G] [Finite (Sylow p G)]
    (P : Sylow p G) [P.FiniteIndex]
    (hP : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G)) :
    Subgroup.IsComplement' (MonoidHom.transferSylow P hP).ker (P : Subgroup G) :=
  MonoidHom.ker_transferSylow_isComplement' P hP

example [Finite G] [Finite (Sylow p G)] (P : Sylow p G) [P.FiniteIndex]
    (hP : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G)) :
    ∃ H : Subgroup G, Subgroup.IsComplement' H (P : Subgroup G) :=
  ⟨(MonoidHom.transferSylow P hP).ker, burnsideTransfer P hP⟩

end AItoBit.FiniteGroupsBook2026
