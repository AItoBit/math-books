import FormalAlgebra.Solved.A3

/-!
# A3 — worked exercises

Selected worked exercises from the Math 3.0 formal corpus by Duc-Tam Nguyen and contributors. The statements and proofs are distributed under Apache 2.0. Unfinished exercise stubs have been removed from this edition. The remaining textbook exercises still require review.
-/

/-!
## Ch01Symmetries

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch01Symmetries.lean)

```
import Math3.A3.Ch01Symmetries
import Mathlib.Tactic.Ring

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:grp-order-of-power"]
def GrpOrderOfPower : Prop :=
  ∀ (G : Type) [Group G], (∀ g : G, orderOf g = 18 →
      orderOf (g ^ 4) = 9 ∧ orderOf (g ^ 6) = 3 ∧ orderOf (g ^ 9) = 2 ∧ orderOf (g ^ 10) = 9) ∧
    (∀ g : G, orderOf g⁻¹ = orderOf g) ∧ ∀ g h : G, orderOf (h * g * h⁻¹) = orderOf g

 


 

@[book "exr:grp-exponent-two"]
def GrpExponentTwo : Prop :=
  (∀ (G : Type) [Group G], (∀ g : G, g ^ 2 = 1) → IsAbelian G) ∧
    Nat.card KleinFour = 4 ∧ ∀ g : KleinFour, g ^ 2 = 1

 


 

@[book "exr:grp-square-of-product"]
def GrpSquareOfProduct : Prop :=
  ∀ (G : Type) [Group G], IsAbelian G ↔ ∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2

 


 

@[book "exr:grp-dihedral-reflections"]
def GrpDihedralReflections : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ k : ZMod n, orderOf (DihedralGroup.r k * DihedralGroup.sr 0 : Dihedral n) = 2) ∧
      ∀ a b : ZMod n, (DihedralGroup.r a * DihedralGroup.sr 0) *
        (DihedralGroup.r b * DihedralGroup.sr 0) = (DihedralGroup.r (a - b) : Dihedral n)

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:grp-order-of-power"]
theorem grpOrderOfPower : GrpOrderOfPower := by
  intro G _
  refine ⟨fun g hg => ?_, orderOf_inv, fun g h => MulEquiv.orderOf_eq (MulAut.conj h) g⟩
  have hfin : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [(order_of_power hfin _).1, hg] <;> decide

 

@[book "exr:grp-exponent-two"]
theorem grpExponentTwo : GrpExponentTwo := by
  have := isKleinFour_kleinFour
  refine ⟨fun G _ h a b => ?_, IsKleinFour.card_four, fun g => ?_⟩
  · have hinv : ∀ x : G, x⁻¹ = x := fun x =>
      inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h x)
    calc a * b = (a * b)⁻¹ := (hinv _).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv, hinv]
  · rw [sq]
    calc g * g = g * g⁻¹ := by rw [IsKleinFour.inv_eq_self]
      _ = 1 := mul_inv_cancel g

 

@[book "exr:grp-square-of-product"]
theorem grpSquareOfProduct : GrpSquareOfProduct := by
  intro G _
  constructor
  · intro h a b
    rw [sq, sq, sq]
    calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
      _ = a * (a * b) * b := by rw [h b a]
      _ = a * a * (b * b) := by simp only [mul_assoc]
  · intro h a b
    have h1 := h a b
    rw [sq, sq, sq] at h1
    have h2 : a * (b * a * b) = a * (a * b * b) := by simpa only [mul_assoc] using h1
    exact (mul_right_cancel (mul_left_cancel h2)).symm

 

@[book "exr:grp-dihedral-reflections"]
theorem grpDihedralReflections : GrpDihedralReflections := by
  intro n _
  refine ⟨fun k => ?_, fun a b => ?_⟩
  · rw [DihedralGroup.r_mul_sr]
    exact DihedralGroup.orderOf_sr _
  · rw [DihedralGroup.r_mul_sr, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_sr]
    congr 1
    ring

end Math3.Solutions.A3

end
```
-/

/-!
## Ch02SubgroupsCosets

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch02SubgroupsCosets.lean)

```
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
```
-/

/-!
## Ch03HomomorphismsQuotients

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch03HomomorphismsQuotients.lean)

```
import Math3.A3.Ch03HomomorphismsQuotients
import Mathlib.GroupTheory.SpecificGroups.Cyclic

section


namespace Math3.Exercises.A3

open Math3.A3
open scoped Pointwise

 

@[book "exr:hom-center-cyclic-quotient"]
def HomCenterCyclicQuotient : Prop :=
  (∀ (G : Type) [Group G], IsCyclic (G ⧸ Subgroup.center G) → IsAbelian G) ∧
    ∀ (G : Type) [Group G], Nat.card G = 8 → Nat.card (Subgroup.center G) ≠ 4

 


 

@[book "exr:hom-inner-center"]
def HomInnerCenter : Prop :=
  ∀ (G : Type) [Group G],
    Nonempty (G ⧸ Subgroup.center G ≃* (MulAut.conj : G →* MulAut G).range)

 


 

@[book "exr:hom-second-proof"]
def HomSecondProof : Prop :=
  ∀ (G : Type) [Group G] (H N : Subgroup G) [N.Normal],
    ((H ⊔ N : Subgroup G) : Set G) = (H : Set G) * N ∧
      Nonempty ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N) ≃* H ⧸ N.subgroupOf H)

 


 

@[book "exr:hom-aut-cyclic-proof"]
def HomAutCyclicProof : Prop :=
  ∀ n : ℕ, ∃ e : UnitsMod n ≃* MulAut (Multiplicative (ZMod n)),
    ∀ (k : UnitsMod n) (x : ZMod n),
      e k (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((k : ZMod n) * x)

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:hom-center-cyclic-quotient"]
theorem homCenterCyclicQuotient : HomCenterCyclicQuotient := by
  have h1 : ∀ (G : Type) [Group G], IsCyclic (G ⧸ Subgroup.center G) → IsAbelian G :=
    fun G _ _ a b => (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm a b
  refine ⟨h1, fun G _ h8 h4 => ?_⟩
  have hq : Nat.card (G ⧸ Subgroup.center G) = 2 := by
    have := (Subgroup.center G).card_eq_card_quotient_mul_card_subgroup
    rw [h8, h4] at this
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hab := h1 G (isCyclic_of_prime_card hq)
  have htop : Subgroup.center G = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [Subgroup.mem_center_iff]
    exact fun g => hab g z
  rw [htop, Subgroup.card_top, h8] at h4
  omega

 

@[book "exr:hom-inner-center"]
theorem homInnerCenter : HomInnerCenter := by
  intro G _
  have hker : (MulAut.conj : G →* MulAut G).ker = Subgroup.center G := by
    ext z
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff, DFunLike.ext_iff]
    refine forall_congr' fun g => ?_
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivRange MulAut.conj)⟩

 

@[book "exr:hom-second-proof"]
theorem homSecondProof : HomSecondProof := fun _ _ H N _ =>
  ⟨(second_isomorphism H N).1, (second_isomorphism H N).2.2.2⟩

 
@[book "exr:hom-aut-cyclic-proof"]
theorem homAutCyclicProof : HomAutCyclicProof :=
  aut_cyclic

end Math3.Solutions.A3

end
```
-/

/-!
## Ch04GroupActions

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch04GroupActions.lean)

```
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
```
-/

/-!
## Ch05Sylow

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch05Sylow.lean)

```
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
```
-/

/-!
## Ch06SymmetricAlternating

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch06SymmetricAlternating.lean)

```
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
```
-/

/-!
## Ch07Products

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch07Products.lean)

```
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
```
-/

/-!
## Ch08AbelianGroups

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch08AbelianGroups.lean)

```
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
```
-/

/-!
## Ch09CompositionSeries

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch09CompositionSeries.lean)

```
import Math3.A3.Ch09CompositionSeries

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:jh-subgroup-series"]
def JhSubgroupSeries : Prop :=
  ∀ (G : Type) [Group G] (s : SubnormalSeries G) (H : Subgroup G) (i : ℕ),
    ((H ⊓ s.term (i + 1)).subgroupOf (H ⊓ s.term i)).Normal

 


 

@[book "exr:jh-p-group-orders"]
def JhPGroupOrders : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p n : ℕ) [Fact p.Prime], Nat.card G = p ^ n →
    ∀ k ≤ n, ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ k

 


 

@[book "exr:jh-two-maximal"]
def JhTwoMaximal : Prop :=
  ∀ (G : Type) [Group G] (M N : Subgroup G) [M.Normal] [N.Normal], M ≠ N →
    IsMaximalNormal M → IsMaximalNormal N → Nonempty (G ⧸ M ≃* N ⧸ M.subgroupOf N)

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:jh-subgroup-series"]
theorem jhSubgroupSeries : JhSubgroupSeries := by
  intro G _ s H i
  constructor
  intro x hx g
  rw [Subgroup.mem_subgroupOf] at hx
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  obtain ⟨hxH, hxs⟩ := Subgroup.mem_inf.mp hx
  obtain ⟨hgH, hgs⟩ := Subgroup.mem_inf.mp g.2
  have hxi : (x : G) ∈ s.term i := (Subgroup.mem_inf.mp x.2).2
  have hn := (s.normal i).conj_mem ⟨x, hxi⟩ (Subgroup.mem_subgroupOf.mpr hxs) ⟨g, hgs⟩
  rw [Subgroup.mem_subgroupOf] at hn
  exact Subgroup.mem_inf.mpr ⟨H.mul_mem (H.mul_mem hgH hxH) (H.inv_mem hgH), by simpa using hn⟩

 

@[book "exr:jh-p-group-orders"]
theorem jhPGroupOrders : JhPGroupOrders := by
  intro G _ _ p n _ h k hk
  obtain ⟨s, -, -, -, hsn, hsc⟩ := p_group_series h
  refine ⟨s (n - k), hsn _, ?_⟩
  rw [hsc _ (Nat.sub_le n k), Nat.sub_sub_self hk]

 

@[book "exr:jh-two-maximal"]
theorem jhTwoMaximal : JhTwoMaximal := by
  intro G _ M N _ _ hMN hM hN
  have hsup : N ⊔ M = ⊤ := by
    rcases hM.2 (N ⊔ M) inferInstance le_sup_right with h | h
    · exfalso
      have hNM : N ≤ M := le_sup_left.trans h.le
      rcases hN.2 M inferInstance hNM with h' | h'
      · exact hMN h'
      · exact hM.1 h'
    · exact h
  let f : N →* G ⧸ M := (QuotientGroup.mk' M).comp N.subtype
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ N ⊔ M := by
      rw [hsup]
      exact Subgroup.mem_top g
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    refine ⟨⟨y, hy⟩, ?_⟩
    change ((y : G) : G ⧸ M) = ((y * z : G) : G ⧸ M)
    rw [QuotientGroup.eq]
    simpa using hz
  have hker : f.ker = M.subgroupOf N := by
    ext x
    simp [f, Subgroup.mem_subgroupOf]
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective (φ := f) hf)).symm⟩

end Math3.Solutions.A3

end
```
-/

/-!
## Ch10SolvableNilpotent

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch10SolvableNilpotent.lean)

```
import Math3.A3.Ch10SolvableNilpotent

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:solv-abelian-class"]
def SolvAbelianClass : Prop :=
  ∀ (G : Type) [Group G] [Group.IsNilpotent G],
    (Group.nilpotencyClass G ≤ 1 ↔ ∀ a b : G, a * b = b * a) ∧
      (Group.nilpotencyClass G = 0 ↔ Subsingleton G)

 


 

@[book "exr:solv-maximal-normal"]
def SolvMaximalNormal : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (M : Subgroup G), IsCoatom M →
    M.Normal ∧ (Nat.card (G ⧸ M)).Prime

 


 

@[book "exr:solv-every-order"]
def SolvEveryOrder : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] (d : ℕ), d ∣ Nat.card G →
    ∃ H : Subgroup G, Nat.card H = d

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:solv-abelian-class"]
theorem solvAbelianClass : SolvAbelianClass := by
  intro G _ _
  refine ⟨Group.IsNilpotent.nilpotencyClass_le_one_iff.trans
    ⟨fun h a b => h.is_comm.comm a b, fun h => ⟨⟨h⟩⟩⟩, Group.nilpotencyClass_zero_iff_subsingleton⟩

 

@[book "exr:solv-maximal-normal"]
theorem solvMaximalNormal : SolvMaximalNormal := by
  intro G _ _ _ M hM
  refine ⟨Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM, ?_⟩
  rw [← Subgroup.index_eq_card]
  exact (Subgroup.isCoatom_iff_index_prime M).mp hM

 

@[book "exr:solv-every-order"]
theorem solvEveryOrder : SolvEveryOrder := by
  intro G _ _ _ d hd
  obtain ⟨H, hH, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hd
  exact ⟨H, hH⟩

end Math3.Solutions.A3

end
```
-/

/-!
## Ch11FreeGroups

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch11FreeGroups.lean)

```
import Math3.A3.Ch11FreeGroups

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:pres-torsion-free"]
def PresTorsionFree : Prop :=
  ∀ (S : Type) (w : FreeGroup S), w ≠ 1 → ∀ n : ℕ, 0 < n → w ^ n ≠ 1

 


 

@[book "exr:pres-universal-unique"]
def PresUniversalUnique : Prop :=
  ∀ (S G : Type) [Group G] (ι : S → G),
    (∀ (K : Type) [Group K] (f : S → K), ∃! φ : G →* K, ∀ s, φ (ι s) = f s) →
      ∃ e : FreeGroup S ≃* G, ∀ s, e (FreeGroup.of s) = ι s

 


 

@[book "exr:pres-abelianize-free"]
def PresAbelianizeFree : Prop :=
  ∀ n : ℕ, Nonempty (Group.Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ))

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:pres-torsion-free"]
theorem presTorsionFree : PresTorsionFree := by
  intro S w hw n hn h
  exact hw (HasUniqueRoots.pow_left_injective hn.ne' (h.trans (one_pow n).symm))

 

@[book "exr:pres-universal-unique"]
theorem presUniversalUnique : PresUniversalUnique := by
  intro S G _ ι hu
  obtain ⟨φ, hφ, -⟩ := hu (FreeGroup S) FreeGroup.of
  obtain ⟨χ, -, hχ⟩ := hu G ι
  let ψ : FreeGroup S →* G := FreeGroup.lift ι
  have h1 : φ.comp ψ = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun s => by simp [ψ, hφ]
  have h2 : ψ.comp φ = MonoidHom.id G := by
    rw [hχ (ψ.comp φ) (fun s => by simp [ψ, hφ]), hχ (MonoidHom.id G) (fun s => rfl)]
  exact ⟨MonoidHom.toMulEquiv ψ φ h1 h2, fun s => FreeGroup.lift_apply_of⟩

 

@[book "exr:pres-abelianize-free"]
theorem presAbelianizeFree : PresAbelianizeFree := fun n =>
  ⟨AddEquiv.toMultiplicative ((FreeAbelianGroup.equivFinsupp (Fin n)).trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv)⟩

end Math3.Solutions.A3

end
```
-/

/-!
## Ch12SmallGroups

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A3/Ch12SmallGroups.lean)

```
import Mathlib.GroupTheory.SemidirectProduct
import Math3.A3.Ch12SmallGroups

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:cls-order-nine"]
def ClsOrderNine : Prop :=
  ∀ (G : Type) [Group G], Nat.card G = 9 → (∀ g : G, orderOf g ≠ 9) →
    ∀ a b : G, a * b = b * a

 


 
def cls21MulAut (c : (ZMod 7)ˣ) : MulAut (Multiplicative (ZMod 7)) where
  toFun x := Multiplicative.ofAdd ((c : ZMod 7) * x.toAdd)
  invFun x := Multiplicative.ofAdd ((↑c⁻¹ : ZMod 7) * x.toAdd)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_mul' x y := by simp [mul_add, ofAdd_add]

theorem cls21MulAut_apply (c : (ZMod 7)ˣ) (x : Multiplicative (ZMod 7)) :
    cls21MulAut c x = Multiplicative.ofAdd ((c : ZMod 7) * x.toAdd) :=
  rfl

theorem cls21MulAut_mul (c d : (ZMod 7)ˣ) :
    cls21MulAut (c * d) = cls21MulAut c * cls21MulAut d := by
  ext x
  simp [cls21MulAut_apply, mul_assoc]

 
def cls21Twist (k : (ZMod 7)ˣ) (hk : k ^ 3 = 1) :
    Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) where
  toFun j := cls21MulAut (k ^ j.toAdd.val)
  map_one' := by
    ext x
    simp [cls21MulAut_apply]
  map_mul' i j := by
    rw [← cls21MulAut_mul, ← pow_add, toAdd_mul, ZMod.val_add]
    congr 1
    conv_rhs => rw [← Nat.mod_add_div (i.toAdd.val + j.toAdd.val) 3]
    rw [pow_add, pow_mul, hk, one_pow, mul_one]

 
def cls21Two : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by norm_num)

 
def cls21Four : (ZMod 7)ˣ := ZMod.unitOfCoprime 4 (by norm_num)

theorem cls21Two_pow_three : cls21Two ^ 3 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, cls21Two, ZMod.coe_unitOfCoprime, Units.val_one]
  decide

theorem cls21Four_pow_three : cls21Four ^ 3 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, cls21Four, ZMod.coe_unitOfCoprime, Units.val_one]
  decide

 
abbrev Cls21Group : Type :=
  Multiplicative (ZMod 7) ⋊[cls21Twist cls21Two cls21Two_pow_three] Multiplicative (ZMod 3)

 
abbrev Cls21Group' : Type :=
  Multiplicative (ZMod 7) ⋊[cls21Twist cls21Four cls21Four_pow_three] Multiplicative (ZMod 3)

 

@[book "exr:cls-order-21"]
def ClsOrder21 : Prop :=
  (∀ u : (ZMod 7)ˣ, (u : ZMod 7) = 2 → orderOf u = 3) ∧
    (∀ (j : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7)),
      cls21Twist cls21Two cls21Two_pow_three j x =
        Multiplicative.ofAdd (2 ^ j.toAdd.val * x.toAdd)) ∧
    (∃ a b : Cls21Group, a * b ≠ b * a) ∧
    (∀ g : Cls21Group, g.right ≠ 1 → orderOf g = 3) ∧
    orderProfile Cls21Group 1 = 1 ∧ orderProfile Cls21Group 3 = 14 ∧
    orderProfile Cls21Group 7 = 6 ∧
    (∀ d, d ≠ 1 → d ≠ 3 → d ≠ 7 → orderProfile Cls21Group d = 0) ∧
    ∃ e : Cls21Group' ≃* Cls21Group, ∀ g, e g = ⟨g.left, g.right ^ 2⟩

 


 

@[book "exr:cls-two-p"]
def ClsTwoP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G], p ≠ 2 → Nat.card G = 2 * p →
    (∃! x : G, orderOf x = 2) → IsCyclic G

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 
@[book "exr:cls-order-nine"]
theorem clsOrderNine : ClsOrderNine := by
  intro G _ hG _
  have h : Nat.card G = 3 ^ 2 := hG.trans (by norm_num)
  exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq h).is_comm.comm

theorem cls21Twist_two_apply (j : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7)) :
    cls21Twist cls21Two cls21Two_pow_three j x =
      Multiplicative.ofAdd (2 ^ j.toAdd.val * x.toAdd) := by
  change cls21MulAut _ x = _
  rw [cls21MulAut_apply, Units.val_pow_eq_pow_val, cls21Two, ZMod.coe_unitOfCoprime]
  norm_num

theorem cls21Twist_four_apply (j : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7)) :
    cls21Twist cls21Four cls21Four_pow_three j x =
      Multiplicative.ofAdd (4 ^ j.toAdd.val * x.toAdd) := by
  change cls21MulAut _ x = _
  rw [cls21MulAut_apply, Units.val_pow_eq_pow_val, cls21Four, ZMod.coe_unitOfCoprime]
  norm_num

 
def cls21Ord (a : ZMod 7) (j : ZMod 3) : ℕ := if j = 0 then (if a = 0 then 1 else 7) else 3

theorem cls21_pow_three (g : Cls21Group) (hg : g.right ≠ 1) : g ^ 3 = 1 := by
  obtain ⟨a, j⟩ := g
  have hj : j.toAdd ≠ 0 := fun h => hg (toAdd_eq_zero.mp h)
  have key : ∀ (a' : ZMod 7) (j' : ZMod 3), j' ≠ 0 →
      a' + 2 ^ j'.val * (a' + 2 ^ j'.val * a') = 0 ∧ j' + (j' + j') = 0 := by
    decide
  rw [pow_three]
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    simp only [SemidirectProduct.mul_left, SemidirectProduct.one_left, cls21Twist_two_apply,
      toAdd_mul, toAdd_ofAdd, toAdd_one]
    exact (key a.toAdd j.toAdd hj).1
  · apply Multiplicative.toAdd.injective
    simp only [SemidirectProduct.mul_right, SemidirectProduct.one_right, toAdd_mul, toAdd_one]
    exact (key 0 j.toAdd hj).2

theorem cls21_orderOf (g : Cls21Group) : orderOf g = cls21Ord g.left.toAdd g.right.toAdd := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases h2 : g.right = 1
  · have hr : g.right.toAdd = 0 := toAdd_eq_zero.mpr h2
    have hg : g = SemidirectProduct.inl g.left := by
      ext
      · rfl
      · exact h2
    by_cases h1 : g.left = 1
    · have hl : g.left.toAdd = 0 := toAdd_eq_zero.mpr h1
      simp only [cls21Ord, hl, hr, ↓reduceIte]
      rw [hg, h1, map_one, orderOf_one]
    · have hl : g.left.toAdd ≠ 0 := fun h => h1 (toAdd_eq_zero.mp h)
      simp only [cls21Ord, hl, hr, ↓reduceIte]
      rw [hg, orderOf_injective _ SemidirectProduct.inl_injective]
      apply orderOf_eq_prime _ h1
      have h := pow_card_eq_one (x := g.left)
      rwa [show Fintype.card (Multiplicative (ZMod 7)) = 7 by simp] at h
  · have hr : g.right.toAdd ≠ 0 := fun h => h2 (toAdd_eq_zero.mp h)
    simp only [cls21Ord, hr, ↓reduceIte]
    refine orderOf_eq_prime (cls21_pow_three g h2) fun h => h2 ?_
    rw [h, SemidirectProduct.one_right]

theorem cls21_orderProfile (d : ℕ) :
    orderProfile Cls21Group d = Nat.card {p : ZMod 7 × ZMod 3 // cls21Ord p.1 p.2 = d} := by
  refine Nat.card_congr (Equiv.subtypeEquiv
    (SemidirectProduct.equivProd.trans (Equiv.prodCongr Multiplicative.toAdd
      Multiplicative.toAdd)) fun g => ?_)
  rw [cls21_orderOf]
  rfl

 

@[book "exr:cls-order-21"]
theorem clsOrder21 : ClsOrder21 := by
  refine ⟨fun u hu => ?_, cls21Twist_two_apply, ?_, fun g hg => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply orderOf_eq_prime
    · ext
      rw [Units.val_pow_eq_pow_val, hu, Units.val_one]
      decide
    · intro h
      rw [h, Units.val_one] at hu
      exact absurd hu (by decide)
  · refine ⟨⟨1, Multiplicative.ofAdd 1⟩, ⟨Multiplicative.ofAdd 1, 1⟩, fun h => ?_⟩
    have h' := congrArg (fun g : Cls21Group => g.left.toAdd) h
    simp only [SemidirectProduct.mul_left, cls21Twist_two_apply, toAdd_mul, toAdd_ofAdd,
      toAdd_one, map_one] at h'
    revert h'
    decide
  · have hr : g.right.toAdd ≠ 0 := fun h => hg (toAdd_eq_zero.mp h)
    simp only [cls21_orderOf, cls21Ord, hr, ↓reduceIte]
  · rw [cls21_orderProfile, Nat.card_eq_fintype_card]
    decide
  · rw [cls21_orderProfile, Nat.card_eq_fintype_card]
    decide
  · rw [cls21_orderProfile, Nat.card_eq_fintype_card]
    decide
  · intro d h1 h3 h7
    rw [cls21_orderProfile]
    have : IsEmpty {p : ZMod 7 × ZMod 3 // cls21Ord p.1 p.2 = d} :=
      ⟨fun ⟨p, hp⟩ => by unfold cls21Ord at hp; split_ifs at hp <;> omega⟩
    exact Nat.card_of_isEmpty
  · have hsq : ∀ j : Multiplicative (ZMod 3), (j ^ 2) ^ 2 = j := by
      intro j
      rw [← ofAdd_toAdd j]
      generalize j.toAdd = j'
      rw [← ofAdd_nsmul, ← ofAdd_nsmul]
      congr 1
      revert j'
      decide
    have htw : ∀ (j : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7)),
        cls21Twist cls21Four cls21Four_pow_three j x =
          cls21Twist cls21Two cls21Two_pow_three (j ^ 2) x := by
      intro j x
      rw [cls21Twist_four_apply, cls21Twist_two_apply, toAdd_pow]
      congr 1
      generalize j.toAdd = j'
      generalize x.toAdd = x'
      revert j' x'
      decide
    refine ⟨{ toFun := fun g => ⟨g.left, g.right ^ 2⟩
              invFun := fun g => ⟨g.left, g.right ^ 2⟩
              left_inv := fun g => by simp only [hsq]
              right_inv := fun g => by simp only [hsq]
              map_mul' := fun g h => ?_ }, fun g => rfl⟩
    ext
    · simp only [SemidirectProduct.mul_left, htw]
    · simp only [SemidirectProduct.mul_right, mul_pow]

 

@[book "exr:cls-two-p"]
theorem clsTwoP : ClsTwoP := by
  intro p hp G _ hp2 hG ⟨x, hx, hu⟩
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact Nat.mul_ne_zero two_ne_zero hp.out.ne_zero)
  have hc : ∀ g : G, g * x = x * g := by
    intro g
    have h1 : orderOf (g * x * g⁻¹) = 2 := by
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hx]
    exact mul_inv_eq_iff_eq_mul.mp (hu _ h1)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hG]; exact dvd_mul_left p 2)
  have hco : (orderOf y).Coprime (orderOf x) := by
    rw [hy, hx]
    exact (Nat.coprime_primes hp.out Nat.prime_two).mpr hp2
  have hord : orderOf (y * x) = p * 2 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (hc y) hco, hy, hx]
  exact isCyclic_of_orderOf_eq_card (y * x) (by rw [hord, hG, mul_comm])

end Math3.Solutions.A3

end
```
-/
