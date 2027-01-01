/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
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
