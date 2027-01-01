/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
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
