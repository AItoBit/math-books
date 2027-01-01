/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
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
