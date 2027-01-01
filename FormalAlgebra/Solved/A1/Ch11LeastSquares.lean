/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Math3.A1.Ch11LeastSquares

section


open Matrix

namespace Math3.Exercises.A1

open Math3.A1

 

@[book "exr:lsq-normal-proof"]
def LsqNormalProof : Prop :=
  ∀ (m n : ℕ) (A : Mat m n) (b : Vec m) (xh : Vec n),
    (∀ y : Vec n, (b - A *ᵥ (xh + y)) ⬝ᵥ (b - A *ᵥ (xh + y)) =
      (b - A *ᵥ xh) ⬝ᵥ (b - A *ᵥ xh) - 2 * (y ⬝ᵥ (Aᵀ *ᵥ (b - A *ᵥ xh))) +
        (A *ᵥ y) ⬝ᵥ (A *ᵥ y)) ∧
    (IsLeastSquares A b xh ↔ Aᵀ *ᵥ (b - A *ᵥ xh) = 0)

 


 

@[book "exr:lsq-ata-proof"]
def LsqAtaProof : Prop :=
  ∀ (m n : ℕ) (A : Mat m n),
    nullSpace (Aᵀ * A) = nullSpace A ∧ (Aᵀ * A).rank = A.rank ∧
      columnSpace (Aᵀ * A) = columnSpace Aᵀ ∧ ∀ b : Vec m, ∃ x, (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b

 


end Math3.Exercises.A1

end

section
open Matrix

namespace Math3.Solutions.A1

open Math3.A1

 

@[book "exr:lsq-normal-proof"]
theorem lsqNormalProof : Math3.Exercises.A1.LsqNormalProof := by
  intro m n A b xh
  refine ⟨fun y => ?_, isLeastSquares_iff_transpose_mulVec_residual A b xh⟩
  have e : b - A *ᵥ (xh + y) = (b - A *ᵥ xh) - A *ᵥ y := by
    rw [mulVec_add]
    abel
  rw [e, dot_sub_mulVec]

 

@[book "exr:lsq-ata-proof"]
theorem lsqAtaProof : Math3.Exercises.A1.LsqAtaProof := by
  intro m n A
  obtain ⟨hN, hr, -⟩ := transpose_mul_self_spec A
  have hle : columnSpace (Aᵀ * A) ≤ columnSpace Aᵀ := by
    intro v hv
    obtain ⟨x, rfl⟩ := ((mem_columnSpace_iff _ v).1).mp hv
    exact ((mem_columnSpace_iff _ _).1).mpr ⟨A *ᵥ x, by rw [mulVec_mulVec]⟩
  have hC : columnSpace (Aᵀ * A) = columnSpace Aᵀ := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [(mem_columnSpace_iff (Aᵀ * A) 0).2, (mem_columnSpace_iff Aᵀ 0).2, ← Matrix.rank,
      ← Matrix.rank, hr, Matrix.rank_transpose]
  refine ⟨hN, hr, hC, fun b => ?_⟩
  have hb : Aᵀ *ᵥ b ∈ columnSpace (Aᵀ * A) := hC ▸ ((mem_columnSpace_iff _ _).1).mpr ⟨b, rfl⟩
  exact ((mem_columnSpace_iff _ _).1).mp hb

end Math3.Solutions.A1

end
