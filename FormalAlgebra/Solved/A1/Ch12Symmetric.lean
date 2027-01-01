/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Math3.A1.Ch12Symmetric

section


open Matrix

namespace Math3.Exercises.A1

open Math3.A1

 

@[book "exr:sym-ata"]
def SymAta : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    IsPosSemidef (Aᵀ * A) ∧
    (IsPosDef (Aᵀ * A) ↔ LinearIndependent ℝ A.col) ∧
    (IsPosDef (A * Aᵀ) ↔ LinearIndependent ℝ A.row) ∧
    (m ≠ n → ¬ (IsPosDef (Aᵀ * A) ∧ IsPosDef (A * Aᵀ)))

 


 

@[book "exr:sym-sum-pd"]
def SymSumPd : Prop :=
  (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsPosDef A → IsPosDef B →
    IsPosDef (A + B) ∧ IsPosDef A⁻¹ ∧
    ∀ (k : ℕ) (C : Matrix (Fin n) (Fin k) ℝ),
      IsPosDef (Cᵀ * A * C) ↔ LinearIndependent ℝ C.col) ∧
  IsPosDef !![(1 : ℝ), 0; 0, 4] ∧ IsPosDef !![(2 : ℝ), 1; 1, 1] ∧
  ¬ IsPosDef (!![(1 : ℝ), 0; 0, 4] * !![(2 : ℝ), 1; 1, 1])

 


end Math3.Exercises.A1

end

section
open Matrix

namespace Math3.Solutions.A1

open Math3.A1

 
theorem energy_transpose_mul_mul {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin k) ℝ) (x : Vec k) :
    x ⬝ᵥ ((Cᵀ * M * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (M *ᵥ (C *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

 

theorem isPosDef_transpose_mul_mul_iff {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosDef M) (C : Matrix (Fin n) (Fin k) ℝ) :
    IsPosDef (Cᵀ * M * C) ↔ LinearIndependent ℝ C.col := by
  rw [← mulVec_injective_iff]
  constructor
  · intro h x y hxy
    by_contra hne
    have := h.2 (x - y) (sub_ne_zero.mpr hne)
    rw [energy_transpose_mul_mul, mulVec_sub, hxy, sub_self, mulVec_zero, dotProduct_zero]
      at this
    exact lt_irrefl _ this
  · intro h
    refine ⟨?_, fun x hx => ?_⟩
    · simp [IsSymm, transpose_mul, hM.1.eq, Matrix.mul_assoc]
    · rw [energy_transpose_mul_mul]
      exact hM.2 _ fun h0 => hx (h (h0.trans (mulVec_zero C).symm))

 
theorem isPosDef_one (m : ℕ) : IsPosDef (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine ⟨transpose_one, fun x hx => ?_⟩
  rw [one_mulVec]
  exact lt_of_le_of_ne (dot_self_nonneg x) fun h0 => hx (dotProduct_self_eq_zero.mp h0.symm)

 

@[book "exr:sym-ata"]
theorem symAta : Math3.Exercises.A1.SymAta := by
  intro m n A
  have hA : ∀ {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ),
      IsPosDef (Bᵀ * B) ↔ LinearIndependent ℝ B.col := fun B => by
    rw [← isPosDef_transpose_mul_mul_iff (isPosDef_one _) B, Matrix.mul_one]
  have hAt : IsPosDef (A * Aᵀ) ↔ LinearIndependent ℝ A.row := by
    rw [← col_transpose, ← hA, transpose_transpose]
  refine ⟨⟨isSymm_transpose_mul_self A, fun x => ?_⟩, hA A, hAt, fun hmn ⟨h1, h2⟩ => hmn ?_⟩
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact dot_self_nonneg _
  · have hn := ((hA A).mp h1).fintype_card_le_finrank
    have hm := (hAt.mp h2).fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hn hm
    omega

 

@[book "exr:sym-sum-pd"]
theorem symSumPd : Math3.Exercises.A1.SymSumPd := by
  refine ⟨fun n A B hA hB => ⟨?_, ?_, fun k C => isPosDef_transpose_mul_mul_iff hA C⟩,
    ?_, ?_, ?_⟩
  · refine ⟨by simp [IsSymm, hA.1.eq, hB.1.eq], fun x hx => ?_⟩
    rw [add_mulVec, dotProduct_add]
    exact add_pos (hA.2 x hx) (hB.2 x hx)
  · exact (isPosDef_iff _).mpr ((isPosDef_iff A).mp hA).inv
  · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx => ?_⟩
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    rcases h with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 1)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 0)]
  · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx => ?_⟩
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    rcases h with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 0 + x 1)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  · rintro ⟨h, -⟩
    have := congrFun (congrFun h 0) 1
    norm_num [transpose_apply] at this

end Math3.Solutions.A1

end
