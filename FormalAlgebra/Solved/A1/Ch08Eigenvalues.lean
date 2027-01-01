/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Math3.A1.Ch08Eigenvalues

section


open Matrix

namespace Math3.Exercises.A1

open Math3.A1

 

@[book "exr:eig-commuting"]
def EigCommuting : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * B = B * A →
    (∃ c : Fin n → ℝ, Function.Injective c ∧ ∀ i, IsEigenvalue A (c i)) →
    (∀ (c : ℝ) (v : Fin n → ℝ), v ∈ eigenspace A c → B *ᵥ v ∈ eigenspace A c) ∧
    (∀ v : Fin n → ℝ, IsEigenvector A v → IsEigenvector B v) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ (P⁻¹ * A * P).IsDiag ∧ (P⁻¹ * B * P).IsDiag

 


 

@[book "exr:eig-cayley-hamilton"]
def EigCayleyHamilton : Prop :=
  (∀ A : Matrix (Fin 2) (Fin 2) ℝ,
    A ^ 2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0) ∧
  (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 →
    A⁻¹ = A.det⁻¹ • (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)) ∧
  (!![4, 1; 2, 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![3 / 10, -1 / 10; -2 / 10, 4 / 10] ∧
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsDiagonalizable A →
    Polynomial.aeval A (charPoly A) = 0

 


end Math3.Exercises.A1

end

section
open Matrix Finset Module

namespace Math3.Solutions.A1

open Math3.A1

 

theorem inv_mul_mul_eq_diagonal {n : ℕ} (M P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P)
    (d : Fin n → ℝ) (h : ∀ j, M *ᵥ P.col j = d j • P.col j) : P⁻¹ * M * P = diagonal d := by
  rw [Matrix.mul_assoc, (mul_eq_mul_diagonal_iff M P d).mpr h, ← Matrix.mul_assoc,
    nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hP), Matrix.one_mul]

 

@[book "exr:eig-commuting"]
theorem eigCommuting : Math3.Exercises.A1.EigCommuting := by
  intro n A B hAB ⟨c, hc, hev⟩
  
  have h1 : ∀ (d : ℝ) (v : Fin n → ℝ), v ∈ eigenspace A d → B *ᵥ v ∈ eigenspace A d := by
    intro d v hv
    rw [mem_eigenspace_iff] at hv ⊢
    rw [mulVec_mulVec, hAB, ← mulVec_mulVec, hv, mulVec_smul]
  
  have hle : ∀ i ∈ (univ : Finset (Fin n)), 1 ≤ finrank ℝ (eigenspace A (c i)) :=
    fun i _ => (multiplicity_bound (hev i)).1
  have hsum : ∑ i : Fin n, 1 = ∑ i, finrank ℝ (eigenspace A (c i)) :=
    le_antisymm (sum_le_sum hle) (by simpa using sum_finrank_eigenspace_le A c hc)
  have hone : ∀ i, finrank ℝ (eigenspace A (c i)) = 1 := fun i =>
    ((sum_eq_sum_iff_of_le hle).mp hsum i (mem_univ i)).symm
  
  have h2 : ∀ v : Fin n → ℝ, IsEigenvector A v → IsEigenvector B v := by
    rintro v ⟨hv0, d, hd⟩
    have hi : ∃ i, c i = d := by
      by_contra hnot
      push Not at hnot
      have hnot' : d ∉ univ.image c := by
        rw [mem_image]
        rintro ⟨i, _, hi⟩
        exact hnot i hi
      have hcard := card_eigenvalues_le A (insert d (univ.image c)) (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨v, hv0, hd⟩
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          exact hev i)
      rw [card_insert_of_notMem hnot', card_image_of_injective _ hc, card_univ,
        Fintype.card_fin] at hcard
      omega
    obtain ⟨i, rfl⟩ := hi
    have hvE : v ∈ eigenspace A (c i) := (mem_eigenspace_iff A _ _).mpr hd
    have hne : (⟨v, hvE⟩ : eigenspace A (c i)) ≠ 0 := fun h =>
      hv0 (by simpa using congrArg Subtype.val h)
    obtain ⟨e, he⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp (hone i) ⟨B *ᵥ v, h1 _ v hvE⟩
    exact ⟨hv0, e, (congrArg Subtype.val he).symm⟩
  refine ⟨h1, h2, ?_⟩
  
  choose w hw using hev
  have hP : IsUnit (ofCols w) :=
    isUnit_of_linIndep_cols (ofCols w) (eigenvectors_independent A w c hc hw)
  choose e he using fun i => (h2 (w i) ⟨(hw i).1, c i, (hw i).2⟩).2
  refine ⟨ofCols w, hP, ?_, ?_⟩
  · rw [inv_mul_mul_eq_diagonal A (ofCols w) hP c fun j => (hw j).2]
    exact isDiag_diagonal c
  · rw [inv_mul_mul_eq_diagonal B (ofCols w) hP e he]
    exact isDiag_diagonal e

 

@[book "exr:eig-cayley-hamilton"]
theorem eigCayleyHamilton : Math3.Exercises.A1.EigCayleyHamilton := by
  have h1 : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      A ^ 2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    intro A
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring
  refine ⟨h1, fun A hdet => ?_, ?_, fun n A _ => ?_⟩
  · apply inv_eq_right_inv
    have h2 : A.trace • A - A ^ 2 = A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← h1 A]
      abel
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← sq, h2, smul_smul,
      inv_mul_cancel₀ hdet, one_smul]
  · apply inv_eq_right_inv
    rw [mul_fin_two, one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [charPoly_eq_charpoly]
    exact aeval_self_charpoly A

end Math3.Solutions.A1

end
