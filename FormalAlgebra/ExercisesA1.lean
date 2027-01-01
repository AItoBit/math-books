import FormalAlgebra.Solved.A1

/-!
# A1 — worked exercises

Selected worked exercises from the Math 3.0 formal corpus by Duc-Tam Nguyen and contributors. The statements and proofs are distributed under Apache 2.0. Unfinished exercise stubs have been removed from this edition. The remaining textbook exercises still require review.
-/

/-!
## Ch08Eigenvalues

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A1/Ch08Eigenvalues.lean)

```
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
```
-/

/-!
## Ch09MarkovGraphsOdes

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A1/Ch09MarkovGraphsOdes.lean)

```
import Math3.A1.Ch09MarkovGraphsOdes

section


open Matrix

namespace Math3.Exercises.A1

open Math3.A1

 

@[book "exr:mk-stochastic-proof"]
def MkStochasticProof : Prop :=
  ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), IsMarkovMatrix P →
    Pᵀ *ᵥ (fun _ => 1) = (fun _ => 1) ∧
    (∀ (c : ℂ) (w : Fin n → ℂ), w ≠ 0 → Pᵀ.map ((↑) : ℝ → ℂ) *ᵥ w = c • w → ‖c‖ ≤ 1) ∧
    ∀ c : ℂ, IsEigenvalue (P.map ((↑) : ℝ → ℂ)) c ↔ IsEigenvalue (Pᵀ.map ((↑) : ℝ → ℂ)) c

 


 

@[book "exr:dyn-exp-sum"]
def DynExpSum : Prop :=
  matrixExp (!![0, 1; 0, 0] + !![0, 0; 1, 0]) ≠
      matrixExp !![0, 1; 0, 0] * matrixExp !![0, 0; 1, 0] ∧
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A * B = B * A →
      ∀ t : ℝ, matrixExp (t • (A + B)) = matrixExp (t • A) * matrixExp (t • B)

 


end Math3.Exercises.A1

end

section
open Matrix Finset

namespace Math3.Solutions.A1

open Math3.A1

 

@[book "exr:mk-stochastic-proof"]
theorem mkStochasticProof : Math3.Exercises.A1.MkStochasticProof := by
  intro n P hP
  refine ⟨?_, fun c w hw hcw => ?_, fun c => ?_⟩
  · funext j
    simp [mulVec, dotProduct, hP.2 j]
  · obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    have : Nonempty (Fin n) := ⟨j₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => ‖w j‖
    have hwi : 0 < ‖w i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hj₀) (hi j₀)
    have h1 : ‖c‖ * ‖w i‖ ≤ 1 * ‖w i‖ :=
      calc ‖c‖ * ‖w i‖ = ‖(Pᵀ.map ((↑) : ℝ → ℂ) *ᵥ w) i‖ := by
            rw [hcw, Pi.smul_apply, smul_eq_mul, norm_mul]
        _ = ‖∑ j, (P j i : ℂ) * w j‖ := rfl
        _ ≤ ∑ j, ‖(P j i : ℂ) * w j‖ := norm_sum_le _ _
        _ ≤ ∑ j, P j i * ‖w i‖ := sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.1 j i)]
            exact mul_le_mul_of_nonneg_left (hi j) (hP.1 j i)
        _ = 1 * ‖w i‖ := by rw [← sum_mul, hP.2 i]
    exact le_of_mul_le_mul_right h1 hwi
  · have h : c • (1 : Matrix (Fin n) (Fin n) ℂ) - Pᵀ.map ((↑) : ℝ → ℂ) =
        (c • 1 - P.map ((↑) : ℝ → ℂ))ᵀ := by
      rw [transpose_sub, transpose_smul, transpose_one, transpose_map]
    rw [isEigenvalue_iff_eval_charPoly, isEigenvalue_iff_eval_charPoly, charPoly_eval,
      charPoly_eval, h, det_transpose]

 
theorem matrixExp_of_mul_self_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A * A = 0) :
    matrixExp A = 1 + A := by
  rw [matrixExp, tsum_eq_sum (s := range 2)]
  · simp [sum_range_succ]
  · intro k hk
    have h2 : 2 ≤ k := by simp only [mem_range, not_lt] at hk; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [pow_add, sq, h, zero_mul, smul_zero]

 

@[book "exr:dyn-exp-sum"]
theorem dynExpSum : Math3.Exercises.A1.DynExpSum := by
  refine ⟨fun h => ?_, fun n A B hAB t => ?_⟩
  · have hA : matrixExp !![(0 : ℝ), 1; 0, 0] = 1 + !![0, 1; 0, 0] :=
      matrixExp_of_mul_self_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    have hB : matrixExp !![(0 : ℝ), 0; 1, 0] = 1 + !![0, 0; 1, 0] :=
      matrixExp_of_mul_self_eq_zero (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    have hcomm : (!![0, 1; 0, 0] + !![0, 0; 1, 0]) *
          matrixExp (!![(0 : ℝ), 1; 0, 0] + !![0, 0; 1, 0]) =
        matrixExp (!![(0 : ℝ), 1; 0, 0] + !![0, 0; 1, 0]) * (!![0, 1; 0, 0] + !![0, 0; 1, 0]) := by
      rw [matrixExp_eq_exp]
      exact (Commute.refl _).exp_right.eq
    rw [h, hA, hB] at hcomm
    have h01 := congr_fun (congr_fun hcomm 0) 1
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01
  · have h : Commute (t • A) (t • B) := ((show Commute A B from hAB).smul_left t).smul_right t
    rw [matrixExp_eq_exp, matrixExp_eq_exp, matrixExp_eq_exp, smul_add]
    exact Matrix.exp_add_of_commute _ _ h

end Math3.Solutions.A1

end
```
-/

/-!
## Ch10Orthogonality

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A1/Ch10Orthogonality.lean)

```
import Math3.A1.Ch10Orthogonality

section


open Matrix Module
open scoped InnerProductSpace

namespace Math3.Exercises.A1

open Math3.A1

 

@[book "exr:orth-complement-proof"]
def OrthComplementProof : Prop :=
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (W : Submodule ℝ V) {k n : ℕ} (hk : k ≤ n) (q : Fin n → V), IsOrthonormalBasis q →
      Submodule.span ℝ (Set.range fun i : Fin k => q (Fin.castLE hk i)) = W →
      Wᗮ = Submodule.span ℝ (q '' {i | k ≤ i.val})) ∧
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (W : Submodule ℝ V), IsCompl W Wᗮ ∧ dim ℝ W + dim ℝ Wᗮ = dim ℝ V ∧ Wᗮᗮ = W) ∧
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (U W : Submodule ℝ V), (U ⊔ W)ᗮ = Uᗮ ⊓ Wᗮ ∧ (U ⊓ W)ᗮ = Uᗮ ⊔ Wᗮ

 


 

@[book "exr:orth-group"]
def OrthGroup : Prop :=
  (∀ (n : ℕ) (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q₁ →
      IsOrthogonalMatrix Q₂ → IsOrthogonalMatrix (Q₁ * Q₂)) ∧
  (∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q → Q.det = 1 ∨ Q.det = -1) ∧
  (∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ), IsOrthogonalMatrix Q → Q.IsUpperTriangular →
      (∀ i j, i ≠ j → Q i j = 0) ∧ ∀ i, Q i i = 1 ∨ Q i i = -1) ∧
  ∀ (n : ℕ) (A Q₁ Q₂ R₁ R₂ : Matrix (Fin n) (Fin n) ℝ), IsQR A Q₁ R₁ → IsQR A Q₂ R₂ →
      (∀ i, 0 < R₁ i i) → (∀ i, 0 < R₂ i i) → Q₁ = Q₂ ∧ R₁ = R₂

 


end Math3.Exercises.A1

end

section
open Matrix Module
open scoped InnerProductSpace

namespace Math3.Solutions.A1

open Math3.A1

 

@[book "exr:orth-complement-proof"]
theorem orthComplementProof : Math3.Exercises.A1.OrthComplementProof := by
  refine ⟨?_, fun V _ _ _ W => (orth_complement_any W).2, fun V _ _ _ U W => ⟨?_, ?_⟩⟩
  · intro V _ _ _ W k n hk q hq hW
    apply le_antisymm
    · intro v hv
      rw [(orth_coordinates.2 q hq v)]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : k ≤ i.val
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hqi : q i ∈ W := by
          rw [← hW]
          exact Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
        rw [(Submodule.mem_orthogonal' W v).mp hv _ hqi, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi' : k ≤ i.val := hi
      rw [← hW, SetLike.mem_coe, mem_orthogonal_span_range_iff]
      intro j
      have hne : i ≠ Fin.castLE hk j := fun h => by
        have h' : i.val = j.val := congrArg Fin.val h
        have := j.2
        omega
      rw [hq.1 i, ite_eq_right hne]
  · exact (Submodule.inf_orthogonal U W).symm
  · rw [← Submodule.orthogonal_orthogonal (Uᗮ ⊔ Wᗮ), ← Submodule.inf_orthogonal]
    simp only [Submodule.orthogonal_orthogonal]

 

@[book "exr:orth-group"]
theorem orthGroup : Math3.Exercises.A1.OrthGroup :=
  ⟨fun _ _ _ h₁ h₂ => (orth_matrix_group h₁ h₁ h₂).1,
    fun _ _ hQ => (orth_matrix_group hQ hQ hQ).2.2.2,
    fun _ _ hQ hU => eq_diagonal_of_orthogonal_upperTriangular hQ hU,
    fun _ _ _ _ _ _ h₁ h₂ hp₁ hp₂ => isQR_unique h₁ h₂ hp₁ hp₂⟩

end Math3.Solutions.A1

end
```
-/

/-!
## Ch11LeastSquares

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A1/Ch11LeastSquares.lean)

```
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
```
-/

/-!
## Ch12Symmetric

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A1/Ch12Symmetric.lean)

```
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
```
-/

/-!
## Ch13Svd

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A1/Ch13Svd.lean)

```
import Math3.A1.Ch13Svd

section


open Matrix

namespace Math3.Exercises.A1

open Math3.A1

 

@[book "exr:svd-transpose"]
def SvdTranspose : Prop :=
  (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    (∀ k, svdValue Aᵀ k = svdValue A k) ∧
    (∀ (σ : ℝ) (v : Vec n) (u : Vec m), IsSingularPair A σ v u ↔ IsSingularPair Aᵀ σ u v) ∧
    specNorm Aᵀ = specNorm A) ∧
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A → svdCond Aᵀ = svdCond A

 


 

@[book "exr:svd-norm-sigma"]
def SvdNormSigma : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    frobNorm A ^ 2 = ∑ i ∈ Finset.range (min m n), svdValue A i ^ 2

 


end Math3.Exercises.A1

end

section
open Matrix

namespace Math3.Solutions.A1

open Math3.A1

 

@[book "exr:svd-transpose"]
theorem svdTranspose : Math3.Exercises.A1.SvdTranspose := by
  have hval : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ),
      svdValue Aᵀ k = svdValue A k := fun m n A k => by
    obtain ⟨U, V, h⟩ := svd_exists A
    exact h.transpose.svdValue_eq k
  refine ⟨fun m n A => ⟨hval m n A, fun σ v u => ?_, ?_⟩, fun n A hA => ?_⟩
  · simp only [IsSingularPair, transpose_transpose]
    tauto
  · rw [(norm_sigma Aᵀ).1, (norm_sigma A).1, hval]
  · rw [svdCond_eq hA, svdCond_eq ((Matrix.isUnit_transpose (A := A)).mpr hA), hval, hval]

 

@[book "exr:svd-norm-sigma"]
theorem svdNormSigma : Math3.Exercises.A1.SvdNormSigma := by
  intro m n A
  rw [(norm_sigma A).2.1, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

end Math3.Solutions.A1

end
```
-/

/-!
## Ch14DataPca

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A1/Ch14DataPca.lean)

```
import Math3.A1.Ch14DataPca

section


open Matrix

namespace Math3.Exercises.A1

open Math3.A1

 

@[book "exr:pca-covariance-psd"]
def PcaCovariancePsd : Prop :=
  ∀ (N d : ℕ) (X : Mat N d), 2 ≤ N →
    IsPosSemidef (sampleCov X) ∧
    (IsUnit (sampleCov X) ↔ (dataCentred X).rank = d) ∧
    (N ≤ d → ¬ IsUnit (sampleCov X)) ∧
    ∀ w : Vec d, w ≠ 0 →
      (sampleCov X *ᵥ w = 0 ↔ ∀ i, w ⬝ᵥ (X i - dataMean X) = 0)

 


 

@[book "exr:pca-trace"]
def PcaTrace : Prop :=
  ∀ (N d : ℕ) (X : Mat N d),
    trace (sampleCov X) = (∑ i, ∑ j, dataCentred X i j ^ 2) / ((N : ℝ) - 1) ∧
    (∀ (Q : Mat d d) (l : Fin d → ℝ), IsSpectralDecomp (sampleCov X) Q l →
      trace (sampleCov X) = ∑ k, l k) ∧
    ∀ Q ∈ orthogonalGroup (Fin d) ℝ,
      sampleCov (X * Q) = Qᵀ * sampleCov X * Q ∧ trace (sampleCov (X * Q)) = trace (sampleCov X)

 


end Math3.Exercises.A1

end

section
open Matrix

namespace Math3.Solutions.A1

open Math3.A1

 
theorem pca_isUnit_sampleCov_iff {N d : ℕ} (X : Mat N d) (hN : 2 ≤ N) :
    IsUnit (sampleCov X) ↔ IsUnit ((dataCentred X)ᵀ * dataCentred X) := by
  have hc : ((N : ℝ) - 1)⁻¹ ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_ne_zero (by linarith)
  rw [sampleCov, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_smul, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hc)]

@[book "exr:pca-covariance-psd"]
theorem pcaCovariancePsd : Math3.Exercises.A1.PcaCovariancePsd := by
  intro N d X hN
  have hpsd := covariance_psd X hN
  have hc : ((N : ℝ) - 1)⁻¹ ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact inv_ne_zero (by linarith)
  have hunit : IsUnit (sampleCov X) ↔ LinIndep ℝ (dataCentred X).col := by
    rw [pca_isUnit_sampleCov_iff X hN, (transpose_mul_self_spec _).2.2]
  refine ⟨hpsd.1, hunit.trans (independence_test _).2, fun hNd h => ?_, fun w _ => ?_⟩
  · have := hpsd.2.2 (hunit.mp h)
    omega
  · have hnull := congrArg (w ∈ ·) (transpose_mul_self_spec (dataCentred X)).1
    simp only [mem_nullSpace_iff, eq_iff_iff] at hnull
    rw [sampleCov, smul_mulVec, smul_eq_zero, or_iff_right hc, hnull, funext_iff]
    refine forall_congr' fun i => ?_
    rw [mulVec, dataCentred_row, dotProduct_comm]
    rfl

@[book "exr:pca-trace"]
theorem pcaTrace : Math3.Exercises.A1.PcaTrace := by
  intro N d X
  refine ⟨?_, fun Q l h => pca_trace_eq_sum h, fun Q hQ => ?_⟩
  · rw [trace_sampleCov]
    simp only [dotProduct, sq]
  · have hQ' : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ
    have hXQ : dataCentred (X * Q) = dataCentred X * Q := by
      rw [dataCentred_eq_mul, dataCentred_eq_mul, Matrix.mul_assoc]
    have hS : sampleCov (X * Q) = Qᵀ * sampleCov X * Q := by
      rw [sampleCov, sampleCov, hXQ, transpose_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    refine ⟨hS, ?_⟩
    rw [hS, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hQ', Matrix.mul_one]

end Math3.Solutions.A1

end
```
-/
