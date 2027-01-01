/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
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
