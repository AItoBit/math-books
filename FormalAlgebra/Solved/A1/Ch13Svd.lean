/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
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
