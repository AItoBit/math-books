/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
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
