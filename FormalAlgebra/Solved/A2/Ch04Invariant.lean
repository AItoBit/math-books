/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Math3.Core

section


namespace Math3.Exercises.A2

 

@[book "exr:inv-lean-kernel"]
def InvLeanKernel (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : Prop :=
  (∀ S T : Module.End K V, S * T = T * S →
      (∀ v ∈ LinearMap.ker T, S v ∈ LinearMap.ker T) ∧
        ∀ v ∈ LinearMap.range T, S v ∈ LinearMap.range T) ∧
    ∃ S T : Module.End ℝ (Fin 2 → ℝ), S * T ≠ T * S ∧
      ¬∀ v ∈ LinearMap.ker T, S v ∈ LinearMap.ker T

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Math3.Exercises.A2

 
theorem invLeanKernel_commute {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S T : Module.End K V) (h : S * T = T * S) :
    (∀ v ∈ LinearMap.ker T, S v ∈ LinearMap.ker T) ∧
      ∀ v ∈ LinearMap.range T, S v ∈ LinearMap.range T := by
  refine ⟨fun v hv => ?_, fun v ⟨w, hw⟩ => ⟨S w, ?_⟩⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    change (T * S) v = 0
    rw [← h, mul_apply_eq_comp, hv, map_zero]
  · rw [← hw]
    change (T * S) w = (S * T) w
    rw [h]

 

@[book "exr:inv-lean-kernel"]
theorem invLeanKernel (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    InvLeanKernel K V := by
  refine ⟨invLeanKernel_commute, ?_⟩
  let S : Module.End ℝ (Fin 2 → ℝ) := Matrix.toLin' !![0, 1; 1, 0]
  let T : Module.End ℝ (Fin 2 → ℝ) := Matrix.toLin' !![1, 0; 0, 0]
  have key : ¬∀ v ∈ LinearMap.ker T, S v ∈ LinearMap.ker T := by
    intro h
    have hv : ![(0 : ℝ), 1] ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker]
      ext i
      fin_cases i <;> simp [T]
    have h0 := congrFun (LinearMap.mem_ker.1 (h _ hv)) 0
    simp [S, T, Matrix.vecHead, Matrix.vecTail] at h0
  exact ⟨S, T, fun hc => key (invLeanKernel_commute S T hc).1, key⟩

end Math3.Solutions.A2

end
