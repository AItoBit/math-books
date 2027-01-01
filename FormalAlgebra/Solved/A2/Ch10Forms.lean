/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Math3.Core
import Mathlib.Tactic.LinearCombination

section


namespace Math3.Exercises.A2

open Module

 

@[book "exr:form-perp-dim"]
def FormPerpDim : Prop :=
  ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (B : LinearMap.BilinForm F V), B.Nondegenerate → (B.IsSymm ∨ B.IsAlt) →
    ∀ W : Submodule F V, finrank F W + finrank F (B.orthogonal W) = finrank F V ∧
      B.orthogonal (B.orthogonal W) = W

 


 

@[book "exr:form-odd-skew"]
def FormOddSkew : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    A.transpose = -A → Odd n → A.det = 0

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Module
open Math3.Exercises.A2

 

@[book "exr:form-perp-dim"]
theorem formPerpDim : FormPerpDim := by
  intro F V _ _ _ _ B hB hSA W
  have hR : B.IsRefl := hSA.elim (fun h => h.isRefl) (fun h => h.isRefl)
  refine ⟨?_, LinearMap.BilinForm.orthogonal_orthogonal hB hR W⟩
  rw [LinearMap.BilinForm.finrank_orthogonal hB W]
  have := Submodule.finrank_le W
  omega

 

@[book "exr:form-odd-skew"]
theorem formOddSkew : FormOddSkew := by
  intro F _ h2 n A hA hn
  have h : A.det = -A.det := by
    conv_lhs => rw [← Matrix.det_transpose, hA]
    rw [Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
  have h' : (2 : F) * A.det = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').resolve_left h2

end Math3.Solutions.A2

end
