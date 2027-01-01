import FormalAlgebra.Solved.A2

/-!
# A2 — worked exercises

Selected worked exercises from the Math 3.0 formal corpus by Duc-Tam Nguyen and contributors. The statements and proofs are distributed under Apache 2.0. Unfinished exercise stubs have been removed from this edition. The remaining textbook exercises still require review.
-/

/-!
## Ch01VectorSpaces

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch01VectorSpaces.lean)

```
import Mathlib.Data.ZMod.Basic
import Math3.Core

section


namespace Math3.Exercises.A2

 

@[book "exr:fld-lean-zmod5"]
def FldLeanZmod5 : Prop :=
  (3 * 2 : ZMod 5) = 1 ∧ (3 + 4 : ZMod 5) = 2 ∧ (∀ a : ZMod 5, a ≠ 0 → ∃ b, a * b = 1) ∧
    (∃ a : ZMod 4, a ≠ 0 ∧ ∀ b, a * b ≠ 1) ∧ ∀ a : ZMod 5, a ^ 5 = a

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Math3.Exercises.A2

 

@[book "exr:fld-lean-zmod5"]
theorem fldLeanZmod5 : FldLeanZmod5 := by
  unfold FldLeanZmod5
  decide

end Math3.Solutions.A2

end
```
-/

/-!
## Ch02Quotients

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch02Quotients.lean)

```
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Math3.Core

section


namespace Math3.Exercises.A2

 

@[book "exr:quo-lean-first-iso"]
def QuoLeanFirstIso (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] : Prop :=
  (∀ f : V →ₗ[K] W, Nonempty ((V ⧸ LinearMap.ker f) ≃ₗ[K] LinearMap.range f)) ∧
    (∀ (f : V →ₗ[K] W) (v : V),
      f.quotKerEquivRange (Submodule.Quotient.mk v) = ⟨f v, LinearMap.mem_range_self f v⟩) ∧
    (FiniteDimensional K V → ∀ U : Submodule K V,
      Module.finrank K (V ⧸ U) + Module.finrank K U = Module.finrank K V)

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Math3.Exercises.A2

 

@[book "exr:quo-lean-first-iso"]
theorem quoLeanFirstIso (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] : QuoLeanFirstIso K V W :=
  ⟨fun f => ⟨f.quotKerEquivRange⟩, fun _ _ => rfl,
    fun h U => by
      have : Module.Finite K V := h
      exact Submodule.finrank_quotient_add_finrank U⟩

end Math3.Solutions.A2

end
```
-/

/-!
## Ch03Duality

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch03Duality.lean)

```
import Mathlib.LinearAlgebra.Dual.Lemmas
import Math3.Core

section


namespace Math3.Exercises.A2

 

@[book "exr:dual-lean"]
def DualLean (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (i j : ι),
      b.dualBasis i (b j) = if j = i then 1 else 0) ∧
    (∀ (f : V →ₗ[K] W) (ψ : Module.Dual K W) (v : V), f.dualMap ψ v = ψ (f v)) ∧
    (FiniteDimensional K V → ∀ U : Submodule K V,
      Module.finrank K U + Module.finrank K U.dualAnnihilator = Module.finrank K V)

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Math3.Exercises.A2

 

@[book "exr:dual-lean"]
theorem dualLean (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] : DualLean K V W :=
  ⟨fun _ _ _ b i j => b.dualBasis_apply_self i j, fun _ _ _ => rfl,
    fun h U => by
      have : Module.Finite K V := h
      exact Subspace.finrank_add_finrank_dualAnnihilator_eq U⟩

end Math3.Solutions.A2

end
```
-/

/-!
## Ch04Invariant

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch04Invariant.lean)

```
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
```
-/

/-!
## Ch05Polynomials

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch05Polynomials.lean)

```
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Math3.Core

section


namespace Math3.Exercises.A2

 

@[book "exr:minp-lean"]
def MinpLean : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℚ,
    A ^ 2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Math3.Exercises.A2 Polynomial

 

@[book "exr:minp-lean"]
theorem minpLean : MinpLean := by
  intro A
  have h := A.aeval_self_charpoly
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  exact h

end Math3.Solutions.A2

end
```
-/

/-!
## Ch06Jordan

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch06Jordan.lean)

```
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Math3.Core

section


namespace Math3.Exercises.A2

 
def jorN3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 0]

 

@[book "exr:jor-lean"]
def JorLean : Prop :=
  jorN3 ^ 3 = 0 ∧ jorN3 ^ 2 ≠ 0

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Math3.Exercises.A2

 

@[book "exr:jor-lean"]
theorem jorLean : JorLean := by
  have h2 : jorN3 ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jorN3, sq, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · rw [pow_succ, h2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jorN3, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [h2]
    intro h
    have := congrFun (congrFun h 0) 2
    simp at this

end Math3.Solutions.A2

end
```
-/

/-!
## Ch07Rational

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch07Rational.lean)

```
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Math3.Core

section


namespace Math3.Exercises.A2

open Polynomial

 

@[book "exr:rcf-lean"]
def RcfLean : Prop :=
  ∀ a₀ a₁ : ℚ, (!![0, -a₀; 1, -a₁] : Matrix (Fin 2) (Fin 2) ℚ).charpoly = X ^ 2 + C a₁ * X + C a₀

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Polynomial Math3.Exercises.A2

 

@[book "exr:rcf-lean"]
theorem rcfLean : RcfLean := by
  intro a₀ a₁
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp

end Math3.Solutions.A2

end
```
-/

/-!
## Ch08Complex

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch08Complex.lean)

```
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Math3.Core

section


namespace Math3.Exercises.A2

open scoped InnerProductSpace

 

@[book "exr:cip-polarization-real"]
def CipPolarizationReal : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E),
    ⟪u, v⟫_ℝ = (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4

 


 

def CipKernelRange : Prop :=
  ∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (T : V →ₗ[ℂ] W),
    LinearMap.ker (LinearMap.adjoint T ∘ₗ T) = LinearMap.ker T

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open scoped InnerProductSpace
open Math3.Exercises.A2

 

@[book "exr:cip-polarization-real"]
theorem cipPolarizationReal : CipPolarizationReal := by
  intro E _ _ u v
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

 

theorem cipKernelRange : CipKernelRange := by
  intro V W _ _ _ _ _ _ T
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    have h' : ⟪T v, T v⟫_ℂ = 0 := by
      rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]
    exact inner_self_eq_zero.mp h'
  · intro h
    rw [h, map_zero]

end Math3.Solutions.A2

end
```
-/

/-!
## Ch09Spectral

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch09Spectral.lean)

```
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Math3.Core

section


namespace Math3.Exercises.A2

 

def SpecNormalPoly : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V), LinearMap.adjoint T * T = T * LinearMap.adjoint T →
    ∀ c : ℂ, LinearMap.adjoint (T - c • 1) * (T - c • 1) =
      (T - c • 1) * LinearMap.adjoint (T - c • 1)

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open scoped ComplexConjugate
open Math3.Exercises.A2

 

theorem specNormalPoly : SpecNormalPoly := by
  intro V _ _ _ T hT c
  have hadj : LinearMap.adjoint (T - c • 1) = LinearMap.adjoint T - conj c • 1 := by
    rw [map_sub, LinearMap.adjoint.map_smulₛₗ]
    congr 2
    exact LinearMap.adjoint_id
  rw [hadj]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hT]
  module

end Math3.Solutions.A2

end
```
-/

/-!
## Ch10Forms

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch10Forms.lean)

```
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
```
-/

/-!
## Ch11Tensor

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch11Tensor.lean)

```
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Math3.Core

section


namespace Math3.Exercises.A2

open scoped TensorProduct Kronecker

 

@[book "exr:tp-lean-finrank"]
def TpLeanFinrank : Prop :=
  Module.finrank ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) = 6

 


 

@[book "exr:tp-lean-trace"]
def TpLeanTrace : Prop :=
  ∀ (R m n : Type) [CommRing R] [Fintype m] [Fintype n] (A : Matrix m m R) (B : Matrix n n R),
    Matrix.trace (A ⊗ₖ B) = Matrix.trace A * Matrix.trace B

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open scoped TensorProduct Kronecker
open Math3.Exercises.A2

 

@[book "exr:tp-lean-finrank"]
theorem tpLeanFinrank : TpLeanFinrank := by
  rw [TpLeanFinrank, Module.finrank_tensorProduct, Module.finrank_fin_fun,
    Module.finrank_fin_fun]

 

@[book "exr:tp-lean-trace"]
theorem tpLeanTrace : TpLeanTrace := by
  intro R m n _ _ _ A B
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

end Math3.Solutions.A2

end
```
-/

/-!
## Ch12Exterior

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A2/Ch12Exterior.lean)

```
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Math3.Core

section


namespace Math3.Exercises.A2

 

@[book "exr:wedge-lean-finrank"]
def WedgeLeanFinrank : Prop :=
  Module.finrank ℚ (⋀[ℚ]^2 (Fin 4 → ℚ)) = 6

 


 

@[book "exr:wedge-lean-dependent"]
def WedgeLeanDependent : Prop :=
  ∀ (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M [⋀^Fin 3]→ₗ[ℚ] N) (v : Fin 3 → M), ¬LinearIndependent ℚ v → f v = 0

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Math3.Exercises.A2

 

@[book "exr:wedge-lean-finrank"]
theorem wedgeLeanFinrank : WedgeLeanFinrank := by
  rw [WedgeLeanFinrank, exteriorPower.finrank_eq, Module.finrank_fin_fun]
  rfl

 

@[book "exr:wedge-lean-dependent"]
theorem wedgeLeanDependent : WedgeLeanDependent := by
  intro M N _ _ _ _ f v h
  exact f.map_linearDependent v h

end Math3.Solutions.A2

end
```
-/
