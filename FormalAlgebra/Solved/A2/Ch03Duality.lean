/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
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
