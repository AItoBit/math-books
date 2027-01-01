/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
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
