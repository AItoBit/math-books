/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RepresentationTheory.Character
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:indr-lean-char-tensor"]
def IndrLeanCharTensor : Prop :=
  ∀ (k G V W : Type u) [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) (g : G),
      (ρ.tprod σ).character g = ρ.character g * σ.character g

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:indr-lean-char-tensor"]
theorem indrLeanCharTensor : IndrLeanCharTensor.{u} := by
  delta IndrLeanCharTensor
  intro k G V W _ _ _ _ _ _ _ _ ρ σ g
  rw [Representation.char_tensor, Pi.mul_apply]

end Math3.Solutions.A8

end
