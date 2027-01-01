/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Math3.Core

section


universe u

namespace Math3.Exercises.A5

 

@[book "exr:fext-lean-tower"]
def FextLeanTower : Prop :=
  ∀ (F K L : Type u) [Field F] [Field K] [Field L] [Algebra F K] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L], Module.finrank F K = 2 → Module.finrank K L = 3 →
      Module.finrank F L = 6

 


end Math3.Exercises.A5

end

section
universe u

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:fext-lean-tower"]
theorem fextLeanTower : FextLeanTower.{u} := by
  delta FextLeanTower
  intro F K L _ _ _ _ _ _ _ h1 h2
  rw [← Module.finrank_mul_finrank F K L, h1, h2]

end Math3.Solutions.A5

end
