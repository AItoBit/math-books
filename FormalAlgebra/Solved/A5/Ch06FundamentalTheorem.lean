/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.FieldTheory.Galois.Basic
import Math3.Core

section


universe u

namespace Math3.Exercises.A5

 

@[book "exr:ftgt-lean-card-aut"]
def FtgtLeanCardAut : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
    Module.finrank K L = 6 → Nat.card (L ≃ₐ[K] L) = 6

 


end Math3.Exercises.A5

end

section
universe u

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:ftgt-lean-card-aut"]
theorem ftgtLeanCardAut : FtgtLeanCardAut.{u} := by
  delta FtgtLeanCardAut
  intro K L _ _ _ _ _ h
  rw [IsGalois.card_aut_eq_finrank, h]

end Math3.Solutions.A5

end
