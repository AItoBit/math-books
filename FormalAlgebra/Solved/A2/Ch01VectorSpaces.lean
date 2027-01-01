/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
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
