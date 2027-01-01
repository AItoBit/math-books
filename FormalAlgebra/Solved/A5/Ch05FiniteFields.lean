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


namespace Math3.Exercises.A5

 

@[book "exr:ffld-lean-generator"]
def FfldLeanGenerator : Prop :=
  (3 : ZMod 7) ^ 6 = 1 ∧ (3 : ZMod 7) ^ 2 ≠ 1 ∧ (3 : ZMod 7) ^ 3 ≠ 1

 


end Math3.Exercises.A5

end

section
namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:ffld-lean-generator"]
theorem ffldLeanGenerator : FfldLeanGenerator := by
  delta FfldLeanGenerator
  decide

end Math3.Solutions.A5

end
