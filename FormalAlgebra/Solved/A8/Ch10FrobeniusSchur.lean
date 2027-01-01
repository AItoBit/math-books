/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Math3.Core

section


namespace Math3.Exercises.A8

 

@[book "exr:fsi-lean-quaternion"]
def FsiLeanQuaternion : Prop :=
  ∀ i : ZMod (2 * 2),
    orderOf (QuaternionGroup.xa (n := 2) i) = 4 ∧
      QuaternionGroup.xa (n := 2) i ^ 2 = QuaternionGroup.a 2

 


end Math3.Exercises.A8

end

section
namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:fsi-lean-quaternion"]
theorem fsiLeanQuaternion : FsiLeanQuaternion := by
  delta FsiLeanQuaternion
  intro i
  exact ⟨QuaternionGroup.orderOf_xa i, QuaternionGroup.xa_sq i⟩

end Math3.Solutions.A8

end
