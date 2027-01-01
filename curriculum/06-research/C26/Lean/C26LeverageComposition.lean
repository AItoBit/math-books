import Std

set_option warningAsError true

namespace C26.LeverageComposition

/-! Chapter 22. Integer-scaled certificates for relative row-norm estimates.
All quantities are nonnegative. Denominators are represented by factors,
so no division or rounding is used in the certificates. -/

/-- Compose two lower relative bounds with arbitrary nonnegative factors. -/
theorem compose_lower (a b c d x y z : Nat)
    (first : a*x ≤ b*y) (second : c*y ≤ d*z) :
    (c*a)*x ≤ (b*d)*z := by
  calc
    (c*a)*x = c*(a*x) := Nat.mul_assoc _ _ _
    _ ≤ c*(b*y) := Nat.mul_le_mul_left c first
    _ = b*(c*y) := by ac_rfl
    _ ≤ b*(d*z) := Nat.mul_le_mul_left b second
    _ = (b*d)*z := (Nat.mul_assoc _ _ _).symm

/-- Compose two upper bounds in the same orientation. -/
theorem compose_upper (a b c d x y z : Nat)
    (first : b*y ≤ a*x) (second : d*z ≤ c*y) :
    (b*d)*z ≤ (a*c)*x := by
  calc
    (b*d)*z = b*(d*z) := Nat.mul_assoc _ _ _
    _ ≤ b*(c*y) := Nat.mul_le_mul_left b second
    _ = c*(b*y) := by ac_rfl
    _ ≤ c*(a*x) := Nat.mul_le_mul_left c first
    _ = (a*c)*x := by ac_rfl

/-- The two one-third distortions give the constants one half and two.
Here x is leverage, y the transformed squared row norm, and z the
second sketch's squared row norm, all on the same integer scale. -/
theorem safe_weights (x y z : Nat)
    (lower₁ : 3*x ≤ 4*y) (upper₁ : 2*y ≤ 3*x)
    (lower₂ : 2*y ≤ 3*z) (upper₂ : 3*z ≤ 4*y) :
    x ≤ 2*z ∧ z ≤ 2*x := by
  have lo : 2*(3*x) ≤ 4*(3*z) :=
    Nat.le_trans (Nat.mul_le_mul_left 2 lower₁) (by
      calc
        2*(4*y) = 4*(2*y) := by ac_rfl
        _ ≤ 4*(3*z) := Nat.mul_le_mul_left 4 lower₂)
  have hi : 2*(3*z) ≤ 4*(3*x) := by
    calc
      2*(3*z) ≤ 2*(4*y) := Nat.mul_le_mul_left 2 upper₂
      _ = 4*(2*y) := by ac_rfl
      _ ≤ 4*(3*x) := Nat.mul_le_mul_left 4 upper₁
  omega

/-- A zero leverage row remains zero under the upper certificate. -/
theorem zero_weight (z : Nat) (h : z ≤ 2*0) : z = 0 := by omega

/-- The lower endpoint is attained at x=4, y=3, z=2. -/
theorem lower_sharp :
    3*4 ≤ 4*3 ∧ 2*3 ≤ 3*4 ∧ 2*3 ≤ 3*2 ∧ 3*2 ≤ 4*3 ∧
      2*2 = 4 := by decide

/-- The upper endpoint is attained at x=2, y=3, z=4. -/
theorem upper_sharp :
    3*2 ≤ 4*3 ∧ 2*3 ≤ 3*2 ∧ 2*3 ≤ 3*4 ∧ 3*4 ≤ 4*3 ∧
      4 = 2*2 := by decide

#print axioms compose_lower
#print axioms compose_upper
#print axioms safe_weights
#print axioms zero_weight
#print axioms lower_sharp
#print axioms upper_sharp

end C26.LeverageComposition
