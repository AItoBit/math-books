import F24Lab.Step

namespace F24Lab

theorem doubleStep (n : Nat) : step (step n) = n + 2 := by
  rfl

end F24Lab
