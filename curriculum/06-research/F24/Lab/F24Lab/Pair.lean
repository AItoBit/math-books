import F24Lab.Step

namespace F24Lab

theorem pairSum (m n : Nat) : step m + step n = m + n + 2 := by
  rw [step_spec, step_spec]
  omega

end F24Lab
