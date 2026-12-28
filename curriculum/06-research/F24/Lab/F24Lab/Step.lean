namespace F24Lab

def step (n : Nat) : Nat := n + 1

theorem step_spec (n : Nat) : step n = n + 1 := by
  rfl

end F24Lab
