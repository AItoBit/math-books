import F24Lab.Twice
import F24Lab.Pair

namespace F24Lab

theorem combined (m n : Nat) :
    step (step n) + (step m + step n) = (n + 2) + (m + n + 2) := by
  rw [doubleStep, pairSum]

end F24Lab
