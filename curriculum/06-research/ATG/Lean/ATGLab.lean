import ATG
import ATGLab.Formalization

set_option warningAsError true

open ATG.Formalization

-- A uniform estimate admits the candidate, yet no simultaneous
-- assignment of output ranks can meet the two rank assumptions.
example :
    cost triangle shared ≤
      cost triangle firstNet + (4 + 1 + 2) * mass triangle ∧
    ¬ ∃ R, Presentation triangle shared 1 1 proposal R := by
  refine ⟨uniform_test_passes.2, ?_⟩
  rintro ⟨R,h⟩
  exact reject_triangle R h
