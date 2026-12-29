import X12
import X12Lab.Formalization

set_option warningAsError true

open X12.Formalization

-- In the A variable the top t-degree term of the positive
-- trefoil occurs at exponent -16. Its mirror has coefficient zero there.
example :
    jones trefoil (-16) = -1 ∧
    jones (trefoil.map flip) (-16) = 0 := by
  rw [mirror_jones, reflect, trefoil_formula, trefoil_formula]
  decide
