import A12
import A12Lab.Formalization

set_option warningAsError true

open A12.Formalization

-- Six flags split into two panels of three. This tests the
-- q = 2 relation for all pairs, not just a chosen matrix entry.
example :
    let p := fun x : Fin 6 => x.val % 2
    conv (fin 6) (adjacent p) (adjacent p) =
      fun x z => (2 - 1) * adjacent p x z + 2 * diagonal x z := by
  exact hecke_relation (fin 6) (fun x => x.val % 2) 2 (by decide)
