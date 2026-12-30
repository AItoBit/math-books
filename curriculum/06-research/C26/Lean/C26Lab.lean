import C26Lab.Formalization
import C26Lab.Query
import C26Lab.Design
import C26Lab.Risk
import C26Lab.Fit
import C26Lab.Scale
import C26Lab.Energy
import C26Lab.Angles
import C26Lab.Transfer
import C26Lab.Fourth
import C26Lab.Median
import C26Lab.Tilt
import C26Lab.Dimension
import C26Lab.Leverage
import C26Lab.Probes
import C26Lab.Trace
import C26Lab.Locations
import C26Lab.Nets
import C26Lab.Binary
import C26Lab.Walsh
import C26Lab.Deviation
import C26Lab.Sensitivity
import C26Lab.Sampling
import C26Lab.Coverage
import C26Lab.Slope
import C26Lab.Refine
import C26Lab.Ridge
import C26Lab.Projection
import C26Lab.Range
import C26Lab.Tails
import C26Lab.Powers
import C26Lab.Truncation
import C26Lab.Columns
import C26Lab.Holdout
import C26Lab.CoreSketch
import C26Lab.Validation
import C26Lab.Stopping

set_option warningAsError true

open C26.Formalization

-- The probe census of Chapter 58. Products on the three
-- active edges have weights 6, 3 and 2.
example :
    let d := fun i : Nat =>
      if i = 0 then (10 : Int) else if i = 1 then 5
      else if i = 2 then 2 else 1
    let w := fun e : Edge =>
      if e.j = 1 then (6 : Int) else if e.i = 0 then 3 else 2
    let zs := ensemble [0,1,2,3]
    let f := probe [0,1,2,3] triangle d w
    total zs f = 16*18 ∧
    total zs (fun z => (f z - 18)^2) = 16*196 := by
  decide
