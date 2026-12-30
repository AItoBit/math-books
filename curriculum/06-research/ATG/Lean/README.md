# ATG · Lean 4 formalization

The default Lake target compiles the [book module](../ATG.lean) with 144 checked declarations, the [supplement](ATGLab/Formalization.lean) with 20 additional public theorems, and a [worked import example](ATGLab.lean). The two source modules are separately importable. The project uses Lean 4.36.0 and its standard library. It has no third-party package dependencies.

Chapters 17 and 35–36 motivate a weighted comparison for arbitrary finite lists of cuts and summands. The proof derives an envelope from the actual list, bounds a nonuniform integrated gap, minimizes that gap and gives a finite cutoff and an eventual impossibility result for a fixed saving. The rank stability and presentation bounds are explicit hypotheses. The three-cut example passes the uniform inequality but fails the exact comparison.

## Verify

Keep this directory next to the book source. Run these commands inside Lean with the pinned toolchain available.

```sh
lake build
lake env lean Audit.lean
```

In a file in this directory, use the following imports to access both the book and the new proofs. Check the file with `lake env lean YourFile.lean`.

```lean
import ATGLab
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
```

[Supplement axiom report](axioms.txt) · [Book axiom report](../axioms.txt) · [Book proof index](../proofs.md)

The supplemental report lists public theorems in source order. The dependencies of private helpers are included transitively. The audit checks for the standard Lean axioms and detects unfinished proofs through their dependencies. All statements must be read with their actual hypotheses.
