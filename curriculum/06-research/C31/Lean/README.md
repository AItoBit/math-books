# C31 · Lean 4 formalization

The default Lake target compiles the [book module](../C31.lean) with 272 checked declarations, the supplemental library with 30 additional public theorems, and a [worked import example](C31Lab.lean). The source modules are separately importable. The project uses Lean 4.36.0 and its standard library. It has no third-party package dependencies.

[Finite-horizon proofs](C31Lab/Formalization.lean) cover signed integer potentials, projection and mirror comparisons, variable weights, error budgets and consequences for the best, mean and last gaps under their respective assumptions. The four-step example runs the comparison through to an explicit bound.

[The one-step certificate](C31Lab/Certificate.lean) checks the Gram identity of Chapter 62 and derives the bound from three scaled interpolation inequalities and a list of coordinate rows. It covers a rational step between zero and three halves, including the endpoint and equality data for the clipped and quadratic examples. The analytic reduction to these finite hypotheses and the interpretation of the integer scaling are given in the text.

## Verify

Keep this directory next to the book source. Run these commands inside Lean with the pinned toolchain available.

```sh
lake build
lake env lean Audit.lean
```

In a file in this directory, use the following imports to access both the book and the new proofs. Check the file with `lake env lean YourFile.lean`.

```lean
import C31Lab
open C31.Formalization

example : 2*payment toy 4 ≤ budget toy 4 := toy_valid.mean

open C31.Certificate

example (v : List Row) (a b : Int)
    (h : Fits 3 2 a b (gram v)) : 8*b ≤ (gram v).xx :=
  three_halves v a b h
```

[Supplement axiom report](axioms.txt) · [Book axiom report](../axioms.txt) · [Book proof index](../proofs.md)

The supplemental report lists public theorems in source order. The dependencies of private helpers are included transitively. The audit checks for the standard Lean axioms and detects unfinished proofs through their dependencies. All statements must be read with their actual hypotheses.
