# C26 · Lean 4 formalization

The default Lake target compiles the [book module](../C26.lean) with 240 checked declarations, the [supplement](C26Lab/Formalization.lean) with 19 additional public theorems, and a [worked import example](C26Lab.lean). The two source modules are separately importable. The project uses Lean 4.36.0 and its standard library. It has no third-party package dependencies.

Chapters 46–48 motivate the finite sign experiment. The supplement constructs the full sign ensemble by coordinate flips, uses permutation cancellation to prove orthogonality of distinct pair characters, and proves unbiasedness, an exact variance identity and a tail estimate. Entries are integral, with an arbitrary diagonal and a duplicate-free list of strictly upper-triangular pairs. The imported example checks the Chapter 58 census in four dimensions. Analytic concentration theorems and floating-point error models remain separate mathematical inputs.

## Verify

Keep this directory next to the book source. Run these commands inside Lean with the pinned toolchain available.

```sh
lake build
lake env lean Audit.lean
```

In a file in this directory, use the following imports to access both the book and the new proofs. Check the file with `lake env lean YourFile.lean`.

```lean
import C26Lab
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
```

[Supplement axiom report](axioms.txt) · [Book axiom report](../axioms.txt) · [Book proof index](../proofs.md)

The supplemental report lists public theorems in source order. The dependencies of private helpers are included transitively. The audit checks for the standard Lean axioms and detects unfinished proofs through their dependencies. All statements must be read with their actual hypotheses.
