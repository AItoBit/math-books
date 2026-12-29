# A12 · Lean 4 formalization

The default Lake target compiles the [book module](../A12.lean) with 318 checked declarations, the [supplement](A12Lab/Formalization.lean) with 26 additional public theorems, and a [worked import example](A12Lab.lean). The two source modules are separately importable. The project uses Lean 4.36.0 and its standard library. It has no third-party package dependencies.

Chapters 15–16 and 19 motivate a general theory of integer-valued kernels on finite sets. The library proves associativity, both unit laws, independence of enumeration and transport under bijections. For an arbitrary forgetful map it derives a panel formula with varying fiber sizes. Assuming uniform fibers of size q + 1, it proves the Hecke relation T² = (q − 1)T + qI. The input is a finite map and its fiber count. Construction of a flag variety over a finite field is outside this statement.

## Verify

Keep this directory next to the book source. Run these commands inside Lean with the pinned toolchain available.

```sh
lake build
lake env lean Audit.lean
```

In a file in this directory, use the following imports to access both the book and the new proofs. Check the file with `lake env lean YourFile.lean`.

```lean
import A12Lab
open A12.Formalization

-- Six flags split into two panels of three. This tests the
-- q = 2 relation for all pairs, not just a chosen matrix entry.
example :
    let p := fun x : Fin 6 => x.val % 2
    conv (fin 6) (adjacent p) (adjacent p) =
      fun x z => (2 - 1) * adjacent p x z + 2 * diagonal x z := by
  exact hecke_relation (fin 6) (fun x => x.val % 2) 2 (by decide)
```

[Supplement axiom report](axioms.txt) · [Book axiom report](../axioms.txt) · [Book proof index](../proofs.md)

The supplemental report lists public theorems in source order. The dependencies of private helpers are included transitively. The audit checks for the standard Lean axioms and detects unfinished proofs through their dependencies. All statements must be read with their actual hypotheses.
