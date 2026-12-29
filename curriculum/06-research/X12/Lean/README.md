# X12 · Lean 4 formalization

The default Lake target compiles the [book module](../X12.lean) with 296 checked declarations, the [supplement](X12Lab/Formalization.lean) with 36 additional public theorems, and a [worked import example](X12Lab.lean). The two source modules are separately importable. The project uses Lean 4.36.0 and its standard library. It has no third-party package dependencies.

Chapters 6–14 and 17–20 motivate a formal model of arbitrary signed two-strand braid words. The library proves cancellation, a normal form, detection of writhe by the through coefficient, support bounds, a mirror identity and a Jones skein relation at any position. It distinguishes the trefoil from its mirror. The construction starts with two-strand diagrams in the stated skein convention. It does not claim a classification of general links.

## Verify

Keep this directory next to the book source. Run these commands inside Lean with the pinned toolchain available.

```sh
lake build
lake env lean Audit.lean
```

In a file in this directory, use the following imports to access both the book and the new proofs. Check the file with `lake env lean YourFile.lean`.

```lean
import X12Lab
open X12.Formalization

-- In the A variable the top t-degree term of the positive
-- trefoil occurs at exponent -16. Its mirror has coefficient zero there.
example :
    jones trefoil (-16) = -1 ∧
    jones (trefoil.map flip) (-16) = 0 := by
  rw [mirror_jones, reflect, trefoil_formula, trefoil_formula]
  decide
```

[Supplement axiom report](axioms.txt) · [Book axiom report](../axioms.txt) · [Book proof index](../proofs.md)

The supplemental report lists public theorems in source order. The dependencies of private helpers are included transitively. The audit checks for the standard Lean axioms and detects unfinished proofs through their dependencies. All statements must be read with their actual hypotheses.
