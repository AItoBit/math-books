# C26 · Lean 4 formalization

The project checks 240 [book declarations](../C26.lean) and 329 public companion theorems with Lean 4.36.0 and the standard library. The [correspondence table](Correspondence.md) explains where to look for 48 of the numbered arguments. For the remaining 192, the combination of English and inline Lean needs a separate review before claiming full formal coverage.

| Chapters | Modules | Main question |
| --- | --- | --- |
| 1 | [Query](C26Lab/Query.lean), [Design](C26Lab/Design.lean), [Risk](C26Lab/Risk.lean) | What can a solver infer from an adaptive history on an actual input? |
| 2–5 | [Fit](C26Lab/Fit.lean), [Scale](C26Lab/Scale.lean), [Energy](C26Lab/Energy.lean), [Angles](C26Lab/Angles.lean) | Which error does a squared residual control? |
| 6–7 | [Transfer](C26Lab/Transfer.lean) | What improves a first-order comparison to a sharp second-order guarantee? |
| 8–10 | [Fourth](C26Lab/Fourth.lean), [Median](C26Lab/Median.lean), [Tilt](C26Lab/Tilt.lean) | Which moments and tail estimates are needed for a confidence guarantee? |
| 22 | [Dimension](C26Lab/Dimension.lean), [Leverage](C26Lab/Leverage.lean) | When is a right map safe to use on estimated scores? |
| 46–48, 58 | [Trace](C26Lab/Trace.lean), [Probes](C26Lab/Probes.lean), [Formalization](C26Lab/Formalization.lean) | What is identifiable from quadratic measurements and how variable is a sign estimate? |

Chapters 46–48 motivate the finite sign experiment. The supplement constructs the full sign ensemble by coordinate flips, uses permutation cancellation to prove orthogonality of distinct pair characters, and proves unbiasedness, an exact variance identity and a tail estimate. Entries are integral, with an arbitrary diagonal and a duplicate-free list of strictly upper-triangular pairs. The imported example checks the Chapter 58 census in four dimensions. Analytic concentration theorems and floating-point error models remain separate mathematical inputs.

## Verify

Keep this directory next to the book source. Run `python verify.py` here with Python 3.10 or newer. The script rebuilds the modules, checks the order of the statements, arguments and inline proofs, and compares both fresh axiom reports with the recorded dependencies. It checks the names in the comparison table. Reading the mathematical statements is still necessary to assess coverage. Use `python verify.py --write` to regenerate the audit files after a reviewed change to the companion sources.

To inspect the Lean reports directly, run the following commands.

```sh
lake build
lake env lean BookAudit.lean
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
