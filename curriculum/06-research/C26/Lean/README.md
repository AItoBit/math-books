# C26 · Lean 4 formalization

The project checks 900 [book declarations](../C26.lean) and 1277 public companion theorems with Lean 4.36.0 and the pinned Mathlib measure interface. Companion modules use Std. The verifier extracts the shared enumerations and inequalities directly from the printed source in Chapters 11–13 and checks the generated `C26StdKernel.lean` before building. This lets the companion use the exact statements and proof bodies without importing Mathlib instances from the book. The [correspondence table](Correspondence.md) explains where to look for all 900 numbered arguments. The unnumbered passages are under separate mathematical review. A full semantic review of the book remains open.

| Chapters | Modules | Main question |
| --- | --- | --- |
| 1 | [Query](C26Lab/Query.lean), [Design](C26Lab/Design.lean), [Risk](C26Lab/Risk.lean) | What can a solver infer from an adaptive history on an actual input? |
| 2–5 | [Fit](C26Lab/Fit.lean), [Scale](C26Lab/Scale.lean), [Energy](C26Lab/Energy.lean), [Angles](C26Lab/Angles.lean) | Which error does a squared residual control? |
| 6–7 | [Transfer](C26Lab/Transfer.lean) | What improves a first-order comparison to a sharp second-order guarantee? |
| 8–10 | [Fourth](C26Lab/Fourth.lean), [Median](C26Lab/Median.lean), [Tilt](C26Lab/Tilt.lean) | Which moments and tail estimates are needed for a confidence guarantee? |
| 11–12 | [Locations](C26Lab/Locations.lean), [Nets](C26Lab/Nets.lean) | How do distance tests differ from a guarantee on every direction? |
| 13 | [Binary](C26Lab/Binary.lean) | How do finite sign averages yield an exponential lower-tail bound? |
| 14–15 | [Walsh](C26Lab/Walsh.lean), [Deviation](C26Lab/Deviation.lean) | Which conditioning is needed after the randomized orthogonal transform? |
| 16–18 | [Sensitivity](C26Lab/Sensitivity.lean) | Which rows carry information that cannot be recovered after deletion? |
| 19–21 | [Sampling](C26Lab/Sampling.lean), [Coverage](C26Lab/Coverage.lean) | When does a sample cover every direction yet distort some of them? |
| 22 | [Dimension](C26Lab/Dimension.lean), [Leverage](C26Lab/Leverage.lean) | When is a right map safe to use on estimated scores? |
| 23–24 | [Slope](C26Lab/Slope.lean) | When does averaging worker fits leave a persistent bias? Proposition 23.5 in the book gives the almost sure limits. |
| 25–28 | [Refine](C26Lab/Refine.lean), [Ridge](C26Lab/Ridge.lean) | How much prediction error is compatible with the measured gradient? |
| 29–30 | [Projection](C26Lab/Projection.lean) | How does a common cost offset change an inexact search? |
| 31–32 | [Range](C26Lab/Range.lean) | Which approximations minimize the operator norm? How does a right inverse control leakage? |
| 33–34 | [Tails](C26Lab/Tails.lean) | When does one sign column leave a large spectral error? Which inverse moments does a Gaussian analysis need? |
| 35–36 | [Powers](C26Lab/Powers.lean) | Which polynomial samples can be recovered from a block Krylov history? |
| 37–38 | [Truncation](C26Lab/Truncation.lean) | Which direction forces the spectral error of a rank-constrained competitor? |
| 39–40 | [Columns](C26Lab/Columns.lean) | Why does minimality hold even for a singular sampled Gram matrix? |
| 41–42 | [Holdout](C26Lab/Holdout.lean) | When does the optimal integer width fall outside the tested grid? |
| 43 | [CoreSketch](C26Lab/CoreSketch.lean) | Can two designs with the same product of moment factors exchange places? |
| 44 | [Validation](C26Lab/Validation.lean) | How does the concentration of energy affect the probe count? |
| 45 | [Stopping](C26Lab/Stopping.lean) | How does choosing a certificate from many alter the risk bound? |
| 46–48, 58 | [Trace](C26Lab/Trace.lean), [Probes](C26Lab/Probes.lean), [Formalization](C26Lab/Formalization.lean) | What is identifiable from quadratic measurements and how variable is a sign estimate? |

Chapters 46–48 motivate the finite sign experiment. The supplement constructs the full sign ensemble by coordinate flips, uses permutation cancellation to prove orthogonality of distinct pair characters, and proves unbiasedness, an exact variance identity and a tail estimate. Entries are integral, with an arbitrary diagonal and a duplicate-free list of strictly upper-triangular pairs. The imported example checks the Chapter 58 census in four dimensions. Analytic concentration theorems and floating-point error models remain separate mathematical inputs.

## Reading four arguments in Lean

### Estimating a coefficient from a sampled row

Start with Chapter 23. Let the first row occur with probability 3/4. The local fits are +1 and −1. With two draws, both first has probability 9/16, both second has probability 1/16 and the two mixed orders together have probability 6/16. The local average on a mixed order is zero. Pooling first gives a coefficient of −1/2 there because the rarer row receives three times as much weight. Thus the local mean is 8/16. The pooled mean is 8/16 − 3/16 = 5/16.

Compare [Slope.two_draw_example](C26Lab/Slope.lean) with the [exact census](../Experiment/pooled_fit.json). The census keeps the signs of the fitted coefficients. Squaring them before averaging would hide which response was favored. In [rsStrongLaw](../C26.lean), search for the line beginning with “filter_upwards”. All four limits are evaluated on a single event of probability one. This matters when comparing estimators on the same stream. The theorem supplies no confidence interval at a prescribed sample count.

### Interpreting a measured gradient

Read [Ridge.indistinguishable and Ridge.strict_reading](C26Lab/Ridge.lean) together. The former attains a sharp ceiling using only the gain assumptions. The latter constructs an actual scalar design and a sketch for which the squared gain exceeds one half. At the same displayed gradient, one iterate has prediction error squared 784/25 and another has 2401/100. Compare each with thirty before looking at the sufficient bound. Even the stronger design assumptions leave the two cases on opposite sides.

### Comparing quadratic forms and relative losses

In [Columns.negative](C26Lab/Columns.lean), the matrix with first row (2,1) and second row (1,0) is twice the symmetrized projection. On (1,−2) its quadratic form is −2, hence the symmetrized projection itself gives −1. Doubling avoids division without affecting the sign.

In [CoreSketch.tilted](C26Lab/CoreSketch.lean), the expression for a pure outside block of energy e is (1+αβ)e. At α = β = 2 this equals 5e even for e = 0. For a strict comparison or a ratio of losses, impose e > 0 as in CoreSketch.paired. At zero energy both sides vanish.

### Selecting an allocation or a certificate

[Holdout.best_split](C26Lab/Holdout.lean) compares all feasible integer widths. The objective value 85/27 at width 18 is a bound on the loss factor. The calculation does not predict the width minimizing the measured loss on any particular stream.

[Stopping.unique_acceptance](C26Lab/Stopping.lean) takes the analyst's choice into account. On tape x the sole report below the positive error is the one indexed by x. Each fixed index is wrong once. A selector accepting that report is wrong on every tape. The later finite-history argument instead requires a conditional guarantee at each stage. The resulting statement is uniform over finite horizons. Passing to an infinite sequence of tests needs an additional measure argument.

## Verify

Keep this directory next to the book source. Run `lake exe cache get Mathlib.Algebra.Polynomial.Eval.Degree Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Analysis.Convex.Integral Mathlib.Analysis.Convex.Jensen Mathlib.Analysis.Convex.Mul Mathlib.Analysis.InnerProductSpace.Adjoint Mathlib.Analysis.InnerProductSpace.Basic Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Analysis.InnerProductSpace.Projection.Basic Mathlib.Analysis.Normed.Operator.Basic Mathlib.Analysis.SpecialFunctions.Arcosh Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse Mathlib.LinearAlgebra.Span.Basic Mathlib.MeasureTheory.Constructions.BorelSpace.Order Mathlib.RingTheory.Polynomial.Chebyshev Mathlib.Tactic.NormNum Mathlib.Topology.DenseEmbedding Mathlib.Probability.Independence.Integration Mathlib.Probability.Distributions.Gaussian.Multivariate Mathlib.Probability.StrongLaw Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar Mathlib.Analysis.InnerProductSpace.Rayleigh Mathlib.Analysis.InnerProductSpace.Positive Mathlib.Analysis.Normed.Module.Normalize Mathlib.Tactic.FunProp Mathlib.Analysis.SpecialFunctions.Integrals.Basic` and then `python verify.py` here with Python 3.10 or newer. The script rebuilds the modules, checks the order of the statements, arguments and inline proofs, and compares both fresh axiom reports with the recorded dependencies. It checks the names in the comparison table. Reading the mathematical statements is still necessary to assess coverage. Use `python verify.py --write` to regenerate the audit files after a reviewed change to the companion sources.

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

The matrix Chernoff proof uses the attributed [Golden–Thompson support modules](../ATLAS/README.md). Lake builds them from the book directory, and the book audit checks their axiom dependencies through the real transfer theorem.

## Checking the unnumbered arguments

Find the paragraph in [passages.tsv](passages.tsv). Match its first column to the row in [background.tsv](background.tsv). The row gives the declaration names, the scope of the comparison and the original text. The 112 rows labelled **partial** require further work. See the [counts](passages.json) and [sources](references.json).

The [book](definitions.json) and [companion](lab-definitions.json) definition checks are separate from the theorem reports. After building the modules, run `lake env lean LabDefinitions.lean` for the [companion queries](LabDefinitions.lean).
