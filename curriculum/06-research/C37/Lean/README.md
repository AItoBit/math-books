# Verify Reinforcement Learning

The complete formal development is in [C37.lean](../C37.lean). The module imports Lean 4.36.0's standard library. Its Verso documentation and executable proofs share one source. The separate site generator has its own pinned Verso dependencies.

From this directory, with Lean 4.36.0, Lake and Python 3.10 or newer on the path, run

```sh
python verify.py
```

The verifier checks the edition hash and the order of all numbered statements, arguments and theorem declarations. It builds the module, runs [Audit.lean](Audit.lean) against it, checks each axiom report against the allowed standard dependencies and compares the result with [coverage.json](coverage.json). No Python packages are required. To inspect the Lean output directly, run

```sh
lake build
lake env lean Audit.lean
```

The [proof index](../proofs.md) gives the mathematical statements and the source locations. The map includes 130 exercises with solutions and 130 other results, four results per mathematical chapter. Chapter 66 is a reading guide and index.

## Reading a claim

* Finite-horizon optimality uses finite lotteries and finite nonempty menus. The simulation bound specifies an explicit coupling of transitions and an equality of mean rewards on its exceptional branch.
* Discounted comparison uses a maximum principle and supplied policy equations. Look for the Peak assumption and for witnesses of discounted occupancy. The concrete two-state model supplies both policy evaluations.
* Temporal-difference identities use recorded predictions. Replay guarantees depend on a pathwise residual tolerance at a reference table, gain bounds and coverage by updates. They do not imply almost sure convergence for arbitrary stochastic data.
* The final minimax theorem compares two fixed laws over common episode outcomes under independent interval constraints. A policy coin is tossed once per episode. The single-test decision inspects one exact payoff chosen deterministically before deployment.
* The audit checks statement order, source identity and theorem dependencies. Comparing a mathematical sentence to the type of a Lean theorem requires mathematical judgment. Research readings and the separate Python implementation of the experiments are outside the theorem list.

An example client can import C37 and refer to C37.bpOptimal, C37.bpSharp, C37.dpShortfall, C37.tdForwardBackward, C37.tdStable, C37.offDRBound, C37.offMinimax and C37.offChoose.

The standard dependencies permitted by the verifier are propext, Classical.choice and Quot.sound. An unproved placeholder or a declared extra axiom is rejected. The verifier reads the existing report by default. For a deliberate new edition, rebuild the book audit and then use `python verify.py --write` to refresh the coverage map after reviewing the source changes.

## A second reading of the proofs

The [offline comparison](Guide.html) presents the actual Lean declarations next to all 260 numbered arguments. [Scope notes](scope.tsv) identify the individual hypotheses and conclusions and the PDF page on which each problem begins. The [generator](guide.py) checks the identifiers against the proof map and verifies that each page belongs to its chapter. The page numbers were read from the illustrated PDF. When the layout changes, refresh them before regenerating the guide.

The four companion modules import the same C37 book. Their 68 additional theorems have a separate [machine-generated audit](SeminarAudit.lean) and [dependency report](seminar-axioms.txt). Running the main verification command checks both groups, including the file hashes and the generated guide.

| Module | Theorems | Scope |
| --- | ---: | --- |
| [Readings](Seminar/Readings.lean) | 9 | [Representing a finite law by weights](Seminar/Readings.md) |
| [Paths](Seminar/Paths.lean) | 21 | [Trap costs, trace identities, replay and ties](Seminar/Paths.md) |
| [Coins](Seminar/Coins.lean) | 18 | [Menu optimization, optimality witnesses and the 7/16 choice](Seminar/Coins.md) |
| [Census](Seminar/Census.lean) | 20 | [Exact counts and the largest grid gap](Seminar/Census.md) |

The proofs apply to the models and assumptions in their statements. The guide records a mathematical comparison of the numbered statements and their Lean types. Lean checks the formal statements. It does not parse or certify the English prose, external literature, Python implementation or open research questions.
