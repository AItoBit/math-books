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
