# Verify Semidefinite Programming and Sums of Squares

The complete formal development is in [C32.lean](../C32.lean). The module imports Lean 4.36.0's standard library. Its Verso documentation and executable proofs share one source. The separate site generator has its own pinned Verso dependencies.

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

* The first two parts work with integer displacements and explicit scales. For instance, the attainment and gap examples keep the denominators in their signatures. The rounding threshold in Chapter 30 applies to the stated triangle problem.
* The polynomial development checks rational data. The Motzkin obstruction rules out a Gram certificate on four specified monomials. The multiplier identity and its exceptional case then prove nonnegativity on every rational pair.
* The Boolean development tests integer-valued functions on assignments, and a level counts the degree of square roots. The signed witness has mass 16. Its nonnegative readings on affine squares and its negative reading on a particular quadratic square are compatible.
* The audit checks statement order, source identity and theorem dependencies. Comparing a mathematical sentence to the type of a Lean theorem requires mathematical judgment. Research readings and the separate Python implementation of the experiments are outside the theorem list.

An example client can import C32 and refer to C32.coneGramIff, C32.coneSelfDual, C32.sdGap, C32.sdThreshold, C32.sosMotzSign, C32.sosThreshold, C32.moComplete, C32.moNoScale and C32.moManySigned.

The standard dependencies permitted by the verifier are propext, Classical.choice and Quot.sound. An unproved placeholder or a declared extra axiom is rejected. The verifier reads the existing report by default. For a deliberate new edition, rebuild the book audit and then use `python verify.py --write` to refresh the coverage map after reviewing the source changes.
