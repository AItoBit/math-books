# Verify Mathematics and Machine Learning

The complete formal development is in [X13.lean](../X13.lean). The module imports Lean 4.36.0's standard library. Its Verso documentation and executable proofs share one source. The separate site generator has its own pinned Verso dependencies.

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

* [The source](../X13.lean) defines the predicates used by the signatures. For example, cpCoverage assumes a common score table and an exact deletion for each held-out index. cpComputed assumes successful search and a bound on missing loss.
* The archive experiment in Chapter 11 uses fixed information and independent validation. The prediction strategy that compares mistake-tree depths in Chapter 22 is noncomputable on arbitrary observation types. The formal theorem is an existence and performance statement.
* Theorems concern the explicit finite models in the text. Literature outside those models, the provenance of data and the behavior of a separate machine implementation are outside the proof obligations. Reviewing the meaning of a natural-language statement against a signature requires mathematical judgment. The program checks the correspondence and kernel dependencies.

An example client can import X13 and refer to X13.riskBinaryRate, X13.olExceptions, X13.netCausal, X13.cpCoverage, X13.cpUniform, X13.cpComputed and X13.cpFeedback.

The standard dependencies permitted by the verifier are propext, Classical.choice and Quot.sound. An unproved placeholder or a declared extra axiom is rejected. The verifier reads the existing report by default. For a deliberate new edition, rebuild the book audit and then use `python verify.py --write` to refresh the coverage map after reviewing the source changes.
