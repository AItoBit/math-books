# F24 · A diamond of Lean imports

This is the runnable project for Chapters 90–92 of *Large-Scale Formalization*. The checked-in files describe the first, successful build. All experiments below are changes to a copy. The original project remains usable.

## Start with a clean copy

Use Lean 4.36.0 and the Lake binary from that toolchain. The project requires no external packages. With the toolchain already installed it can be built offline. Run the commands from this directory, independent of any surrounding Lake project.

```sh
lean --version
lake --version
lake build
lake build
```

The library target is F24Lab. Its root imports F24Lab.Twice and F24Lab.Pair. Each of those imports F24Lab.Step. The root theorem combines one result from each branch. In a fresh copy with no .lake directory, the first run here reported built modules for the four nodes. The next reported success without individual build messages.

## Replay the edits

1. Add the following declaration to F24Lab/Twice.lean immediately before the closing namespace command. Keep it for the remainder of the experiment.

```lean
theorem exampleFive : step (step 3) = 5 := doubleStep 3
```

Run `lake build`. In the test run, the module build messages named F24Lab.Twice and F24Lab.

2. In F24Lab/Step.lean replace the definition and its proof together. Keep the namespace commands.

```lean
def step (n : Nat) : Nat := 1 + n

theorem step_spec (n : Nat) : step n = n + 1 := by
  exact Nat.add_comm 1 n
```

Run `lake build`. A failure in F24Lab.Twice is expected at this intermediate point. Its use of reflexivity for a variable input relies on the previous computation rule. F24Lab.Pair still compiles. Check that branch separately with `lake build F24Lab.Pair`. A successful branch build alone does not establish that the root builds.

3. Change the proof of doubleStep in F24Lab/Twice.lean to the following version.

```lean
theorem doubleStep (n : Nat) : step (step n) = n + 2 := by
  rw [step_spec, step_spec]
```

Run `lake build` again. In the test run, the repaired branch and root built successfully. Keep the public statement unchanged throughout.

## Inspect the result

Create a temporary Probe.lean beside lakefile.toml with these commands and run `lake env lean Probe.lean` after a successful full build.

```lean
import F24Lab
#check F24Lab.doubleStep
#check F24Lab.pairSum
#print axioms F24Lab.combined
```

The initial and repaired versions both reported propext and Quot.sound for the root theorem. This checks the dependencies of a particular proof. It says nothing about the completeness of the import graph as a model of all possible build inputs.

The experiment used Lean 4.36.0 and Lake 5.0.0-src+611c117 on Windows. Log order, formatting and cached work can vary. The significant observations are the successful baseline, the selective failure when the base changes, the successful independent branch and the full build after repair.
