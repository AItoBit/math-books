# Year 4 · Semester 2

Each English textbook pairs the mathematical argument with an executable Lean 4 proof. Start at the study routes on page 5 or choose a chapter from the linked contents. Page 6 explains what the verification covers.

| Course | PDF | Chapters | Numbered results | Exercises | Workshops | Source and offline reader |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| [Algebraic Topology](https://aitobit.github.io/math-books/Study/AlgebraicTopology/) | [222 pages](AlgebraicTopology_Lean4.pdf) | 23 | 186 | 46 | 23 | [Project](AlgebraicTopology_Project.zip) |
| [Functional Analysis](https://aitobit.github.io/math-books/Study/FunctionalAnalysis/) | [151 pages](FunctionalAnalysis_Lean4.pdf) | 16 | 123 | 32 | 16 | [Project](FunctionalAnalysis_Project.zip) |
| [Nonlinear Dynamics and Chaos](https://aitobit.github.io/math-books/Study/NonlinearDynamics/) | [146 pages](NonlinearDynamics_Lean4.pdf) | 15 | 119 | 30 | 15 | [Project](NonlinearDynamics_Project.zip) |
| [Sampling Techniques](https://aitobit.github.io/math-books/Study/SamplingTechniques/) | [113 pages](SamplingTechniques_Lean4.pdf) | 12 | 90 | 24 | 12 | [Project](SamplingTechniques_Project.zip) |

The 518 results include 67 worked examples, 132 exercises and 66 workshops. Each exercise and workshop has a hint and a full solution. Scope notes distinguish general results from computations in a specific model.

## Read and explore

Choose a course title above to open its study page. For offline use, extract a project and open the file ending in `_Study.html` in a browser. Use the chapter selector or search for a topic or Lean name. Practice mode keeps hints, solutions and code collapsed until you choose to see them.

[Review earlier courses](Prerequisites.md)

## Check the proofs

Each archive is an independent project with its own Lean 4.28.0 toolchain and pinned Mathlib dependency. The main Lean module interleaves native Verso documentation with definitions and proofs. Open the extracted project as a separate workspace. Run these commands there.

```sh
lake update
lake exe cache get
python3 verify.py
```

The register in `verification/register.csv` connects PDF pages to Lean names, source lines and axiom dependencies. The archives also include LaTeX, vector figures and the recorded compiler transcripts. The independent projects leave the root website toolchain unchanged.
