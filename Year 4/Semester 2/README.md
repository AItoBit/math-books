# Year 4 · Semester 2

[Live Mathlib courses](#live-mathlib-courses) · [Complete chapter index](../../CHAPTERS.md)

[Year 4](../README.md) · [Earlier courses](Prerequisites.md) · [Verso library](https://aitobit.github.io/math-books/)

Each English textbook pairs the mathematical argument with an executable Lean 4 proof. Start at the study routes on page 5 or choose a chapter from the linked contents. Page 6 explains what the verification covers.

| Course | PDF | Chapters | Numbered results | Exercises | Workshops | Source and offline reader |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| [Algebraic Topology](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/) | [231 pages](AlgebraicTopology_Lean4.pdf) | 24 | 194 | 48 | 24 | [Project](AlgebraicTopology_Project.zip) |
| [Functional Analysis](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/) | [151 pages](FunctionalAnalysis_Lean4.pdf) | 16 | 123 | 32 | 16 | [Project](FunctionalAnalysis_Project.zip) |
| [Nonlinear Dynamics and Chaos](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/) | [161 pages](NonlinearDynamics_Lean4.pdf) | 15 | 119 | 30 | 15 | [Project](NonlinearDynamics_Project.zip) |
| [Sampling Techniques](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/) | [128 pages](SamplingTechniques_Lean4.pdf) | 13 | 104 | 26 | 13 | [Project](SamplingTechniques_Project.zip) |

The numbered results include worked examples, exercises and workshops. Each exercise and workshop has a hint and a full solution. Scope notes distinguish general results from computations in a specific model.

## Read and explore

Extract a project and open the file ending in `_Study.html` in a browser. Use the chapter selector or search for a topic or Lean name. Practice mode keeps hints, solutions and code collapsed until you choose to see them.

## Check the proofs

Each project pins its Mathlib revision. Algebraic Topology and Sampling Techniques use Lean 4.36.0 and match their live proof sources. Use the toolchain pinned in each project. The main Lean module interleaves native Verso documentation with definitions and proofs. Open the extracted project as a separate workspace. Run these commands there.

```sh
lake update
lake exe cache get
python3 verify.py
```

The register in `verification/register.csv` connects PDF pages to Lean names, source lines and axiom dependencies. The archives include LaTeX and vector figures. The Algebraic Topology checker saves the types and axiom lists locally when run. The independent projects leave the root website toolchain unchanged.


## [Algebraic Topology](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/)

[Read online](https://aitobit.github.io/math-books/read/algebraic-topology/) · [Study mode](https://aitobit.github.io/math-books/study/AlgebraicTopology/) · [PDF](AlgebraicTopology_Lean4.pdf) · [Lean and Verso](../../MathBooks/AlgebraicTopology.lean) · [Proof index](https://aitobit.github.io/math-books/verification/AlgebraicTopology/)

Choose Chapters 2, 3 and 6–9 before Chapter 24 to compare winding on a discrete dial with the continuous circle. For a first homology calculation, start with the wire and the filled triangle in Chapters 10–12.

- [1. Spaces and continuous maps](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=1) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=8) · [Lean](../../MathBooks/AlgebraicTopology.lean#L54)
- [2. Paths and components](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=2) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=17) · [Lean](../../MathBooks/AlgebraicTopology.lean#L256)
- [3. Homotopies of maps and paths](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=3) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=27) · [Lean](../../MathBooks/AlgebraicTopology.lean#L456)
- [4. Inverses up to homotopy](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=4) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=37) · [Lean](../../MathBooks/AlgebraicTopology.lean#L664)
- [5. Retractions and contractions](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=5) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=47) · [Lean](../../MathBooks/AlgebraicTopology.lean#L878)
- [6. The groupoid of paths](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=6) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=58) · [Lean](../../MathBooks/AlgebraicTopology.lean#L1124)
- [7. The fundamental group](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=7) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=66) · [Lean](../../MathBooks/AlgebraicTopology.lean#L1269)
- [8. Simple connectivity](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=8) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=74) · [Lean](../../MathBooks/AlgebraicTopology.lean#L1408)
- [9. Lifts and winding on a cycle](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=9) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=82) · [Lean](../../MathBooks/AlgebraicTopology.lean#L1544)
- [10. Oriented chains](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=10) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=90) · [Lean](../../MathBooks/AlgebraicTopology.lean#L1676)
- [11. Cycles and boundaries](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=11) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=99) · [Lean](../../MathBooks/AlgebraicTopology.lean#L1895)
- [12. A triangle with one vertex](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=12) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=108) · [Lean](../../MathBooks/AlgebraicTopology.lean#L2096)
- [13. Exact sequences](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=13) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=117) · [Lean](../../MathBooks/AlgebraicTopology.lean#L2312)
- [14. Maps on homology](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=14) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=126) · [Lean](../../MathBooks/AlgebraicTopology.lean#L2532)
- [15. Singular homology and retractions](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=15) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=136) · [Lean](../../MathBooks/AlgebraicTopology.lean#L2786)
- [16. Dual maps and cochains](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=16) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=144) · [Lean](../../MathBooks/AlgebraicTopology.lean#L2938)
- [17. Potentials and path integrals](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=17) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=153) · [Lean](../../MathBooks/AlgebraicTopology.lean#L3145)
- [18. Splitting a coefficient sequence](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=18) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=162) · [Lean](../../MathBooks/AlgebraicTopology.lean#L3356)
- [19. A periodic resolution](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=19) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=172) · [Lean](../../MathBooks/AlgebraicTopology.lean#L3615)
- [20. Cup products on ordered simplices](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=20) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=182) · [Lean](../../MathBooks/AlgebraicTopology.lean#L3842)
- [21. Cubes as iterated loops](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=21) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=193) · [Lean](../../MathBooks/AlgebraicTopology.lean#L4126)
- [22. Why higher groups commute](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=22) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=201) · [Lean](../../MathBooks/AlgebraicTopology.lean#L4267)
- [23. Maps between homotopy classes](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=23) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=209) · [Lean](../../MathBooks/AlgebraicTopology.lean#L4403)
- [24. The fundamental group of the circle](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/?chapter=24) · [Study](https://aitobit.github.io/math-books/study/AlgebraicTopology/?page=217) · [Lean](../../MathBooks/AlgebraicTopology.lean#L4546)

## [Functional Analysis](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/)

[Study mode](https://aitobit.github.io/math-books/study/FunctionalAnalysis/) · [PDF](FunctionalAnalysis_Lean4.pdf) · [Verso module](../../MathBooks/FunctionalAnalysis.lean) · [Checked Mathlib source](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean)

- [1. Metrics and balls](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=1) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=8) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L55)
- [2. Cauchy sequences and completeness](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=2) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=16) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L226)
- [3. Contractions and fixed points](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=3) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=24) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L388)
- [4. Normed spaces](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=4) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=32) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L563)
- [5. The operator norm](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=5) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=40) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L727)
- [6. Extending functionals](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=6) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=48) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L894)
- [7. Baire and uniform boundedness](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=7) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=56) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L1061)
- [8. Open maps and closed graphs](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=8) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=66) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L1284)
- [9. Real inner products](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=9) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=76) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L1477)
- [10. Orthogonal projection](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=10) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=85) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L1650)
- [11. Riesz representation and adjoints](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=11) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=94) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L1834)
- [12. Self-adjoint operators and eigenvectors](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=12) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=104) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L2033)
- [13. Spectrum and resolvent](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=13) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=113) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L2210)
- [14. Compact operators](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=14) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=121) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L2318)
- [15. Unbounded diagonal operators](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=15) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=129) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L2444)
- [16. Two observables in the plane](https://aitobit.github.io/math-books/MathBooks/FunctionalAnalysis/?chapter=16) · [Study](https://aitobit.github.io/math-books/study/FunctionalAnalysis/?page=138) · [Lean](https://github.com/AItoBit/mathematics/blob/81ee5f33ae811bb22cd63d38332f8f13b6e6aa3d/Verso/FunctionalAnalysis.lean#L2643)

## [Nonlinear Dynamics and Chaos](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/)

[Study mode](https://aitobit.github.io/math-books/study/NonlinearDynamics/) · [PDF](NonlinearDynamics_Lean4.pdf) · [Verso module](../../MathBooks/NonlinearDynamics.lean) · [Native Verso source](https://aitobit.github.io/math-books/verification/NonlinearDynamics/Reading.lean) · [Proof index](https://aitobit.github.io/math-books/verification/NonlinearDynamics/)

- [1. Autonomous flows and trajectories](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=1) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=8) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-54)
- [2. Exponential stability](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=2) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=18) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-231)
- [3. Logistic growth](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=3) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=28) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-426)
- [4. The saddle-node bifurcation](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=4) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=38) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-608)
- [5. Symmetry and the pitchfork](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=5) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=48) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-773)
- [6. The overdamped pendulum](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=6) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=58) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-943)
- [7. Planar linear systems](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=7) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=68) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-1118)
- [8. Mechanical energy in the phase plane](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=8) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=77) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-1275)
- [9. Periodic orbits and limit cycles](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=9) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=86) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-1445)
- [10. The Hopf normal form](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=10) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=95) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-1625)
- [11. The Lorenz system](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=11) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=105) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-1821)
- [12. The logistic map](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=12) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=115) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-2027)
- [13. Chaos in the binary shift](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=13) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=126) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-2246)
- [14. The Cantor set and fractal scaling](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=14) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=135) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-2386)
- [15. The Hénon map](https://aitobit.github.io/math-books/MathBooks/NonlinearDynamics/?chapter=15) · [Study](https://aitobit.github.io/math-books/study/NonlinearDynamics/?page=146) · [Lean](https://aitobit.github.io/math-books/verification/NonlinearDynamics/#line-2629)

### Checking the second edition

Run the following commands in the extracted NonlinearDynamics directory. The first check compares the stored compiler output, proof source, new native manuscript and declaration register. The second invokes Lake and Lean on the two modules separately. They declare the same names.

~~~sh
python3 verify.py --recorded
lake update
lake exe cache get
python3 verify.py
~~~

The 15 guided calculations explain the steps in the numbered proofs. The register gives the new PDF pages and the line ranges of the original evidence file. The formal scope of each claim appears in the [proof index](https://aitobit.github.io/math-books/verification/NonlinearDynamics/). Use Reading.lean for a linear reading of the revised English manuscript and executable proofs.

## [Sampling Techniques](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/)

[Reader](https://aitobit.github.io/math-books/read/sampling-techniques/) · [Study mode](https://aitobit.github.io/math-books/study/SamplingTechniques/) · [PDF](SamplingTechniques_Lean4.pdf) · [Executable Verso module](../../MathBooks/SamplingTechniques.lean) · [Proof index](https://aitobit.github.io/math-books/verification/SamplingTechniques/) · [Page review](../../reviews/SamplingTechniques.md)

The farm survey in 2.8 returns in 13.5. For the proof of the finite population correction, read 2.2, 3.7 and 3.9–3.11 in order. The final workshop tests the limits of inference from one sampled value.

- [1. Design averages](https://aitobit.github.io/math-books/read/sampling-techniques/1/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=1) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=8) · [Lean](../../MathBooks/SamplingTechniques.lean#L41)
- [2. Simple random samples](https://aitobit.github.io/math-books/read/sampling-techniques/2/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=2) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=17) · [Lean](../../MathBooks/SamplingTechniques.lean#L255)
- [3. Variance without replacement](https://aitobit.github.io/math-books/read/sampling-techniques/3/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=3) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=26) · [Lean](../../MathBooks/SamplingTechniques.lean#L459)
- [4. Proportions and sample size](https://aitobit.github.io/math-books/read/sampling-techniques/4/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=4) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=38) · [Lean](../../MathBooks/SamplingTechniques.lean#L815)
- [5. Stratified allocation](https://aitobit.github.io/math-books/read/sampling-techniques/5/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=5) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=46) · [Lean](../../MathBooks/SamplingTechniques.lean#L1001)
- [6. Ratio estimation](https://aitobit.github.io/math-books/read/sampling-techniques/6/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=6) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=54) · [Lean](../../MathBooks/SamplingTechniques.lean#L1177)
- [7. Difference and regression estimation](https://aitobit.github.io/math-books/read/sampling-techniques/7/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=7) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=63) · [Lean](../../MathBooks/SamplingTechniques.lean#L1380)
- [8. Systematic sampling](https://aitobit.github.io/math-books/read/sampling-techniques/8/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=8) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=72) · [Lean](../../MathBooks/SamplingTechniques.lean#L1588)
- [9. Clusters of unequal sizes](https://aitobit.github.io/math-books/read/sampling-techniques/9/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=9) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=81) · [Lean](../../MathBooks/SamplingTechniques.lean#L1791)
- [10. Two-stage sampling](https://aitobit.github.io/math-books/read/sampling-techniques/10/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=10) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=90) · [Lean](../../MathBooks/SamplingTechniques.lean#L1991)
- [11. Nonresponse and bias](https://aitobit.github.io/math-books/read/sampling-techniques/11/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=11) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=99) · [Lean](../../MathBooks/SamplingTechniques.lean#L2215)
- [12. Calibration and unequal inclusion](https://aitobit.github.io/math-books/read/sampling-techniques/12/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=12) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=107) · [Lean](../../MathBooks/SamplingTechniques.lean#L2391)
- [13. Estimating uncertainty from one sample](https://aitobit.github.io/math-books/read/sampling-techniques/13/) · [Verso](https://aitobit.github.io/math-books/MathBooks/SamplingTechniques/?chapter=13) · [Study](https://aitobit.github.io/math-books/study/SamplingTechniques/?page=115) · [Lean](../../MathBooks/SamplingTechniques.lean#L2596)

## Live Mathlib courses

- **[Algebraic Topology · proof seminar](https://aitobit.github.io/math-books/MathBooks/TopologySeminar/)** ([PDF](TopologySeminar.pdf)) ([Lean source](../../MathBooks/TopologySeminar.lean))
- **[Complex Analysis](https://aitobit.github.io/math-books/MathBooks/ComplexAnalysis/)** ([PDF](ComplexAnalysis.pdf)) ([Lean source](../../MathBooks/ComplexAnalysis.lean))
- **[Measure and Integration](https://aitobit.github.io/math-books/MathBooks/MeasureIntegration/)** ([57-page PDF](MeasureIntegration.pdf)) ([Lean source](../../MathBooks/MeasureIntegration.lean)) ([Read](https://aitobit.github.io/math-books/read/measure-integration/)) ([Proof index](https://aitobit.github.io/math-books/verification/MeasureIntegration/)) ([EPUB](https://aitobit.github.io/math-books/read/measure-integration/MeasureIntegration.epub))
- **[Smooth Manifolds](https://aitobit.github.io/math-books/MathBooks/SmoothManifolds/)** ([PDF](SmoothManifolds.pdf)) ([Lean source](../../MathBooks/SmoothManifolds.lean)) ([Read by chapter](https://aitobit.github.io/math-books/read/smooth-manifolds/)) ([Proof index](https://aitobit.github.io/math-books/verification/SmoothManifolds/))
- **[Stochastic Processes](https://aitobit.github.io/math-books/MathBooks/StochasticProcesses/)** ([PDF](StochasticProcesses.pdf)) ([Lean source](../../MathBooks/StochasticProcesses.lean))

### Measure and Integration

Follow the moving counter in Chapter 3, then compare the two orders of integration in Chapter 5. The 12 chapters contain 93 named proofs, including 17 examples, 24 exercises and 12 workshops. The three definitions in Chapter 1 are counted separately. The [declaration map](measure-index.json) links each declaration to its printed page. The web index joins this map to the axiom report for the current build.

### Algebraic Topology proof seminar

[Read the five chapters](https://aitobit.github.io/math-books/read/topology-seminar/) · [Proof index](https://aitobit.github.io/math-books/verification/TopologySeminar/) · [Print edition](TopologySeminar.pdf)

The geometry route joins Chapters 1, 2 and 5. The algebra route joins Chapters 1, 3 and 4. Both routes use the retraction equation from the first chapter. The book includes 14 exercises and five workshops with hints, solutions and Lean proofs. The [page review](../../audits/TopologySeminar.md) records the changes requested for the old edition. The [statement review](../../audits/TopologySeminar-correspondence.md) compares the new prose with its 62 declarations.

## Study routes for the five Lean 4.36 courses

- **From mass to random paths.** Read Measure and Integration 2–5 and 12, then Stochastic Processes 1–4 and 6. Distinguish the distribution of a random variable from the probability measure on sample paths.
- **From coordinates to invariants.** Start with Smooth Manifolds 1–3. Study maps and retracts in Algebraic Topology 1–2, then compare the cochain arguments in chapter 4 with Smooth Manifolds 14–18.
- **From local to global.** Read [Complex Analysis](https://aitobit.github.io/math-books/read/complex-analysis/) 1–4, then 5, 8 and 9–13. Use the [proof index](https://aitobit.github.io/math-books/verification/ComplexAnalysis/) to compare the hypotheses. Track where each argument uses an open set, a connected domain, control on a boundary or a convergence hypothesis.

## What the shared project checks

Each chapter identifies the precise result, model or reduction being proved. The five courses share a pinned Lean project. The scope notes distinguish special cases, hypotheses imported from Mathlib and arguments that require additional theory. Diagrams and informal explanations support the proofs.

From the repository root, run `python tools/build.py` to build the reader. Run `python tools/year4.py` for the fourth-year proof audit alone. The audit imports the compiled modules, checks declaration names and inspects the transitive axiom dependencies of each theorem, lemma and construction. Its machine-readable output is `.lake/build/year4-axioms.json`.

## Maintaining both editions

Edit the Lean modules first. To regenerate the print files, use Python 3.10 or later, ReportLab 4.4.9 and a directory containing [Source Serif 4 Regular](https://github.com/adobe-fonts/source-serif/tree/release/TTF), [Source Sans 3 Regular and Semibold](https://github.com/adobe-fonts/source-sans/tree/release/TTF) and [JuliaMono Regular](https://github.com/cormullion/juliamono) in TrueType format. The fonts use the SIL Open Font License.

```sh
python tools/print_year4.py /path/to/fonts
python tools/catalog.py
python tools/build.py
```

The print tool rewrites the PDF links in each Lean file and records page destinations and file digests in [edition.json](edition.json). The build fails if the recorded files change. The chapter catalog comes from the numbered headings in all the books.

## Code provenance

The five modules adapt selected proofs from [AItoBit/mathematics at 1886428](https://github.com/AItoBit/mathematics/tree/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year), distributed under the [Apache License 2.0](Apache-2.0.txt). This edition changes namespaces and APIs, adds proofs, and integrates English exposition, illustrations and exercises.
