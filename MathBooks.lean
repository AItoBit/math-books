import MathBooks.LinearSystems
import MathBooks.FiniteGroupsBook2026
import FormalAlgebra
import MathBooks.LinearAlgebraVectors2026
import MathBooks.AdvancedLinearStudy2026
import MathBooks.RingsStudy2026
import MathBooks.GaloisStudy2026
import MathBooks.ModulesStudy2026
import MathBooks.CommutativeAlgebraStudy2026
import MathBooks.RepresentationsStudy2026
import MathBooks.LieStudy2026
import MathBooks.HomologicalStudy2026
import MathBooks.FiniteGroupsStudy2026
import MathBooks.LinearAlgebraStudy2026
import MathBooks.GroupsStudy2026
import MathBooks.Studies.MeasureIntegrationCompanion
import MathBooks.Studies.CalculusProofCompanion
import MathBooks.Studies.MultivariableCalculusCompanion
import MathBooks.ElementaryNumberStudy
import MathBooks.AlgebraicNumberStudy
import MathBooks.AnalyticNumberStudy
import MathBooks.EllipticCurvesStudy
import MathBooks.LocalFieldsStudy
import MathBooks.RationalApproximation
import MathBooks.ArithmeticTranscendence
import MathBooks.DiophantineMethods
import MathBooks.Graduate.G2
import MathBooks.Graduate.G3
import MathBooks.Graduate.G4
import MathBooks.Graduate.G5
import MathBooks.Graduate.G6
import MathBooks.Graduate.G7
import MathBooks.Graduate.G8
import MathBooks.Graduate.G9
import MathBooks.Graduate.G12
import MathBooks.Graduate.G13
import MathBooks.Graduate.G14
import MathBooks.Graduate.G16
import MathBooks.Graduate.G17
import MathBooks.Editions2026.F1
import MathBooks.Editions2026.F2
import MathBooks.Editions2026.F3
import MathBooks.Editions2026.F4
import MathBooks.Editions2026.F5
import MathBooks.Editions2026.F6
import MathBooks.Editions2026.F7
import MathBooks.Editions2026.F8
import MathBooks.Editions2026.F9
import MathBooks.Editions2026.F13
import MathBooks.Editions2026.F14
import MathBooks.Elementary.S1
import MathBooks.UndergraduateLogic
import MathBooks.ProbabilityFoundations
import MathBooks.StatisticsFoundations
import MathBooks.ProbabilityTheoryFoundations
import MathBooks.StochasticProcessesFoundations
import MathBooks.InformationTheory
import MathBooks.StochasticCalculus
import MathBooks.MathematicalStatistics
import MathBooks.HighDimensionalProbability
import MathBooks.ModelTheory
import MathBooks.ModelTheoryCourse
import MathBooks.Forcing
import MathBooks.AlgebraicTopology
import MathBooks.FunctionalAnalysis
import MathBooks.NonlinearDynamics
import MathBooks.SamplingTechniques
import MathBooks.Discrete
import MathBooks.LinearAlgebra
import MathBooks.RealAnalysis
import MathBooks.Statistics
import MathBooks.StatisticsPractice
import MathBooks.Calculus
import MathBooks.CalculusPractice
import MathBooks.Geometry
import MathBooks.Operators
import MathBooks.Physics
import MathBooks.Manifolds
import MathBooks.AbstractAlgebra
import MathBooks.FiniteProbability
import MathBooks.ComplexPlane
import MathBooks.NumericalLinearAlgebra
import MathBooks.LinearOptimization
import MathBooks.Verification
import MathBooks.Proofs

import MathBooks.Research.F15
import MathBooks.Probability
import MathBooks.Topology
import MathBooks.Loops
import MathBooks.Equations
import MathBooks.Curves
import MathBooks.Fourier
import MathBooks.Numerical
import MathBooks.Operations
import MathBooks.Inference
import MathBooks.TopologySeminar
import MathBooks.ComplexAnalysis
import MathBooks.MeasureIntegration
import MathBooks.SmoothManifolds
import MathBooks.StochasticProcesses
import MathBooks.NumericalError
import MathBooks.NumericalLinearAlgebraCertificates
import MathBooks.ConvexOptimization
import MathBooks.DataAnalysis
import MathBooks.SignalProcessing
import MathBooks.ClassicalMechanics
import MathBooks.Cryptography
import MathBooks.CombinatorialOptimization

import MathBooks.CombinatoricsEdition

import MathBooks.GraphTheoryEdition

import MathBooks.ProbabilisticMethodEdition

import MathBooks.CodingTheoryEdition

import MathBooks.OlympiadCombinatoricsEdition

import MathBooks.AlgorithmsStudy

/-!
# Math Books

[Geometry study editions](https://aitobit.github.io/math-books/geometry-editions/) · Verso, PDF, EPUB and Lean. These are introductory pilots.

Choose a title to open its Verso edition. The chapter links open the
corresponding pages of each book. Hover over a live tactic for its proof state.

Linear Algebra includes seven reading routes, 804 solved exercises and a
[proof index](verification/LinearAlgebra/). Discrete Mathematics includes [520 proofs](verification/Discrete/).
Calculus II pairs [194 statements and proofs](verification/Calculus/) with 73 practice problems.
The [Geometry proof index](verification/Geometry/) covers 177 results across 47 sections.
Statistics has [282 numbered results](verification/Statistics/), including 142 solved exercises.
The second-semester [course on vector spaces and tensors](read/operators/)
includes 72 lessons, nine workshops and a [proof index](verification/Operators/)
for all 369 results. Physics offers 48 chapters with 96 exercises,
eight workshops and a [proof index](verification/Physics/). Other Year 1 companions cover selected arguments. The Year 4 books include
the complete English arguments and Lean listings for every numbered result.
Choose Study mode to open the exercises, hints, solutions and downloadable source.

The third-year courses pair each result with an English argument and a named Lean
proof. Try a workshop and check its assumptions in the [proof index](verification/).

## Undergraduate curriculum previews

 * Proofs (F1), chapter 1 · [Verso](MathBooks/Proofs/) · [EPUB](previews/F1/Proofs-Chapter-1.epub) · [PDF](previews/F1/Proofs-Chapter-1.pdf)
 * Logic (F2), chapter 1 · [Verso](MathBooks/UndergraduateLogic/) · [EPUB](previews/F2/Logic.epub) · [PDF](previews/F2/Logic.pdf)
 * Probability (P1) · [Verso](MathBooks/ProbabilityFoundations/) · [EPUB](previews/P1/ProbabilityFoundations-Draft.epub) · [PDF](previews/P1/ProbabilityFoundations-Draft.pdf)
 * Statistics (P2) · [Verso](MathBooks/StatisticsFoundations/) · [EPUB](previews/P2/StatisticsFoundations-Draft.epub) · [PDF](previews/P2/StatisticsFoundations-Draft.pdf)
 * Probability Theory (P3) · [Verso](MathBooks/ProbabilityTheoryFoundations/) · [EPUB](previews/P3/ProbabilityTheoryFoundations-Draft.epub) · [PDF](previews/P3/ProbabilityTheoryFoundations-Draft.pdf)
 * Stochastic Processes (P4) · [Verso](MathBooks/StochasticProcessesFoundations/) · [EPUB](previews/P4/StochasticProcessesFoundations-Draft.epub) · [PDF](previews/P4/StochasticProcessesFoundations-Draft.pdf)
 * Information Theory (P5) · [Verso](MathBooks/InformationTheory/) · [EPUB](previews/P5/InformationTheory-Draft.epub) · [PDF](previews/P5/InformationTheory-Draft.pdf)
 * Stochastic Calculus (P6) · [Verso](MathBooks/StochasticCalculus/) · [EPUB](previews/P6/StochasticCalculus-Draft.epub) · [PDF](previews/P6/StochasticCalculus-Draft.pdf)
 * Mathematical Statistics (P7) · [Verso](MathBooks/MathematicalStatistics/) · [EPUB](previews/P7/MathematicalStatistics-Draft.epub) · [PDF](previews/P7/MathematicalStatistics-Draft.pdf)
 * High-Dimensional Probability (P8) · [Verso](MathBooks/HighDimensionalProbability/) · [EPUB](previews/P8/HighDimensionalProbability-Draft.epub) · [PDF](previews/P8/HighDimensionalProbability-Draft.pdf)

 * Numerical Analysis (C1), 12-chapter study edition · [Verso](MathBooks/NumericalError/) · [PDF](previews/C1/NumericalError.pdf) · [EPUB](previews/C1/NumericalError.epub)
 * Numerical Linear Algebra (C3), 13-chapter study edition · [Verso](MathBooks/NumericalLinearAlgebraCertificates/) · [PDF](previews/C3/NumericalLinearAlgebraCertificates.pdf) · [EPUB](previews/C3/NumericalLinearAlgebraCertificates.epub)
 * Optimization (C4), 12-chapter study edition · [Verso](MathBooks/ConvexOptimization/) · [PDF](previews/C4/ConvexOptimization.pdf) · [EPUB](previews/C4/ConvexOptimization.epub)
 * Data Analysis (C5), 12-chapter study edition · [Verso](MathBooks/DataAnalysis/) · [PDF](previews/C5/DataAnalysis.pdf) · [EPUB](previews/C5/DataAnalysis.epub)
 * Signal Processing (C6), 10-chapter study edition · [Verso](MathBooks/SignalProcessing/) · [PDF](previews/C6/SignalProcessing.pdf) · [EPUB](previews/C6/SignalProcessing.epub)
 * Classical Mechanics (C8), 11-chapter study edition · [Verso](MathBooks/ClassicalMechanics/) · [PDF](previews/C8/ClassicalMechanics.pdf) · [EPUB](previews/C8/ClassicalMechanics.epub)
 * Cryptography (C9), 11-chapter study edition · [Verso](MathBooks/Cryptography/) · [PDF](previews/C9/Cryptography.pdf) · [EPUB](previews/C9/Cryptography.epub)
 * Combinatorial Optimization (C11), 12-chapter study edition · [Verso](MathBooks/CombinatorialOptimization/) · [PDF](previews/C11/CombinatorialOptimization.pdf) · [EPUB](previews/C11/CombinatorialOptimization.epub)

## Elementary curriculum previews

 * [Numbers to 100](MathBooks/Elementary/S1/) — [PDF draft](books/S1/NumbersTo100.pdf) and [EPUB draft](books/S1/NumbersTo100.epub)

## Graduate curriculum previews

 * [Forcing — chapters 1–16](MathBooks/Forcing/) · [Read](books/Forcing/) · [PDF](books/Forcing/Forcing.pdf) · [EPUB](books/Forcing/Forcing.epub) · [Lean source](books/Forcing/Forcing.lean)
 * [Model Theory](MathBooks/ModelTheory/) — Relational embeddings, elementarity, back-and-forth, and satisfaction in arbitrary signatures, with [PDF](books/ModelTheory.pdf) and [EPUB](books/ModelTheory.epub)
 * [Model Theory — course and proof companion](MathBooks/ModelTheoryCourse/) — [read online](books/ModelTheory/), [450-page PDF](books/ModelTheory/ModelTheory.pdf), [EPUB](books/ModelTheory/ModelTheory.epub) and [Lean source](books/ModelTheory/ModelTheory.lean)

## Year 1 · Semester 1

 * [Discrete Mathematics](MathBooks/Discrete/) — Logic, induction, graphs and computation
 * [Linear Algebra](MathBooks/LinearAlgebra/) — Equations, matrices and applications
 * [Real Analysis](MathBooks/RealAnalysis/) — Functions of one real variable
 * [Statistics](MathBooks/Statistics/) — Data, inference and formal proof
 * [Statistics Practice](MathBooks/StatisticsPractice/) — Problems from the statistics booklet

## Year 1 · Semester 2

 * [Calculus II](MathBooks/Calculus/) — Linear algebra and multivariable calculus
 * [Calculus II Practice](MathBooks/CalculusPractice/) — Problems from the calculus booklet
 * [Geometry](MathBooks/Geometry/) — Constructions, incidence and symmetry
 * [Vector Spaces and Tensors](MathBooks/Operators/) — From linear maps to multilinear algebra
 * [Physics](MathBooks/Physics/) — From measurement to matter

## Year 2 · Semester 1

 * [Analysis on Manifolds](MathBooks/Manifolds/) — From finite fans to integrals on surface patches
 * [Abstract Algebra](MathBooks/AbstractAlgebra/) — Groups, quotients, integer ideals and symmetry. [Proof index](verification/AbstractAlgebra/)
 * [Finite Probability](MathBooks/FiniteProbability/) — Conditioning, prediction, the weak law and two-state mixing

## Year 2 · Semester 2

 * [The Complex Plane](MathBooks/ComplexPlane/) — Polar form, logarithms, Cauchy’s formula and Liouville’s theorem
 * [Numerical Linear Algebra](MathBooks/NumericalLinearAlgebra/) — Orthogonal methods, error bounds and iteration
 * [Linear Optimization](MathBooks/LinearOptimization/) — Feasible sets, matrix duality, transport, flows and integer decisions

## Verification

The six second-year courses contain 653 named proofs in 130 lessons. Each exercise
has a hint, a written solution and a Lean proof. Read the scope note to see which
hypotheses and number systems the proof uses.

 * [Verification and proof index](MathBooks/Verification/)

## Year 3 · Semester 1

 * [Probability and Measure](MathBooks/Probability/) — 46 chapters
 * [General Topology](MathBooks/Topology/) — 17 chapters
 * [Loops, Surfaces and Coverings](MathBooks/Loops/) — 12 chapters
 * [Differential Equations and Boundary Data](MathBooks/Equations/) — 19 chapters

## Year 3 · Semester 2

 * [Differential Geometry of Curves and Surfaces](MathBooks/Curves/) — 17 chapters
 * [Fourier Analysis](MathBooks/Fourier/) — 20 chapters
 * [Numerical Analysis](MathBooks/Numerical/) — 11 chapters
 * [Operations Research](MathBooks/Operations/) — 14 chapters
 * [Statistical Inference](MathBooks/Inference/) — 12 chapters

## Year 4 · Semester 2

 * [Algebraic Topology](MathBooks/AlgebraicTopology/) — From paths and cycles to higher homotopy
 * [Functional Analysis](MathBooks/FunctionalAnalysis/) — Approximation, Hilbert spaces and operators
 * [Nonlinear Dynamics and Chaos](MathBooks/NonlinearDynamics/) — Flows, bifurcations and discrete systems
 * [Sampling Techniques](MathBooks/SamplingTechniques/) — Finite populations, estimators and survey design

## Year 4 · Semester 2 · Live Mathlib proofs

Follow a reading route or open a chapter to work through its proofs. Each PDF includes
a declaration index. The scope notes give the hypotheses and limits of each formalization.

 * [Algebraic Topology · proof seminar](MathBooks/TopologySeminar/) — Deformations, chains and higher homotopy
 * [Complex Analysis](MathBooks/ComplexAnalysis/) — Cauchy integrals, analytic continuation, open maps and polynomial roots
 * [Measure and Integration](MathBooks/MeasureIntegration/) — From tagged sums to probability
 * [Smooth Manifolds](MathBooks/SmoothManifolds/) — Coordinates, flows and differential forms
 * [Stochastic Processes](MathBooks/StochasticProcesses/) — Counting, Markov chains and martingales

## Research · Foundations

 * [History of Modern Mathematics](MathBooks/Research/F15/) — 33 solved laboratories with [400-page sourcebook](books/F15.pdf), [EPUB](books/F15.epub) and [Lean 4](books/F15.lean)


## 2026 formal study editions

[Browse the working editions](https://aitobit.github.io/math-books/read/editions-2026/). Each volume links its Verso source, PDF and EPUB and states the limits of its formal coverage.


## Proof companions

 * [Linear Systems in Lean](MathBooks/LinearSystems/) — selected proofs and solutions with a [numbered index](https://aitobit.github.io/math-books/read/linear-systems/#index)

 * [Calculus](MathBooks/Studies/CalculusProofCompanion/) — derivative rules and interval integrals
 * [Multivariable Calculus](MathBooks/Studies/MultivariableCalculusCompanion/) — planar paths and derivatives
 * [Measure and Integration](MathBooks/Studies/MeasureIntegrationCompanion/) — measure and integral estimates

-/


