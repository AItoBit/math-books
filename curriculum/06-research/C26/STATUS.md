# C26 · Draft review

[Randomized Numerical Linear Algebra](README.md) is a 350-page working edition for readers of C3 and P8. The local priority list and the research catalogue agree on all 120 listed codes, titles, prerequisites and page targets.

This draft extends the sign census in [PR #89](https://github.com/AItoBit/math-books/pull/89) and the coverage calculation in [PR #112](https://github.com/AItoBit/math-books/pull/112). The edition from [PR #88](https://github.com/AItoBit/math-books/pull/88) is available alongside it as [Sketches, solvers and spectral estimates](../C26-sketches/). This review tracks the canonical manuscript.

## Reading the verification records

The formal checks cover 950 inline theorems and 1,277 public companion theorems. Separate reports record axiom dependencies of [205 book definitions](Lean/definitions.json) and [428 companion definitions](Lean/lab-definitions.json). The [first reading](Lean/background.tsv) distinguishes established implications, definitions, examples and outstanding claims. Each row gives the source location and the reason for its classification.

## What the audit establishes

Every numbered result has a written argument, an inline Lean statement and a compiled proof. The [index](proofs.md) gives the locations in the source and editions. The [companion table](Lean/Correspondence.md) compares 950 numbered arguments with the formal statements in Chapters 1–60. Several of these proofs take mathematical facts as inputs. The table records scope and points to further arguments where an early proof established only a special case. Each unnumbered passage has a first reading. A review of individual claims and their assumptions remains open.

The book proves the real fair-sign upper tail by Gaussian averaging and the lower tail by a recurrence for exact real moments. Both estimates hold on the same probability space. The companion also keeps a finite-average proof using an ordered field, an Archimedean property and the exponential laws.

## Chapters 10–13

The inline declarations 10.5–10.9 start with the normal density and prove the
tilted moment and integrability, multiply moments of independent rows,
derive both rates by integration and obtain the two-sided tail bound. The
final corollary applies it to a fixed unit vector and independent standard
Gaussian vector rows. This supplies the one-direction estimate assumed by the
earlier numerical certificates. The inline results 11.8–11.11 extend the estimate to arbitrary differences, aggregate the events, and prove both the logarithmic row budget and the existence of a good realization. The inline results 12.5–12.13 prove the quantitative quarter-net, norm capture, measurability of the uniform event, Gaussian estimate and sufficient row budget.

| Item | What was checked | Assumptions and scope |
| --- | --- | --- |
| 11.1 | The inline enumeration includes each eligible pair once. The companion uses this same list. | Distinct labels may hold identical vectors. |
| 11.2 | The exponential comparison and a shared-draw bound imply risk at most 1/100 at 448 rows for 101 labels. | The one-direction Gaussian bound and the exponential laws are supplied. The direct exponential comparison bypasses logarithm evaluation. |
| 11.3 | The strict ranking argument holds in an ordered ring. A simultaneous distance event gives the nearest-neighbor comparison. | The sketch distance bands are inputs. |
| 11.4 | The explicit lists are supplemented by a proof for arbitrary indices. This checks row sums, both squared lengths, rescaling and the lost direction. | Normalization takes an inverse dimension. The strict obstruction uses positive dimension and distortion less than one. |
| 11.5 | The full finite union inequality, proved by list induction and two-set subadditivity. | One Mathlib measure on a common measurable space. No independence premise. |
| 11.6 | The length times a uniform event bound and the resulting decision budget. | The per-event bound is supplied as an explicit hypothesis. |
| 11.7 | The union of the pair events has bound N(N−1)p. | The per-pair tail bound 2p is supplied. This covers the empty cases through the same enumeration. |
| 11.8 | Homogeneity gives the Gaussian estimate for nonzero fixed vectors. Zero cannot fail. | Standard Gaussian row model, positive row count and distortion below one. |
| 11.9 | The normalized one-direction bound controls all labelled distances simultaneously. | Points are fixed before the draw. The events need no independence. |
| 11.10 | A logarithmic number of rows suffices for the target failure probability. | At least two labels and a positive budget δ. |
| 11.11 | A sketch preserving all the distances exists. | Under the same row bound and δ<1. |
| 12.1 | The integer comparison and finite termination of the extension argument are checked. | A volume comparison on every finite separated list remains an input. |
| 12.2 | The actual quadratic-form expansion, the cover argument and positive-factor absorption are checked. | Attainment and local bilinear estimates are inputs. |
| 12.3 | The union estimate and exponential comparison imply risk at most 1/64 at 5287 rows. | The thirteen-dimensional net size and fixed-direction Gaussian estimate are inputs. |
| 12.4 | The coefficient and confidence comparisons are checked. | The logarithm is increasing and has the power law on positive integers. |
| 12.5–12.7 | Haar scaling and finite extension give the cardinality and cover. | Finite-dimensional real normed space and positive separation. |
| 12.8–12.10 | The quadratic form captures the operator norm and exactly equals the sketch energy error. | Real finite-dimensional inner-product space. Norm capture uses the nonzero case. |
| 12.11–12.13 | Measurability, simultaneous preservation and the logarithmic row budget. | The isometry is fixed before sampling. Gaussian rows are independent, and net events share the same draw. |
| 13.12–13.17 | Weighted sign laws, expectation recurrence and exact second and fourth moments. | Independent fair entries on a common real probability space. |
| 13.18–13.22 | Negative tilt, lower tail and inclusive two-sided bound. | Unit input, independent rows, positive row count for the normalized two-sided event. |
| 13.23–13.27 | Transfer of fixed-vector bounds to a subspace, sign row specialization and the 3316-row exercise. | The subspace is fixed before sampling. The net events share the same draw. |

## Chapter 14 · Mixing and the largest row

Theorems 14.5–14.7 prove the scalar concentration and the simultaneous logarithmic bound on every row in the same draw of the diagonal. The proof uses a flat real matrix and unit columns. Theorems 14.8–14.14 give the almost sure sign support, preservation of the column Gram matrix, the deterministic row cap and total energy, and the exact coordinate example. The Walsh companion verifies the recursive transform and its arithmetic separately. The finite allocation uses [Mathlib’s real-valued measure of a finite union](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Real.lean).

## Chapter 15 · Two-stage sampling

The uniform law is normalized counting measure. The fixed-frame proof checks the real scaling, the mean-one reading and both inclusive tails. The quarter-net argument compares all directions on the same row sample. The product-measure proof checks measurability of the sampled row tuple and the uniform failure event, and bounds every fiber over the good first-stage set. Choosing the smaller deterministic row budget gives the final failure bound γ+(1−γ)β. The sharpened half-net budget uses 128/49 times the logarithm and keeps the same sign draw for every test.

The 11 by 17 inch layout uses separate margins for prose and Lean listings. The print source and code share the page, so a long proof may continue across a page turn.

## Chapter 16 · Row deletion on the column space

The rank test applies [rank–nullity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean#L173) to deletion restricted to the range of the original design. The retained image is the range of the composite. A dimension loss is equivalent to a nonzero represented output supported only on the deleted row, exactly the unit-score case. The calculation also handles zero rows and redundant original columns.

## Chapter 17 · Uniform sampling and coherence

The coherence bound is proved on every fixed unit output in the range, and the expectation uses only the uniform marginal law. The actual rank criterion for the sampled two-region frame follows from rank–nullity and the two distinct readings. With positive sample length and independent draws, the two ways of losing rank are disjoint. Their probability is the sum of the all-ordinary and the all-solitary probabilities. The four-row exercise checks the first successful count of nine.

The sampling-without-replacement proof uses the uniform law on subsets of a fixed size. The replacement calculation identifies the event of missing the designated index and gives the exact feasibility test. The two logarithm proofs, one by integration and one by the exponential tangent bound, establish the hypotheses for the budget comparisons.

## Chapter 18 · Weighted rows and the optimal proposal

The categorical law is built from weighted point masses, and each real reading is integrable. Theorems 18.5–18.8 construct the square-root row weights, identify the Gram matrix after grouping repeated labels and prove its entrywise expectation on actual draws. The support hypothesis only requires positive probability at positive leverage. Counterexample 18.9 records a discarded response coordinate even though the frame Gram is preserved.

Results 18.10–18.16 identify the actual Euclidean row operator, its quadratic form, its action on the row direction and its perpendicular space, and the exact norm and eigenvalue bound. Theorems 18.17–18.21 give the lower bound, attainment and uniqueness of the normalized leverage law, the real two-region thresholds and both mixture guarantees. The expectation argument uses the marginal laws. The variance calculation in Chapter 19 additionally needs independence.

Results 18.22–18.31 close the prose obligations about singleton weights, almost-sure support, stale scaling and the actual sampling matrix. The draft now verifies both the coordinate formula for a returned row and the full `(SW)ᵀ(SW)` construction. It proves the zero-probability case of the budget constraint and the identity between mixing weights and mixing categorical laws.

## Chapter 19 · Exact Frobenius loss under independent sampling

Results 19.2–19.7 transport real moments through the categorical marginal laws, prove the variance of the sample average using independence, identify the actual sampled Gram matrix and integrate the entrywise squared deviations. The resulting expectation is the excess of the single-draw second moment over rank, divided by the positive draw count.

Results 19.9–19.16 prove the squared-slack identity, characterize equality, establish attainment by leverage, and distinguish rank-one almost-sure exactness from strictly positive rank-two loss. Results 19.18–19.20 prove the operator norm comparison on Euclidean space and use Markov's inequality to control the actual Gram operator error. The numerical certificate in 19.21 uses the same dimension-dependent bound. Chapter 20 develops a separate matrix Chernoff argument for the same sampling model.

## Chapter 20 · Matrix Chernoff for weighted row reads

Results 20.1–20.23 prove the exponential chord, the trace iteration, the row contribution and the product law for the actual reads. Results 20.24–20.48 derive the real rates, optimize the trace bounds for both tails and transfer them to Euclidean operator error. The inequalities concern the common finite categorical law, with independent draws, orthonormal columns, positive rank and draw count, and positive sampling probability at each nonzero row.

Results 20.49–20.53 prove the real matrix comparison from the attributed [complex Lean proof](ATLAS/README.md), discharge the trace comparison premise and prove the operator and range guarantees. Result 20.51 certifies the probability bound of 1/100 at 48,000 leverage draws for rank 100 and distortion 1/4. Results 20.56–20.59 establish the measurable weighted reads, identify the strict range failure event, and bound the good fibers of the actual two-stage law. Exercise 20.60 keeps the cleared additive comparison, with the corresponding weighted model proved in 20.59.

## Applications in Chapters 23–45

* **Fitting and refinement.** The [pooled-fit experiment](Experiment/pooled_fit.py) checks short words with rational weights. Proposition 23.5 applies the Mathlib strong law to first-row indicators. It proves four simultaneous limits, including the pooled fit and the average of local fits. For the gradient test in Exercise 27.2, Ridge.strict_reading gives an actual sketch of distortion 24/25 with two indistinguishable readings on opposite sides of the threshold. Numerical error bounds and sampling concentration remain inputs.
* **Projection costs and range finding.** Projection.inexact proves the search inequality from separate leading, tail and mixed bounds. The probability of obtaining all three requires further work. Range.minimizers characterizes all first-axis spectral minimizers in a diagonal family. General factorization arguments use supplied frames and factors.
* **Residual moments.** Sections 33.5–33.45 prove the inverse moment by two routes and identify the least norm right inverse. The argument includes the full row rank event, frozen-row integration, product law and actual range projection. A divergent factor need not imply a divergent projection error.
* **Krylov methods.** Powers.history constructs the polynomial sample in the saved history. Powers.projected bounds the squared residual for every unit input given a singular system, the right inverse on all leading coordinates, an operator bound, the retained frame and the stated exponential laws. Truncation in Chapter 37 uses supplied singular bases.

* **Rank and trace.** Truncation treats the small spectral problem and the angle bound under a gap. Its Frobenius comparison needs a right frame for each competitor. Columns establishes minimality given a symmetric generalized inverse. A Gaussian expectation estimate is still an input.
* **Streaming.** Holdout gives the regression error calculation under explicit moment laws and proves the integer optimum at width 18. CoreSketch separates the three sources of extra error for a two-sided sketch. Both require separate probabilistic justification of the moment hypotheses.
* **Validation.** Validation checks the exact energy comparison for unequal weights and the integer probe threshold. Stopping treats finite weighted outcomes, selection based on the observed reports and conditional risk spending for every finite horizon. The passage to an infinite horizon requires a further measure argument.

## Unnumbered arguments

The codes below preserve the earlier review labels. Each description distinguishes the current reduction from the remaining inputs. See the corresponding module in the [Lean library](Lean/C26Lab/).

| Label | Text or model | Proof and remaining work |
| --- | --- | --- |
| 11-A | Normalizing differences | Lemma 11.8 checks homogeneous energy scaling and the zero case. Theorem 11.9 checks the reversal of a difference and includes repeated locations. |
| 11-B | Union of failures | Proposition 11.5 proves the finite union inequality for an arbitrary Mathlib measure. Locations.union also checks the indicator argument in the abstract probability-functional model. Locations.matched permits a separate joint lower bound within each pair. The bivariate gamma distribution is a research reading. |
| 11-C | Pairwise guarantee | Theorem 11.9 and Corollaries 11.10–11.11 prove the simultaneous Gaussian estimate, sufficient row threshold and existence claim. Theorem 12.12 treats the corresponding uniform event over an entire fixed subspace. |
| 11-D | Query selection | Locations.neighbor allows an arbitrary query under a simultaneous event. For a single fixed query one can restrict the event to its candidates. A probability statement for query selection outside the file would require different assumptions. |
| 11-E | Projection | Locations.linear, range_iff and orthogonal give a linear idempotent with the required perpendicular residual. The generators sum to the all-ones vector. The normalized map kills it. |
| 12-A | Sphere packing | Propositions 12.5–12.7 prove the volume comparison and the terminating net construction. |
| 12-B | Capturing a norm | Lemma 12.8 obtains a maximizing direction and proves the two cross-term estimates. |
| 12-C | Gaussian embedding | Lemmas 12.9–12.11 identify the operator and prove measurability. Theorem 12.12 and Corollary 12.13 give the end-to-end probability and row budget. |
| 13-A | Linear forms and the upper tail | Theorems 13.5–13.11 check the series bound, finite independence, Gaussian averaging by Tonelli, the row-product step and upper-tail optimization. |
| 13-B | Lower tail | Theorems 13.12–13.22 connect the real moment recurrence to the same fair row law and give both tails. The finite companion alternative uses explicit exponential laws and an Archimedean ordered field. |
| 13-D | Uniform sign embedding | Theorems 13.23–13.27 use a quarter-net and prove the 3316-row guarantee in the actual sign model. |
| 13-C | Atomic thresholds | Binary.pair_law and twelve derive the exact masses at two adjacent integer thresholds. Binary.shifted_law and shifted_twelve handle the second input. The [histogram experiment](Experiment/lower_tail.py) provides an independent check. |
| 14-A | Mixing | Walsh proves the recursion, energy, row action and sign law. Theorems 14.5–14.7 apply the linear concentration estimate to the common draw and bound all mixed row energies. Theorems 14.8–14.14 check the almost sure Gram identity and deterministic comparisons. |
| 15-A | Conditional sampling | Walsh proves the near-pair constant and conditional counts. Deviation proves the chord, rates, independent tails and fixed-direction row application. The inline proof now derives the shared-sample subspace bound, the measurable product event and the deterministic minimum of the two pre-sampling budgets. |
| 16-A | Sensitivity | The inline results prove sharpness and attainment, invariance under equal ranges, the two-region probabilities, Gram downdate action and the exact rank test. The frame and its common range with the design are explicit inputs. |
| 17-A | Coherence and uniform energy | Theorem 17.1 and Proposition 17.2 check the per-read bound and mean energy with positive counts and uniform marginals. |
| 17-B | Two kinds of failure | Theorems and lemmas 17.5–17.9 identify the sampling map and rank event and compute its probability. The unscaled linear map and any common nonzero rescaling have the same injectivity property. |
| 17-C | One designated row | Theorem 17.11 and results 17.13–17.17 verify both miss laws, the integral and tangent proofs, and the exact replacement budget. |
| 17-D | Fixed rotations | Proposition 17.18 and Counterexample 17.19 verify the concentrated coordinate case and construct the hostile input for an arbitrary fixed rotation. |
| 18-A | Grouping and Gram expectation | Results 18.1–18.8 construct the row law and square-root weights, group actual draws and integrate the weighted entries. |
| 18-B | Response support | Counterexample 18.9 exhibits an actual point-mass proposal and zero observed response energy. |
| 18-C | One-row operator | Results 18.10–18.16 identify its positivity, quadratic form, norm, action and eigenvalue cap. |
| 18-D | Optimal proposal and insurance | Results 18.17–18.21 verify the unique optimum and both bounds for the uniform mixture. |
| 19-A | Independent draws and the exact variance | Results 19.2–19.7 connect the actual sampled Gram to the marginal moments and integrate the squared loss. |
| 19-B | Optimal law and spectral risk | Results 19.9–19.20 prove attainment, rank cases, the actual Euclidean norm comparison and Markov risk. |
| 20-A | Matrix concentration | Results 20.1–20.53 establish the two analytic rates and the operator and range bounds for the independent common categorical law, with the matrix comparison proved in attributed support modules. Results 20.56–20.59 verify the weighted sampling law conditional on a pilot and bound its total failure probability. |
| 21-A | Missing directions | Coverage enumerates independent words, relates counts to block energies and gives a risk sandwich and the exact critical-length law. Results 21.5–21.37 give the actual draw law and the geometric waiting and coverage clock arguments. Results 21.38–21.52 derive the expected-miss bound from fixed-time risk. Results 21.53–21.70 cover rescaling, the Gram matrix, the projection from individual rows to labels, the deadline event and a necessary logarithmic budget. |

## From the row experiment to the risk bound

Take at least two directions and a positive number of copies of each. The draws are independent, uniform and made with replacement. Forgetting the copy number preserves independence. Each projected label has as many preimages as every other. Theorem 21.70 uses the same exceptional event before and after projection. This matters because the missing coordinate can depend on the outcome.

The risk parameter lies strictly between zero and one. The lower embedding inequality must hold for all vectors on each good outcome, with distortion strictly below one. When the rank is at least the square of the risk odds, the sample size is at least one quarter of the rank times its natural logarithm. A sample can cover all coordinates and still distort lengths.

The [background passage table](Lean/Chapter21.tsv) locates the chapter's eight definitional passages, its figure and 26 further passages. It records an author's comparison. A paragraph may contain several mathematical claims. The manuscript contains 3,293 indexed passages. Of these, 764 paragraphs and 20 figures lie outside the numbered arguments and headings.

## Reproduction and checks

- Lean 4.36.0 built the book and companion modules. The audit allowed only standard axiom dependencies for 950 inline and 1277 public companion declarations.
- The rendered PDF has 350 pages against a target of 350 and 423 internal links. The renderer compared the complete text and code in the illustrated PDF, EPUB and HTML with the canonical Verso source. EPUBCheck 5.4.0 reported no errors or warnings.
- The [XeLaTeX export](Latex/README.md) produced a second typesetting with the same page count, text, outline and link destinations. This is a fixed-layout export. Author changes in the Verso source.
- The profile sets body text at about 11.55 points and code at about 8.53 points. A rendering check at 288 dpi found visible ink for all 15,553 underscores in the extracted text.
- The manifest records SHA-256 hashes of the primary editions. The companion audit includes a separate hash for each module.

## Chapter 12 proof dependencies

- Haar scaling and finite positive unit-ball volume use the pinned [Mathlib Lebesgue measure library](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean).
- Norm capture uses the compact-sphere maximizer and the pinned [Rayleigh quotient identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Rayleigh.lean). The book states the polarization and parallelogram argument.
- The chapter records the count and the contents of the Gaussian model. The companion exercise at 5287 rows still has a conditional statement. The new theorem proves the general continuous-model guarantee separately.

## Chapter 13 proof dependencies

- The hyperbolic cosine comparison uses the pinned [Mathlib series proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean), which establishes convergence and the factorial comparison.
- The auxiliary integral uses [Mathlib's real Gaussian linear moment](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Real.lean), changes the order by Tonelli, and invokes the checked square moment of Proposition 10.5.
- The lower-tail recurrence uses the pinned [Bernoulli law and its integral formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Bernoulli.lean) and the [convolution law for independent real sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Independence/Basic.lean). It uses exact second and fourth moments before applying the exponential bound and transferring it to a fixed subspace.

## Exact calculations in Chapters 47–60

The sign reduction in 47.5 counts both preimages of every output. The original cubes in 47.6 carry the two different variance calculations. Section 47.7 includes the zero-target exception. Sections 50.5–50.6 characterize the crossover and the optimal integer split. Sections 52.5–52.6 separate cancellation from the singular-core example. Sections 54.5–54.6 evaluate the one-node rules. Sections 55.5–55.7 justify the real rational test and show the bias for every sign pair. Sections 60.5–60.6 optimize the positive-real allocation and test the peak count. Each extension is linked to its earlier calculation in the companion table. These checks cover specific arguments and leave the general results below open.

The follow-up arguments in 48.5, 49.5–49.6, 51.5, 53.5–53.7, 56.5, 58.5–58.6 and 59.5–59.6 revisit the ordering test, finite noise laws, rank loss, moment examples, a determinant calculation and control variates. The scope of each proof is in the numbered table.

## From one random reading to a budget

[Chapter 47](Lean/Chapter47.tsv) derives the real sign variance on the whole cube, transfers the first two moments of a quadratic reading to laws with four-wise uniform marginals, and tests three-wise independence by counterexample. The Gaussian calculation uses independent standard normal coordinates in an orthonormal eigenbasis. The diagonal contribution accounts for the difference between the two variances.

[Chapter 48](Lean/Chapter48.tsv) counts witnesses to a failed median and bounds the cost of each witness using independence. The shared choice of approximate inverse in 48.19 explains why individual guarantees alone do not control the median. [Chapter 49](Lean/Chapter49.tsv) splits the trace, charges for the columns and bounds the squared error of fresh sign corrections for a fixed pilot. The argument for a random pilot identifies the conditional quantities needed from the joint law.

[Chapter 50](Lean/Chapter50.tsv) derives a trace budget in two stages. The first converts a mean residual bound into an accuracy guarantee. The second uses a trial vector and two mixed moments to estimate the benefit of one more column. Theorem 50.23 assumes the resulting conditional step and derives decay of the mean. Sections 50.24–50.48 construct that process. Sections 50.49–50.59 handle joint measurability, variance and oracle accounting. Sections 50.60–50.63 also give the spectral estimate, including the empty tail.

## Obligations identified in Chapters 51–60

The numbered comparisons through Chapter 60 record what the integer checks, finite censuses and auxiliary theorems establish. The following unnumbered obligations remain candidates for formalization.

| Chapters | Outstanding arguments |
| --- | --- |
| 51–53 | Leave-one-out symmetrization and covariance, rectangular trace and exact recovery, the joint Gaussian rank assertion, spectral measures and finite-support interpolation. |
| 54–57 | The Lanczos invariant-space and odd-degree arguments, positive quadrature, logarithm approximation and bias, the preconditioner determinant and trace inequalities, and the real single-probe certificate. |
| 58–60 | Explicit matrix and sign laws behind the exact censuses, control variates with a fitted coefficient, and sample-mean risks under pilot-dependent budgets. |

These findings delimit the work still needed for an exact book-wide coverage figure.

## Outstanding work

The [paragraph index](Lean/passages.tsv) records 3,293 passages. Read the [784 first-pass notes](Lean/background.tsv) alongside the manuscript. Among these, 94 passages have partial support. One poses a research question about data-dependent selection. Review each assumption against the full argument, especially where a formal proof establishes only a special case. All 173 exercises have two explicit hints and a worked solution.

The index now locates the block Krylov argument in Chapter 36. Sections 36.25–34 construct the trial vector and bound the whole-history projection in singular coordinates. A bound for extracting individual singular vectors is outside their scope.

The [reference list](Lean/references.json) records the metadata for 25 sources. A citation requires a separate check that the theorem applies under the hypotheses used here.

## Rank-constrained approximation and sampling

Sections 37.5–18 compare the optimum in the sampled output space with a feasible map of rank at most the budget. The Gaussian result concerns expected squared Frobenius error. Its measurable list must span a space containing the sampled images almost surely. Sections 58.7–9 prove the change-of-basis result and one event comparison. The full frequency calculation requires a separate argument.
