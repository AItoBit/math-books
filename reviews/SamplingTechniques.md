# Sampling Techniques · Statement review of the 113-page edition

**Scope.** These page numbers refer to the [PDF at fd23d63](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%204/Semester%202/SamplingTechniques_Lean4.pdf). The declarations belong to the `Survey` namespace in the [matching project](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%204/Semester%202/SamplingTechniques_Project.zip). Use the item numbers and declaration names to follow a result through later revisions.

I checked the mathematics of the English statements and arguments against the Lean types. All 90 numbered items have a corresponding formal calculation or proposition. Some establish a conditional identity whose statistical interpretation requires the chapter assumptions. The most important example is the variance calculation on p. 31. The table identifies these boundaries, including claims in the reading notes that go beyond the formal conclusion.

**Text checks.** All 90 code blocks in the original register match the corresponding PDF text after deleting whitespace. For each item I also compared its English paragraphs, formulas, hints and reading notes in the executable file with the typesetting source. All 463 passages occurred on their corresponding source pages after removing markup for math delimiters, paragraph labels and whitespace. These comparisons establish text correspondence only. See the edition’s build record for compiler evidence.

## What to fix first

1. **Show how the design supplies the moments on pp. 18 and 24–31.** For a uniform draw of n distinct units from N, relabeling preserves probabilities. All marginal probabilities equal a, and all ordered distinct-pair probabilities equal b. Count selected units and ordered pairs in each draw, then average. This gives Na = n and N(N − 1)b = n(n − 1), including b = 0 for n = 1. Equal marginals alone are insufficient. Drawing either {1, 2} or {3, 4} with probability 1/2 gives every unit probability 1/2, but the pair {1, 3} never occurs.
2. **State what a probability law contributes on pp. 7–9 and 23.** A finite weighted sum may admit algebraic simplifications for signed weights. Using it as an expectation also requires nonnegative weights of total mass one. An event of probability zero can contain outcomes with zero mass. A unit with zero inclusion probability is absent from every positive-probability outcome.
3. **Handle boundaries before optimizing on pp. 41 and 65–66.** A singleton stratum observed in full has zero sampling variance. Its usual variance formula with divisor Nₕ − 1 is undefined. In regression, if U = 0 then each auxiliary error on a positive-probability outcome vanishes. Hence C = 0, the loss equals V and every fixed slope ties.
4. **Map leaves to units on p. 88.** To identify a sum of leaf values with a population total, each population unit must occur exactly once. If two leaves lead to the same pupil, inverse weighting by path probability counts that pupil twice.
5. **Separate response scenarios on pp. 94–101.** An observed respondent mean requires r > 0. At r = 0 the weighted mixture is b, but its comparison to a placeholder a has no empirical meaning. At r = 1 the gap is always zero. The follow-up result conditions on a fixed initial split.

## Item-by-item findings for the original edition

The middle column gives the short Lean name. A stronger algebraic identity can cover a statistical claim even when the proof needs fewer assumptions. In those cases the final column specifies which conditions supply the interpretation.

### 1. Design averages

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 1.1 · p. 9 | `meanConstant` | Factoring c gives c times the total mass. Testing c = 1 checks normalization only. Weights 2 and −1 pass this test and fail nonnegativity. |
| 1.2 · p. 10 | `designScale` | The scalar a precedes the outcome argument. Pulling it outside the sum works for a fixed unit conversion, including a = 0. |
| 1.3 · p. 11 | `designAdd` | Both estimators use the same outcome and weights. Distributing each weight over addition requires no independence. |
| 1.4 · p. 12 | `meanAcrossUnits` | The index order is unit, then outcome. Distribute the weight over the finite unit sum before interchanging the sums. |
| 1.5 · p. 13 | `threeOutcomes` | The declaration gives the average for every function on three labels. Substituting 8, 10 and 15 gives the illustrative 11 in the note. |
| 1.6 · p. 14 | `zeroMeanError` | Both directions use the same target θ. Normalization changes the expectation of the constant θ into θ, enabling the zero-error equivalence. |
| 1.7 · p. 15 | `blendEstimates` | The weights a and 1 − a sum to one. Any real a preserves the shared mean. A variance reduction would require additional information. |

### 2. Simple random samples

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 2.1 · p. 17 | `inclusionMass` | The two hypotheses are total mass one and a fixed column sum n. Binary entries justify interpreting that sum as a sample size. |
| 2.2 · p. 18 | `commonInclusion` | The common marginal a is given. The proof deduces a = n/N from the sum and N ≠ 0. Explain the relabeling argument separately for uniform subsets. |
| 2.3 · p. 19 | `expectedDraw` | Each fixed yᵢ leaves its expectation. The product involves just one indicator, so this first moment needs no pair probabilities. |
| 2.4 · p. 20 | `expandedDraw` | The nonzero common marginal permits reciprocal expansion. The sample-mean interpretation also uses n > 0, N > 0 and a = n/N. |
| 2.5 · p. 21 | `threePairs` | Both conjuncts matter. Each omitted label leaves two units, and for each fixed unit exactly two of three labels retain it. |
| 2.6 · p. 22 | `pairEstimate` | The expansion by 3/2 uses the second conclusion of 2.5. Summing the three pair totals independently counts every farm twice. |
| 2.7 · p. 23 | `inverseWeighted` | The proof cancels each nonzero marginal separately. In the probability model, positivity means the unit appears on at least one outcome of positive mass. |

### 3. Variance without replacement

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 3.1 · p. 25 | `indicatorSquare` | The pointwise alternatives 0 and 1 imply idempotence. Arbitrary fractional readings cannot use this step. |
| 3.2 · p. 26 | `pairMoment` | The nine ordered products have three diagonal expectations 2/3 and six off-diagonal expectations 1/3. The latter differ from 4/9. |
| 3.3 · p. 27 | `totalProduct` | Only the population value leaves the expectation. Retaining the product IᵢT inside allows T to depend on the draw. |
| 3.4 · p. 28 | `centredRow` | The common b contribution equals b times the centered sum and vanishes. Equality of indices picks out exactly zⱼ(a − b). |
| 3.5 · p. 29 | `centredSecond` | Set T equal to the centered total in 3.3. Commuting the two factors inside the expectation lets 3.4 apply at every index. |
| 3.6 · p. 30 | `correctionIdentity` | Reducing the difference of the two fractions gives n(N − n)/(N(N − 1)). The identity allows real n > 0. The sampling interpretation also requires n ≤ N. |
| 3.7 · p. 31 | `correctedMean` | The proposition computes a second moment from centering and assumed pair moments. To read it as variance, take N equal to the population cardinality, binary indicators, fixed size n, zᵢ = yᵢ − μ and an unbiased mean. |
| 3.8 · p. 32 | `checkThreeVariance` | Here 3.2 supplies the actual moments. Omitting i leaves −zᵢ, giving the same sum of squares divided by 12 without moment notation. |

### 4. Proportions and sample size

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 4.1 · p. 34 | `binarySpread` | The hypothesis fixes the sum as the population cardinality times P. Binary coding reduces the sum of squares of the observations to this same sum. |
| 4.2 · p. 35 | `binaryMaximum` | The formal result is an upper bound for all real P. The completed square also gives the equality case P = 1/2 in prose. An odd N precludes exact attainment. |
| 4.3 · p. 36 | `binaryCorrection` | The calculation simplifies the expression after substitution. Cite 3.7 and 4.1 to identify its inputs with the actual variance of a binary sample mean. |
| 4.4 · p. 37 | `worstCaseRisk` | The multiplier is nonnegative precisely in the allowed range of n. At n = N it is zero, so every P gives the same risk. |
| 4.5 · p. 38 | `riskThreshold` | Positive denominators justify both directions. The threshold uses e² for any real e. Interpreting e itself as a standard error tolerance requires e ≥ 0. |
| 4.6 · p. 39 | `hundredPlan` | At n = 50 the risk is 1/396. At 51 it is 49/20196, strictly below 1/400. The formal second comparison uses the sufficient weak inequality. |
| 4.7 · p. 40 | `conservativePlan` | The universal quantifier ranges over the continuous interval [0, 1]. Taking the ceiling targets that conservative criterion. A guarantee on realized error requires a separate probability bound. |

### 5. Stratified allocation

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 5.1 · p. 42 | `stratifiedUnbiased` | Each stratum estimate has its own target but shares a joint design. Fixed weights distribute over the expectation even with dependence. |
| 5.2 · p. 43 | `combineTotals` | The code distributes a common divisor T. For a population mean, identify T with the positive sum of sizes and verify that the strata partition the population. |
| 5.3 · p. 44 | `uncoupledRisk` | The given mixed moment is zero. It equals the covariance when both errors have zero mean. The finite population corrections in the note come from 3.7. |
| 5.4 · p. 45 | `allocationGap` | Multiplying by mn(m+n) leaves the square of An − Bm. Both positive sample sizes ensure the gap expression is defined. |
| 5.5 · p. 46 | `allocationMinimum` | A nonnegative square divided by a positive product yields a lower bound. Attainment still requires the balance relation from 5.4. |
| 5.6 · p. 47 | `allocationExample` | The comparison is 3/10 < 1/3. The full variances differ by the same amount because their finite population subtractions coincide for feasible splits. |
| 5.7 · p. 48 | `neymanAllocation` | The given equality An = Bm and equal total size prove optimality against every positive competitor. Neither integer feasibility nor a rounding algorithm follows. |

### 6. Ratio estimation

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 6.1 · p. 50 | `ratioError` | Both X and x must be nonzero to form the true yield and the sample ratio. The unknown Y occurs only in the error analysis. |
| 6.2 · p. 51 | `ratioThroughOrigin` | The proportionality hypothesis is restricted to sampled units. It fixes the report bX. To conclude bX = Y one also needs the population relation. |
| 6.3 · p. 52 | `ratioUnitChange` | Both the register total and sampled acreage change by the same nonzero c. The original denominator must also be nonzero. |
| 6.4 · p. 53 | `unequalRatioBias` | The two reports 4 and 8 have mean 6, one below 7. Both denominators are positive, so this is a genuine counterexample to universal unbiasedness. |
| 6.5 · p. 54 | `twoRatioBias` | The bias factor is (v − u)(a − b)/2. The text deduces its zero cases using the absence of zero divisors over the reals. |
| 6.6 · p. 55 | `ratioIntercept` | The residual a(nX/x − N) is the error on a draw. A claim about design bias would require averaging this expression. |
| 6.7 · p. 56 | `ratioCalibration` | Canceling (y/x)x recovers y. This explains the correction term without treating the ratio as a fixed slope. |
| 6.8 · p. 57 | `ratioBiasIdentity` | Only the unbiasedness of y and nonzero x on each draw enter the identity. Interpreting the negative term as a covariance requires a probability law and E[x] = X. |

### 7. Difference and regression estimation

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 7.1 · p. 59 | `regResidual` | Subtracting the auxiliary error times b has the correct sign. For b > 0 a positive auxiliary error reduces the report. |
| 7.2 · p. 60 | `fixedSlopeUnbiased` | The argument uses total mass one, both unbiased inputs and a fixed b. The final note should retain all three moment hypotheses when stressing the fixed slope. |
| 7.3 · p. 61 | `knownDifference` | The common discrepancy is −15. The reports 168 and 153 compare one outcome only. A risk ranking requires the other outcomes. |
| 7.4 · p. 62 | `commonIntercept` | The intercept a lives on the scale of estimates. A per-unit intercept would first have to be multiplied by the correct count, as in 6.6. |
| 7.5 · p. 63 | `randomSlopeBias` | The two initial means equal 2 and 4. With b = x the reports become 5 and 1, giving bias −1 despite those correct initial means. |
| 7.6 · p. 64 | `regRisk` | The identity expands the weighted square of v − bu. Insert the error definition from 7.1. The three moments here are raw moments of errors. |
| 7.7 · p. 65 | `regGap` | The square identity needs U ≠ 0. A positive U gives the minimum interpretation. A negative algebraic U would reverse that comparison. |
| 7.8 · p. 66 | `regOptimal` | The direction L(b) ≤ L(C/U) is intentional. For positive U, only equality of the slopes makes this possible. Treat the zero-U case separately. |

### 8. Systematic sampling

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 8.1 · p. 68 | `randomStartTotal` | The sum divided by k simplifies for any nonzero k. For a uniform average, k must be the number of starts and rows must partition the units. |
| 8.2 · p. 69 | `systematicSpread` | The formal scaling holds for any T. The variance interpretation sets T equal to the sum of the row totals and uses uniform starts and 8.1. |
| 8.3 · p. 70 | `phaseEffect` | The number of columns is the cardinality of the finite set. Every column repeats the selected phase, giving k times that count times the phase value. |
| 8.4 · p. 71 | `threeStarts` | Four copies of each phase yield reports 0, 36 and 72. At target 36, the two nonzero squared errors sum to 2592 and the average is 864. |
| 8.5 · p. 72 | `balancedStarts` | The hypothesis fixes every row sum at T/k. Multiplying by nonzero k gives exactness on each draw, stronger than equality in expectation. |
| 8.6 · p. 73 | `affineRows` | Both rows use the same columns. Their identical column sums cancel, leaving k times the column count times the phase contrast. |
| 8.7 · p. 74 | `parallelStarts` | The balance hypothesis belongs to the sum of the two rows. The expansion recovers T on averaging even when individual columns fail to balance. |
| 8.8 · p. 75 | `twoPhaseMSE` | With target u + v the two errors are opposites. Their common square (u − v)² is the mean squared error for equal starts. |

### 9. Clusters of unequal sizes

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 9.1 · p. 77 | `clusterTotal` | The identity distributes division by nonzero M. The interpretation as pupil weights uses disjoint, exhaustive groups whose sizes sum to M. |
| 9.2 · p. 78 | `clusterBias` | The numerator (n − m)(a − b) fixes the bias sign. The calculation requires m + n ≠ 0, supplied by positive cluster sizes. |
| 9.3 · p. 79 | `unevenGroups` | Equal classroom weighting gives 6. Weighting by one and three pupils gives 8. The difference −2 is the bias of the equal-classroom report. |
| 9.4 · p. 80 | `inverseProbability` | Each summand simplifies by canceling a nonzero pᵢ. A sampling distribution also requires the positive probabilities to sum to one. |
| 9.5 · p. 81 | `sizeSelection` | The declaration checks normalization from M equal to the sum of sizes and M ≠ 0. The nonempty clusters give the additional positivity of the probabilities. |
| 9.6 · p. 82 | `sizeMean` | For a single draw the expanded total divided by M reduces to u. Link 9.4 and 9.5 to justify the claim across repeated samples. |
| 9.7 · p. 83 | `clusterRisk` | One probability factor cancels after squaring. For a design risk the remaining divisors must be positive and T must be the target total. |
| 9.8 · p. 84 | `exactPps` | Strict positivity prevents cancellation among squared discrepancies divided by pᵢ. The criterion also handles T = 0, when every cluster total must vanish. |

### 10. Two-stage sampling

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 10.1 · p. 86 | `jointMass` | Normalization of each conditional list makes its branch mass pᵢ. Summing over the first stage gives one even for unequal branch lengths. |
| 10.2 · p. 87 | `nestedMean` | The inner sum retains qᵢⱼ and zᵢⱼ. Only pᵢ leaves it. This algebra permits different conditional distributions along different branches. |
| 10.3 · p. 88 | `twoStageTotal` | Both factors of each path probability are nonzero. Cancellation gives a sum over leaves. Require a one-to-one correspondence with the entire population to obtain its total. |
| 10.4 · p. 89 | `equalLeaf` | The two conclusions are joint probability 1/M and expanded score My. These use size-proportional school selection and a uniform draw within school. |
| 10.5 · p. 90 | `leafExample` | The selected pupil has probability 1/4 and gives a total estimate of 40. Equal scores at other leaves do not change this leaf probability. |
| 10.6 · p. 91 | `stageResidual` | The zero residual follows from both the specified branch mean and normalization. Subtracting a global mean need not work within a particular branch. |
| 10.7 · p. 92 | `stageShift` | The mixed term vanishes by 10.6. Normalization reduces the constant contribution to (a − t)². The target t can differ from the branch mean. |
| 10.8 · p. 93 | `twoStageRisk` | The two terms are average conditional variance and mean squared error of branch means. Only conditional normalization is needed for the identity. Design interpretation also uses first-stage probabilities. |

### 11. Nonresponse and bias

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 11.1 · p. 95 | `responseGap` | The factor 1 − r controls the magnitude. For 0 < r < 1 the sign is the sign of a − b. At full response the gap vanishes for all b. |
| 11.2 · p. 96 | `responseExact` | Over the reals the product is zero exactly when r = 1 or a = b. At zero response an arbitrary placeholder a cannot serve as observed data. |
| 11.3 · p. 97 | `responseExample` | The observed component contributes 48 and the assumed missing component contributes 8. The resulting gap of four depends on the assumed missing mean. |
| 11.4 · p. 98 | `missingRange` | The sign needed is 1 − r ≥ 0. The resulting interval bounds the combined mean for a specified range of missing means. Retitle to name the combined mean. |
| 11.5 · p. 99 | `sensitivityWidth` | The algebra gives a signed difference for arbitrary real inputs. Calling it a width uses L ≤ U and r ≤ 1, with r ≥ 0 for a response fraction. |
| 11.6 · p. 100 | `missingTotal` | The bias identity applies to a total with zero contribution from missing observations. Its nonpositive sign additionally uses nonnegative values and observation probabilities at most one. |
| 11.7 · p. 101 | `followUp` | The split and group means are fixed. The proof assumes unbiased estimation of the missing mean under a normalized follow-up design. Continued nonresponse needs a new model. |

### 12. Calibration and unequal inclusion

| Item and original page | Lean declaration | Mathematical check or editorial action |
| --- | --- | --- |
| 12.1 · p. 103 | `weightBias` | Each coefficient is wᵢπᵢ − 1. Errors for different units may cancel for one vector of values, motivating the stronger quantifier in 12.2. |
| 12.2 · p. 104 | `universalWeights` | The universal quantifier ranges over every real vector y with fixed design and weights. Testing each coordinate separately forces each coefficient to vanish. |
| 12.3 · p. 105 | `unequalDraw` | Multiplication by 1/4 and 3/4 recovers a and b from the two reports. This establishes the mean for arbitrary real values. |
| 12.4 · p. 106 | `auxiliaryExact` | The exact identity evaluates the auxiliary variable itself with coefficient one on a single sample. Other coefficients or study variables require different claims. |
| 12.5 · p. 107 | `residualIdentity` | The same indicators and weights are used in both totals. Collecting them inside each summand gives residual yᵢ − cxᵢ and the constant cX. |
| 12.6 · p. 108 | `adjustedUnbiased` | Universal unbiasedness applies to the fixed residual vector. Normalization gives the constant cX its correct mean. Choosing c after the draw changes this argument. |
| 12.7 · p. 109 | `responseWeights` | The joint observation moment πᵢrᵢ is assumed. The product is justified with conditional response given selection. Estimated factors require separate analysis. |

## Front matter, illustrations and navigation in the original PDF

The numbered rows above account for 90 pages. The following 23 pages complete the review. The PDF has 912 link annotations. The destination check found 911 in-range targets and one unresolved name, on page 4. A valid destination alone does not establish that the caption describes it correctly.

| Original page | Editorial action |
| --- | --- |
| 1 | Mark the edition and the number of named statements. Explain that examples, exercises and workshops are included in the total. |
| 2 | Keep “trustworthy” together in the heading. Give the three farms values 2, 4 and 9 so readers can track the same data through point and variance estimation. |
| 3 | Add one question under each part title. Link the variance chapter to its sampling assumptions and the sample-size chapter to its precision criterion. |
| 4 | Repair the Reading guide link. It points to the undefined target `guide`. Add an explicit destination on page 7 beside the bookmark. |
| 5 | In the planning route, ask learners to compare two lists with the same values but different positions. In the auxiliary route, ask which coefficients depend on the draw. |
| 6 | Distinguish the compiler version used for this volume from the version used for the site. Link the actual executable module and its verification record. |
| 7 | Add the decomposition of mean squared error into variance plus squared bias. Expand about the expectation and show why the mixed term averages to zero. |
| 8 | Replace “estimate 0”, “estimate 1”, “estimate 2” with the three concrete readings from 1.5. Label the root as the draw. |
| 16 | Match the omitted farms A, B and C to labels 0, 1 and 2. State the omitted label under each pair so the reader can reconstruct the indicator table. |
| 24 | Distinguish the plotted factor 1 − n/20 from the full variance. Label the points at n = 1, 10 and 20 with their factors 0.95, 0.5 and 0. |
| 33 | Use the same uppercase P in the plot and text. Explain why maximizing over a continuous interval can be conservative for an odd population size. |
| 41 | State A = 2 and B = 1 beside the allocation graphic. Its “optimal” label presumes equal costs, thirty interviews and feasible capacities. Handle singleton strata separately. |
| 49 | Label the points (1, 1) and (3, 6), the slopes 1 and 2 and the register total X = 4. Use these to predict the two estimates on page 53. |
| 58 | Name the reference line y = x + 1 in the figure. Its vertical gaps are deviations from that line. Define the survey errors x − X and y − Y separately. |
| 67 | Distinguish rearranging units across rows from merely permuting whole rows. Only the former can change the set of row totals and hence the variance. |
| 76 | Keep “its” unbroken in the final paragraph. Explicitly label the pictured pupil scores as one realization consistent with the group means in 9.3. |
| 85 | Put probabilities on the edges of the tree and multiply along one branch. Identify which leaves correspond to distinct units before estimating a total. |
| 94 | Label the missing-group mean 40 as an assumed scenario. Conditional on it, the weighted mean is 56. This value does not follow from the response rate alone. |
| 102 | Write each product of probability and weight alongside its arrow. Distinguish a correct expected contribution from exact agreement on one draw. |
| 110 | Match numbering to the chapter headings, for example 1.7 instead of 01.7. State the prerequisite result for each workshop. |
| 111 | Capitalize Horvitz–Thompson. Add the definition page 7 to the bias entry and the general unequal-probability result on page 23 to the weighting entries. |
| 112 | Capitalize Neyman. Include page 40 under sample size and page 53 under ratio bias to connect the general formulas to concrete decisions. |
| 113 | Give variance its definition on page 7 and its main calculation on page 31. Add a link from worst case to the uniform criterion on page 40. |

## Independent statement review of the 14 new results

The following rows refer to new item numbers. They compare the English claims with the Lean statements and the mathematical steps supporting them. They carry no independent compiler certification.

| New item | Lean declaration | Finding |
| --- | --- | --- |
| 1.8 | `biasVariance` | The mean hypothesis fixes m. Normalization both centers T − m at zero and preserves the constant squared bias, giving the decomposition for any fixed target. |
| 2.8 | `farmSheet` | The three expanded totals 9, 33/2 and 39/2 have mean 15 and mean squared error 39/2. Dividing by nine gives the sample-mean variance 13/6 in 13.5. |
| 3.9 | `symmetricPairs` | Fix j. The row sum of product moments is n times the marginal n/N. Its diagonal is n/N by idempotence. Dividing the remaining sum by N − 1 gives the stated joint probability, including the case n = 1. Common pair probability remains an explicit assumption. |
| 3.10 | `centreSample` | All three conjuncts are needed. The expectation uses the common marginal, the population centering uses the actual cardinality and the draw-by-draw error uses the fixed sample size. Positive n permits division. |
| 3.11 | `sampleMeanVariance` | The conclusion now centers at the design expectation itself. Item 2.2 supplies the marginal, 3.10 supplies centering and 3.9 supplies the pair moments for 3.7. Normalized weights, binary indicators, size and both symmetries are explicit. Nonnegative weights supply the probability interpretation. |
| 13.1 | `secondMomentPairs` | Multiplying two sums yields all ordered pairs with each diagonal cell counted once. The general identity uses products of readings. Reducing the diagonal to a marginal probability additionally uses binary indicators. |
| 13.2 | `centeredMoment` | Normalization supplies the constant term Y². The hypothesis E[T] = Y supplies the cross term −2Y². The result is the required second moment minus Y². |
| 13.3 | `pairExpansion` | Nonzero joint moments are required for every ordered cell, including the diagonal. Under a design with indicators this means positive joint probabilities. The fixed table can vary by both indices. |
| 13.4 | `varianceFromPairs` | Item 2.7 identifies the mean with the target Y. Items 13.1–13.3 then justify estimating the variance of the total by expanding the table of second-moment contributions minus yᵢyⱼ. Pointwise nonnegativity and an unbiased standard error are separate questions. |
| 13.5 | `farmVariance` | The variance estimates average to (4 + 49 + 25)/36 = 13/6. The mean estimates have deviations −2, 1/2 and 3/2, whose mean square is also 13/6. Both equalities are in the statement. |
| 13.6 | `pairMeanRisk` | For arbitrary real a, b and c the sum of the three squared deviation numerators equals three times the sum of squared pair differences. The denominator 6² gives the factor 1/12 before averaging. |
| 13.7 | `singletonInteraction` | The first conjunct checks unbiasedness. The second gives risk (a − b)². The last yields the mixed difference 0 + 0 − 1 − 1 = −2 needed by the workshop. |
| 13.8 | `noSingletonVariance` | The two label-specific functions are chosen before the universal quantifier over a and b. Their mixed difference vanishes identically, contradicting 13.7. This excludes every deterministic estimator based only on the sampled label and value under this design. |
| 13.9 | `negativeEstimate` | Substituting marginal 1/2 and pair probability 1/10 gives two diagonal terms of 2 and two cross terms of −6. The four equalities check the full-sample estimate −8, its expectation 4/5, the total estimator’s mean 2 and its variance 4/5. This is a numerical expansion of 13.4. |

### Two checks on the meaning of variance estimation

**From totals to means.** For two of three units, the diagonal joint probabilities are 2/3 and the off-diagonal ones are 1/3. In 13.4 the observed values a and b contribute 3a²/4 and 3b²/4 on the diagonal and −3ab/4 in each off-diagonal cell. The sum is 3(a − b)²/4. The estimated mean divides the estimated total by three, so division of its variance by nine gives (a − b)²/12 as in 13.5.

**Sign of the estimate.** As an additional arithmetic check, take two unit values both equal to one. Let the empty sample and the full sample each have probability 1/10 and each singleton have probability 2/5. Both marginal probabilities equal 1/2. For the full sample the estimator in 13.4 yields 2 + 2 − 6 − 6 = −8. Each singleton yields 2 and the empty sample yields 0. The expected estimate is 4/5, exactly the variance of the expanded total with possible values 0, 2 and 4. A negative realization therefore coexists with unbiasedness. Taking a square root on every draw would be invalid.
