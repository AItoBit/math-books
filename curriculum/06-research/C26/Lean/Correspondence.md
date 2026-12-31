# C26 • Reading the formal statements

For each entry, open the numbered argument in [the book](../C26.lean). The second column names the inline theorem. In the third column, `Fit.plane` means `C26.Fit.plane` in [Fit.lean](C26Lab/Fit.lean). Names follow the same convention in every companion module.

These 950 draft entries connect mathematical claims with the inline statements checked by Lean 4.36.0. Some use explicit inputs such as a factorization, moment bounds or a tail estimate. A check of the consequence leaves the derivation of such inputs separate. The table covers every numbered argument. The scope column records inputs and limitations. The links do not certify all surrounding prose. Unnumbered arguments require separate review. The finite sign [supplement](C26Lab/Formalization.lean) also treats parts of Chapters 46–48.

The scalar results use Lean's standard algebraic interfaces. For instance a statement quantified over an ordered field applies to real arithmetic given those instances. This project does not construct the real numbers. Running [verify.py](verify.py) checks both sets of names, the order of statements and arguments, and axiom dependencies. Mathematical correspondence requires reading the hypotheses and the conclusion.

| Item | Inline | Companion results | Scope and inputs |
| --- | --- | --- | --- |
| 1.1 | `cfLossPair` | `Risk.pair_loss`, `Risk.minimax`, `Risk.optimum` | Allow a coefficient in any ordered commutative ring. The fixed visible response adds one unit of loss. At zero both losses reach two. |
| 1.2 | `cfBudget` | `Query.hit_iff`, `Query.wins_bound`, `Query.necessary`, `Query.last_candidate`, `Query.path_bound`, `Risk.fit_sign`, `Risk.solver_budget` | The zero-answer path counts distinct candidates. Its cost is bounded by a genuine run. Loss strictly below two implies the correct sign. The randomized extension assumes constant preservation, additivity and monotonicity on bounded counts. |
| 1.3 | `cfFifteen` | `Design.ticket_iff`, `Design.ticket_unique`, `Design.visit_count`, `Design.scan_run`, `Design.no_repeat`, `Design.threshold`, `Risk.loss_lower`, `Risk.loss_upper` | A uniform ticket selects twelve positions and a fallback sign. Each promised input earns 819 successes in 910 trials. The converse permits adaptive calls and arbitrary seed averages satisfying the stated laws. |
| 1.4 | `cfAmortized` | Inline only | Integer costs and strict comparison. Equality at ten fits is insufficient. |
| 1.5 | `cfTwoFiles` | Inline only | One real coefficient and N=n+1 rows. Equality of observed pairs is pointwise on any sample missing the designated label. |
| 1.6 | `cfChangedFit` | Inline only | Completing the square gives an identity for every coefficient, so uniqueness also holds for a single row. |
| 1.7 | `cfDecode` | Inline only | The target has magnitude one. Exact fit at zero optimum and strict success below loss two use separate implications. |
| 1.8 | `cfPositiveMistake` | Inline only | This numerical witness refutes the converse from correct sign to small loss. |
| 1.9 | `cfFallback` | Inline only | The same conditional probability q is used on every miss. The mean is constant and the worst sign determines the optimum. |
| 1.10 | `cfOppositeReadings` | Inline only | One symmetric constant matrix and two specified sign vectors give cancelling errors of arbitrarily large magnitude. |
| 1.11 | `cfStoredBasis` | Inline only | The tags distinguish dense arrays. The count excludes padding and assumes full storage of the square core. |
| 1.12 | `cfBlockStorage` | Inline only | The difference is in bytes at eight bytes per scalar. The theorem evaluates storage for the two specified shapes. |
| 2.1 | `cfPythagoras` | `Fit.plane`, `Fit.pythagoras`, `Fit.projection`, `Fit.minimum`, `Fit.prediction`, `Fit.normal_iff`, `Fit.solution_set` | The plane identity extends to finite vectors. Projection uses a supplied factorization with orthonormal columns and onto coefficient map. The normal equation characterization works independently of that factorization. |
| 2.2 | `cfResolved` | `Fit.basis`, `Fit.resolved`, `Fit.coefficient_gap`, `Fit.coefficient_optimum` | The two columns along and across (3,4) resolve each response into its fitted and residual parts. Clearing denominators precedes optimization. |
| 2.3 | `cfUnavoidable` | `Fit.example_triangle`, `Fit.example_values`, `Fit.example_optimum` | The optimum coefficient is two and the squared residual is 25. The theorem tests optimality against every coefficient. |
| 2.4 | `cfSingular` | `Fit.duplicate_sum`, `Fit.all_pairs`, `Fit.length_gap`, `Fit.shortest_pair` | The duplicated column makes the sum identifiable. The norm gap singles out (1,1) among all optimal pairs. |
| 2.5 | `cfCoordinateFactors` | Inline only | An orthonormal basis of the range is supplied. The adjoint of the associated isometry retrieves all reduced coordinates. |
| 2.6 | `cfThin` | Inline only | Choosing an orthonormal basis of the range gives a factor with rank A labels, including an empty family. |
| 2.7 | `cfTriangular` | Inline only | Full column rank permits ordered Gram–Schmidt. The vanishing statement uses a column label smaller than the row label. |
| 2.8 | `cfProjectionGap` | Inline only | Compare squared distances to an arbitrary point of the range. Equality forces the predicted point. |
| 2.9 | `cfOptimalProjection` | Inline only | The normal equation and the projection equation pick out the same coefficients, with no injectivity assumption. |
| 2.10 | `cfReducedLoss` | Inline only | The irreducible part of the loss is independent of x. Surjectivity makes matching the reduced data possible. |
| 2.11 | `cfNullCost` | Inline only | Active means perpendicular to the kernel. A competing preimage differs by a kernel vector, so its excess cost is a square. |
| 2.12 | `cfUniqueActive` | Inline only | The shortest fit is unique even if several coefficients give the fitted point. |
| 2.13 | `cfRetain` | Inline only | The retained family consists of actual images of input basis vectors. Selection precedes the orthonormal change of coordinates. |
| 2.14 | `cfHundredInputs` | Inline only | The factorization has surjective coefficient projection and isometric synthesis. Rank-nullity gives 98 free coordinates at fixed prediction. |
| 2.15 | `cfDecoderGap` | Inline only | An arbitrary function of the prediction returns the same point on the two inputs. The triangle bound allows even the zero kernel vector. |
| 3.1 | `cfPredict` | `Scale.predict`, `Scale.activeScale` | The lower scale is positive. The coordinate proof adds the assumed per-coordinate inequalities. For a finite real design, see 3.5–3.10 for the construction of these coordinates. |
| 3.2 | `cfRoundedGram` | `Scale.exactFile`, `Scale.nearestOne`, `Scale.gramRounds`, `Scale.hundredth` | Nearest-grid comparison ranges over all integers. The perturbation is strictly inside the rounding cell. Ties need no convention. |
| 3.3 | `cfArea` | `Scale.gramArea` | Expand the Gram determinant as a polynomial in four entries. |
| 3.4 | `cfNull` | `Scale.nullLine`, `Scale.separated` | Opposite displacements leave a sum unchanged. The separation can exceed a prescribed distance. |
| 3.5 | `cfSingularAxes` | Inline only | The eigenbasis of the Gram operator gives the cross term for every x. Vanishing singular values are allowed. |
| 3.6 | `cfImageEnergy` | Inline only | Parseval in the right basis weights direction i by the square of its gain, including the null directions. |
| 3.7 | `cfActiveAxes` | Inline only | The rank determines exactly which images can be normalized. The active left vectors form an orthonormal family. |
| 3.8 | `cfPinvProjection` | Inline only | The inverse formula takes reciprocals only on the active labels. The projection and active-space conclusions allow use of 2.12. |
| 3.9 | `cfLeastGain` | Inline only | Positive rank provides a last active vector attaining equality. The lower estimate holds on the active space. |
| 3.10 | `cfAmplification` | Inline only | The upper bound for changes of the shortest fit is sharp on a last active left vector. |
| 3.11 | `cfSmallResidual` | Inline only | The positive diagonal perturbation depends on the prescribed tolerance. The separation in coefficient space stays equal to one. |
| 3.12 | `cfGramNorms` | Inline only | Assume nonempty input and full column rank. Both extrema are attained before taking the ratio. |
| 3.13 | `cfGramThreshold` | Inline only | The perturbation ranges over linear maps within the stated gain bound. This is a worst-case threshold for singularity. |
| 3.14 | `cfCompact` | Inline only | Compact synthesis recovers the operator on all inputs. Active right vectors span the orthogonal complement of the kernel. |
| 3.15 | `cfGridTie` | Inline only | The grid is indexed by all integers. Exactly the adjacent two indices minimize squared distance at a midpoint. |
| 4.1 | `cfEnergyBound` | `Energy.budget` | A finite list and an upper bound on its entries suffice. |
| 4.2 | `cfPlaneProbe` | `Energy.plane`, `Energy.row_mean`, `Energy.matrix_mean` | Average over the complete fair sign experiment. Finite summation gives the Frobenius identity for a rectangular matrix. |
| 4.3 | `cfPreference` | `Energy.bands_peak`, `Energy.compare_three`, `Energy.peak_change`, `Energy.frob_change` | Worst squared gains are attained on a coordinate axis. The sign mean compares 9 with 12 and the peak compares 9 with 4. |
| 4.4 | `cfTailCount` | `Energy.tail_inverse`, `Energy.tail_norms`, `Energy.threshold`, `Energy.largest_rank` | For the displayed diagonal family the tail count is at most 100. A witness realizes 101 positive spectral entries. |
| 4.5 | `cfProbeEnergy` | Inline only | Use integrable coordinate products and the identity raw second moment. Expansion works for a rectangular matrix. |
| 4.6 | `cfConstantProbe` | Inline only | The constant scalar has raw second moment one and centered variance zero. |
| 4.7 | `cfFrameEnergy` | Inline only | The two coordinate systems are orthonormal bases. The entry sum is invariant and equals the sum of squared gains. |
| 4.8 | `cfTopGain` | Inline only | An input direction attaining the maximum requires a nonempty sphere. The homogeneous inequality also handles zero input dimension. |
| 4.9 | `cfStableRank` | Inline only | Positive rank makes division by the top squared gain legal. The upper endpoint counts active labels. |
| 4.10 | `cfSketchRank` | Inline only | A strictly positive lower factor gives injectivity on the range alone. The target dimension must dominate that range dimension. |
| 4.11 | `cfBlindTest` | Inline only | Proper image supplies an omitted unit vector. Complementary projection vanishes on all tested inputs and attains gain one. |
| 4.12 | `cfBandTest` | Inline only | Symmetry and a nonnegative threshold relate a two-sided quadratic bound, the spectral interval and the gain bound. |
| 4.13 | `cfCompressedGram` | Inline only | The Gram error is compressed to the tested coordinates. The conclusion controls every vector in that subspace. |
| 4.14 | `cfEnergySuffices` | Inline only | A squared entry budget bounds the gain. Symmetry allows the additional quadratic conclusion. |
| 4.15 | `cfCenteredProbe` | Inline only | Square integrability gives integrable pair products. Centering converts covariance to raw second moments before 4.5. |
| 5.1 | `cfAdaptive` | `Angles.erasures`, `Angles.adaptive` | Count fixed-axis successes and evaluate the erased axis chosen after the map. |
| 5.2 | `cfCondition` | `Angles.condition`, `Angles.sharp_plane` | The nonnegative condition bound satisfies its defining squared equation. The cutoff is three fifths. The plane example attains both endpoint gains. |
| 5.3 | `cfPolar` | `Angles.polar`, `Angles.unit_pair` | Combine the two signed errors with the stated cross-term relation. |
| 5.4 | `cfAxesOnly` | `Angles.hidden_term` | Testing two axes leaves the inner product uncontrolled. The difference direction is annihilated. |
| 5.5 | `cfExtendSpace` | Inline only | Extend a fixed subspace to the specified dimension in a finite-dimensional ambient space. Both rank inequalities are necessary. |
| 5.6 | `cfFixedSpace` | Inline only | The containing subspace is chosen before observing the map. A single event inclusion transfers the risk. |
| 5.7 | `cfUnitPair` | Inline only | Apply the squared norm band to the sum and difference of unit vectors. The parallelogram identity makes their total squared length four. |
| 5.8 | `cfArbitraryPair` | Inline only | The zero inputs require separate cases. Normalization of each nonzero input gives a product of two lengths. |
| 5.9 | `cfAdaptivePair` | Inline only | Both random outputs must live in one fixed space. The exceptional set is contained in the failure set for that space even with communication. |
| 5.10 | `cfPairRatio` | Inline only | The lower bound is positive on the unit sphere. Taking the square root after division bounds the ratio of lengths. |
| 5.11 | `cfRootCutoff` | Inline only | The threshold three fifths concerns the upper bound. An individual operator can have a smaller condition number. |
| 5.12 | `cfLostAfterDraw` | Inline only | The restriction to W cannot be injective when the output dimension is smaller. The direction may depend on the map. |
| 5.13 | `cfProtectedLabels` | Inline only | A prescribed set of axes survives precisely when it avoids the deleted coordinate. The adaptive choice uses information unavailable to a fixed test. |
| 5.14 | `cfBilinearFromNorm` | Inline only | The operator norm controls the image of the second vector. Cauchy–Schwarz then gives a bilinear bound without a symmetry assumption. |
| 5.15 | `cfLooseBand` | Inline only | Two explicit diagonal maps obey the same uniform bounds. Their gains on the axes suffice to separate the two decisions. The theorem does not require finding the supremum of a ratio. |
| 6.1 | `cfTransfer` | `Transfer.cleared`, `Transfer.exact_transfer`, `Transfer.comparison` | Use the two residual bands and a sketched comparison. The matrix version takes a common embedding as an input. |
| 6.2 | `cfTenPercent` | `Transfer.cutoff`, `Transfer.ten_percent`, `Transfer.recover`, `Transfer.columns`, `Transfer.kernel`, `Transfer.consistent` | A strictly positive lower band allows cancellation. The consistent case compares losses without dividing by the zero optimum. |
| 6.3 | `cfBadResponse` | `Transfer.bad_response`, `Transfer.exceeds`, `Transfer.integer_budget` | The one-row sketch preserves the first column and can return an arbitrarily large original loss. The integer budget has an explicit witness. |
| 6.4 | `cfTolerance` | `Transfer.approximate`, `Transfer.tolerance`, `Transfer.integer_tolerance` | Insert the allowed additive tolerance before converting to original loss. Both integer endpoints are tested. |
| 6.5 | `cfResidualIn` | Inline only | The augmented span contains the response and every prediction, hence also their difference. |
| 6.6 | `cfAnyReference` | Inline only | The lower band is applied to the candidate and the upper band to its competitor. Only the latter is multiplied by the nonnegative comparison factor. |
| 6.7 | `cfRandomReference` | Inline only | Each realization satisfies the comparison on the same good set. Outer measure monotonicity requires no measurable choice of iterates. |
| 6.8 | `cfExactResponse` | Inline only | Zero comparison loss forces the candidate residual to vanish. Different coefficients may still give the same prediction. |
| 6.9 | `cfAugmentedSize` | Inline only | Adjoining a vector increases rank by one precisely outside the original range. |
| 6.10 | `cfKernelFromLower` | Inline only | The positive lower band needs to hold only on predictions. It prevents the composition from killing a nonzero prediction. |
| 6.11 | `cfSameSolutions` | Inline only | Translate both solution sets by the same exact solution. Kernel equality suffices once the response is attainable. |
| 6.12 | `cfStopFromLower` | Inline only | The lower certificate is uniform in the reference. Its inequality survives multiplication by a nonnegative scalar. |
| 6.13 | `cfStalledFit` | Inline only | A repeated coefficient gives zero step size with an arbitrarily large loss gap for the two-row design. |
| 6.14 | `cfAdditiveRatio` | Inline only | A small but positive optimum makes the fixed additive allowance arbitrarily expensive in relative terms. |
| 6.15 | `cfLossUnits` | Inline only | The square comparison requires both norms and the multiplier to be nonnegative and includes a vanishing reference norm. |
| 6.16 | `cfResidualBudget` | Inline only | For 0 ≤ e < 1 the quantified implication is equivalent to e ≤ 21/221. The reverse test has optimal reference norm one. |
| 7.1 | `cfAngle` | `Transfer.metric`, `Transfer.pairing`, `Transfer.polar`, `Transfer.sharp_transfer`, `Transfer.budget`, `Transfer.ratio` | Derive the angle inequality for original and compressed minimizers from the augmented embedding. The final loss comparison is stated with denominators cleared. |
| 7.2 | `cfPrecision` | `Transfer.precision`, `Transfer.sizes` | Compare the squared cutoffs for loss factor 101/100 and a common inverse-square size law. |
| 7.3 | `cfMetric` | `Transfer.extremal_metric`, `Transfer.numeric_gram`, `Transfer.numeric_fit`, `Transfer.sharpness`, `Transfer.real_root` | The perturbation norm, a triangular sketch and the attaining fit are explicit. The optional symmetric root takes a scalar with square ten. |
| 7.4 | `cfTriple` | `Transfer.perturbation`, `Transfer.scaled_gram`, `Transfer.factor_energy`, `Transfer.eigenvectors`, `Transfer.all_plane`, `Transfer.definite`, `Transfer.family_fit`, `Transfer.family_ratio` | Positive Pythagorean lengths yield the spectral bounds, witnesses, compressed minimizer and loss ratio. |
| 7.5 | `cfAngleFromBand` | Inline only | The two orthogonality identities are in different spaces. Cancel a positive length only in the nonzero case. |
| 7.6 | `cfLossFromBand` | Inline only | Combine the angle estimate with the original Pythagorean identity. The product form remains meaningful without dividing by the loss. |
| 7.7 | `cfPerpOfMinimum` | Inline only | The competitor can move in any coefficient direction. Optimality yields orthogonality to its prediction. |
| 7.8 | `cfSharpMinima` | Inline only | The difference of predictions lies in the range. Apply the two optimality statements there before invoking the angle estimate. |
| 7.9 | `cfUniformMinima` | Inline only | A fixed augmented space controls every pair of optimizers on the same event. The positive denominator requires distortion below one. |
| 7.10 | `cfTwoExcesses` | Inline only | The linear and quadratic excess factors are compared on the closed interval from zero to one half. |
| 7.11 | `cfExtremalRoot` | Inline only | The two eigenvectors span the plane. The constructed symmetric square root is checked on arbitrary inputs. |
| 8.1 | `cfFourth` | `Fourth.four_choices`, `Fourth.fair_second`, `Fourth.fair_fourth`, `Fourth.fair_variance` | Compute the fourth moment for an arbitrary finite list under recursive independent fair averaging. The mixed coefficient for two entries is six inside the average. |
| 8.2 | `cfDependent` | `Fourth.product_rule`, `Fourth.uniform_triples`, `Fourth.histogram`, `Fourth.dependent_moments`, `Fourth.independent_comparison` | Enumerate the dependent experiment and compare its exact centered second moment of the squared output with the independent estimate. |
| 8.3 | `cfAverage` | `Fourth.variance_sum`, `Fourth.cancel_bound`, `Fourth.average_bound` | A linear expectation, centered summands, zero mixed moments and individual second moment bounds suffice on a nonempty list of distinct indices. |
| 8.4 | `cfRepeat` | `Fourth.copies`, `Fourth.unchanged`, `Fourth.two_values`, `Fourth.no_hit`, `Fourth.zero_probability` | Any positive number of repeats gives the same two possible readings. No independence assumption on copies enters the impossibility result. |
| 8.5 | `cfFairCoordinate` | Inline only | The law supported on the two signs gives the two moments and the required integrability. |
| 8.6 | `cfTwoWiseEnergy` | Inline only | Pairwise independence kills the mixed terms of a finite expansion. No independence between different rows is used. |
| 8.7 | `cfAxisExact` | Inline only | With only one possible nonzero coordinate the sign disappears after squaring, even under adaptive selection. |
| 9.1 | `cfMarkov` | Inline only | Integer threshold and a finite list of nonnegative integer charges. |
| 9.2 | `cfRepeatBudget` | `Median.reciprocal`, `Median.cheapest`, `Median.sizes` | The quoted union estimate is an input. The least certified odd block count is 17. At 256 rows per block this costs 4352 rows. |
| 9.3 | `cfMedian` | `Median.robustness` | Split a sorted odd list at its middle. On either bad side the other half contains every good entry, including in the presence of ties. |
| 9.4 | `cfNotLinear` | `Median.parallelogram`, `Median.obstruction` | Every finite-dimensional linear image satisfies a parallelogram identity. Four evaluations of the median violate it. |
| 9.5 | `cfCeilingCost` | Inline only | The upper bound on the rounding surcharge is strict because the finite family is nonempty. The tail count includes equality. |
| 9.6 | `cfNearestThreshold` | Inline only | Nearest rounding can cross a fractional threshold downward. An integer threshold is protected by monotonicity at integers. |
| 9.7 | `cfRepeatCutoff` | Inline only | For a positive failure budget use strict monotonicity of the logarithm. The integer parameter is already nonnegative. |
| 10.1 | `cfTilts` | `Tilt.tilts` | For positive p below q, check both choices of tilt, their signs and positive tilted precisions. The Gaussian integral is treated in 10.5. |
| 10.2 | `cfIntegrands` | `Tilt.integrands` | Compare the rational integrands pointwise on the stated interval. The analytic integration appears in 10.7. |
| 10.3 | `cfGaussianBudget` | `Tilt.seven_tenths`, `Tilt.confidence`, `Tilt.tail` | Use the supplied tail estimate and exponential laws including the tangent bound. Forty small steps certify the numerical logarithm bound and 1882 rows suffice. |
| 10.4 | `cfScaling` | `Tilt.scaling` | Both bounds are functions of the same product of row count and squared distortion. Quadrupling the count compensates for halving the distortion. |
| 10.5 | `cfSquareGaussian` | Inline only | Exact. Multiply the density by the exponential weight, check the positive precision and evaluate the resulting integral. Integrability is proved over the Gaussian measure. |
| 10.6 | `cfIndependentSquares` | Inline only | Exact. Independent measurable normal variables remain independent after squaring. Transfer each tilted moment and its integrability by equality in law, then take the product. |
| 10.7 | `cfGaussianRates` | Inline only | Exact. Differentiate both rate functions, integrate on the stated interval and compare the derivatives with the linear lower bounds. |
| 10.8 | `cfGaussianTail` | Inline only | Exact. Check both tilts, apply the exponential Markov inequalities and combine the two tails of the normalized squared sum. |
| 10.9 | `cfGaussianProjection` | Inline only | Exact for independent standard Gaussian vector rows and a fixed unit vector. The linear functional has variance one and transfers both row laws and independence. |
| 10.10 | `cfPerRowObjective` | Inline only | Subtract the linear charge after taking the log of the moment generating function. The scale is the row count. |
| 10.11 | `cfTiltGap` | Inline only | The change of variable is positive throughout the open domain of the tilt, allowing the logarithm law. |
| 10.12 | `cfTiltOptimal` | Inline only | The log inequality has equality only at one in the transformed variable. This determines the unique minimizing tilt. |
| 10.13 | `cfBothTilts` | Inline only | The two optimized objectives have opposite tilts. The rate in each tail is the negative of its minimum. |
| 10.14 | `cfRateScales` | Inline only | The two rates and the logarithm magnitudes are bounded on 0 < e ≤ 1/2 using the earlier integral estimates. |
| 10.15 | `cfRateLoss` | Inline only | An admissible pair of approximate logarithms erases both rates for each positive error budget. The perturbations need not be outputs of a fixed rounding rule. |
| 11.1 | `cfPairsFormula` | `Locations.precisely`, `Locations.twice`, `Locations.same_ray`, `Locations.no_pairs`, `Locations.shared_draw`, `Locations.matched` | The inline list has exact membership, no duplicates and the required length. The companion uses that same list on a shared probability space. A bound on paired failures requires a joint lower estimate within each block. |
| 11.2 | `cfSimplex` | `Tilt.seven_tenths`, `Locations.simplex`, `Locations.pair_threshold` | The direct exponential proof certifies risk at most 1/100 for 101 labels at 448 rows, given each fixed-pair tail estimate and the exponential laws. The Gaussian estimate is proved separately in 11.8–11.9. |
| 11.3 | `cfMargin` | `Locations.neighbor` | The strict comparison in the book is over an ordered ring. The companion gives the approximate nearest-neighbor guarantee on a simultaneous distance event, allowing a subsequent choice of query within the file. |
| 11.4 | `cfLostDirection` | `Locations.row`, `Locations.column`, `Locations.difference`, `Locations.scaled`, `Locations.linear`, `Locations.range_iff`, `Locations.orthogonal`, `Locations.on_axes`, `Locations.generated`, `Locations.killed`, `Locations.obstruction` | The book computes explicit coordinate lists. The companion treats arbitrary indices without permuting the lists. Given an inverse dimension, it proves linearity, idempotence, the perpendicular residual, the axis and difference laws and the all-ones obstruction. |
| 11.5 | `cfFailureUnion` | Inline only | Exact. An arbitrary measure on one measurable space. The two-set inequality is the induction step for the explicit list union, including the empty list. |
| 11.6 | `cfUniformFailure` | Inline only | Exact. Each listed event has measure at most p. Summation yields the length bound; the decision budget follows by transitivity. There is no independence premise. |
| 11.7 | `cfPairFailure` | Inline only | Exact conditional aggregate bound. Each event has a supplied tail bound. The event list comes from the duplicate-free pair enumeration, so the coefficient is the full N(N−1). |
| 11.8 | `cfGaussianRelative` | Inline only | Exact. Zero directions cannot fail. Homogeneity, normalization and measure monotonicity transfer the fixed unit-vector estimate. |
| 11.9 | `cfGaussianPairs` | Inline only | Exact for fixed labelled points. Reverse differences and equal labels are handled in the event equality. The enumeration and measure union bound yield the full factor N(N−1). |
| 11.10 | `cfGaussianPairBudget` | Inline only | Exact. Exponentiate the logarithmic row threshold and cancel the reciprocal exponential. |
| 11.11 | `cfGaussianPairsExist` | Inline only | Exact. If every outcome failed, the failure event would have measure one, contradicting δ<1. |
| 11.12 | `cfEnergyRows` | Inline only | Dividing each row by the square root of the positive count gives exactly the normalized energy. |
| 11.13 | `cfWholeLine` | Inline only | Multiplication by any signed real rescales both energies by the same nonnegative square. Zero is included. |
| 11.14 | `cfLineBudget` | Inline only | Arbitrary families covered by r fixed lines reduce to r tests. The left side uses outer measure when the event is not known measurable. |
| 11.15 | `cfQueryOnly` | Inline only | A fixed query and N candidates use N differences. Selection after observing the sketch requires a different simultaneous event. |
| 11.16 | `cfWrongTie` | Inline only | The diagonal linear map preserves the band on the whole plane. The specified strict-win rule returns the other candidate at equality. |
| 12.1 | `cfPacking` | `Nets.extend`, `Nets.packing` | The integer estimate is exact. The companion obtains a covering list by extending separated lists. Disjoint-ball volume comparison is an input of this companion result and is separately proved by 12.5. |
| 12.2 | `cfAbsorb` | `Nets.split_error`, `Nets.absorb`, `Nets.capture`, `Nets.quarter` | A two-term expansion of the actual matrix form and a cover lead to the norm estimate. Attainment on a unit vector and two bilinear bounds are supplied. Existence of the extreme eigenvector is external. |
| 12.3 | `cfAugmentedCount` | `Nets.row_count`, `Nets.response` | With at most nine to the thirteenth power tests, a common one-direction bound and exponential laws imply risk at most 1/64 with 5287 rows. The dimension and the single-direction law are inputs. Theorem 12.12 proves the Gaussian estimate over a whole fixed subspace. |
| 12.4 | `cfNetChoice` | `Nets.tradeoff` | Compare both coefficients using monotonicity and the power rule for a logarithm on positive integers. Optimizing the proof imposes no necessity claim. |
| 12.5 | `cfVolumePacking` | Inline only | Exact. Compare disjoint balls by additive Haar scaling and cancel the finite positive unit volume. |
| 12.6 | `cfRadiusNet` | Inline only | Exact. At any positive radius the packing bound gives a finite insertion budget. The construction terminates at a cover. |
| 12.7 | `cfQuarterNet` | Inline only | Exact. Substitute radius one quarter and the bound nine to the dimension in 12.6. |
| 12.8 | `cfQuarterCapture` | Inline only | Exact for self-adjoint operators on nonzero finite-dimensional real inner-product spaces. Compactness and the Rayleigh identity give the worst unit direction. |
| 12.9 | `cfSubspaceSelfAdjoint` | Inline only | Exact. The adjoint fixes each real rank-one term and the identity, and commutes with the required linear operations. |
| 12.10 | `cfSubspaceEnergy` | Inline only | Exact. Expand the adjoint rank-one sum to identify the quadratic error at every input. |
| 12.11 | `cfSubspaceFailureMeasurable` | Inline only | Exact. Each fixed-vector failure set is open in the finite row product, and the random row tuple is measurable. |
| 12.12 | `cfGaussianSubspace` | Inline only | Exact for fixed linear isometries and independent standard Gaussian rows. The finite net is chosen before sampling, and the same sketch is tested at every point. |
| 12.13 | `cfGaussianSubspaceBudget` | Inline only | Exact. Exponentiating the dimension and confidence threshold gives the desired probability bound. |
| 13.1 | `cfCosh` | `Binary.even`, `Binary.coefficients` | The product of even factors equals two to the power k times the factorial of k. This proves the denominator comparison. The convergent series comparison and product bound appear in 13.7. |
| 13.2 | `cfLowerTilt` | `Binary.optimum`, `Binary.quadratic_steps`, `Binary.quadratic`, `Binary.remainder`, `Binary.one_row`, `Binary.many_rows`, `Binary.lower_tail` | The minimum and equality case hold over an ordered field. For an Archimedean field with the four exponential laws, the proof also derives the one-sided probability bound for a finite rectangular array of independent fair signs. |
| 13.3 | `cfMomentLoss` | `Binary.single`, `Binary.exact_rows`, `Binary.axis_tail`, `Binary.losses`, `Binary.pair_law`, `Binary.twelve`, `Binary.cutoff`, `Binary.shifted_law`, `Binary.shifted_twelve` | An axis can have any number of zeros on either side. The lower event is impossible, both analytic losses are strict at positive tilt, and the independent two-coordinate calculations give exact twelve-row threshold masses. |
| 13.4 | `cfSignRows` | `Binary.sign_budget` | The fixed list and one-point bound imply the risk target at 3316 rows. The list size and two-sided estimate are hypotheses. The sign upper tail is proved in 13.11. The companion budget takes a two-sided estimate as an input. Corollary 13.27 now proves the probability claim in the actual sign model. |
| 13.5 | `cfFairSignMGF` | Inline only | Exact. Integration against the two-atom fair-sign law gives the hyperbolic cosine. |
| 13.6 | `cfSignLinearMGF` | Inline only | Exact. Finite independence gives the product of moments and integrability for every real tilt. |
| 13.7 | `cfSignCoshProduct` | Inline only | Exact. Mathlib proves the termwise comparison of the convergent even series. A nonnegative product comparison gives the weighted result. |
| 13.8 | `cfSignLinearTails` | Inline only | Exact. Both Markov applications use real tilts. The coefficient vector has squared norm one. |
| 13.9 | `cfSquareFromLinear` | Inline only | Exact given a measurable linear variable with integrable subgaussian tilts. Tonelli swaps the order. The resulting finite Gaussian moment proves integrability of the square tilt. |
| 13.10 | `cfSquareSumUpper` | Inline only | Exact for independent row readings with the stated moment bounds. The Markov optimization uses the real logarithmic estimate from 10.7. |
| 13.11 | `cfFairSignUpper` | Inline only | Exact for unit input, independent fair entries within each row and independent rows. The row moment hypotheses are supplied by 13.6 and 13.7. |
| 13.12 | `cfWeightedSignLaw` | Inline only | Exact. The pushforward of the fair two-atom law gives the weighted law, including coincident atoms. |
| 13.13 | `cfSignSumLaw` | Inline only | Exact. Independence gives the convolution law and the average of the two translations. |
| 13.14 | `cfSignExpectation` | Inline only | Exact. Under integrability of both translates, integration gives their semisum and integrability for the mixed law. |
| 13.15 | `cfPartialRowMeas` | Inline only | Exact. Finite sums of measurable weighted entries are measurable. |
| 13.16 | `cfPartialRowIntegral` | Inline only | Exact. For any measurable real function, insertion and the two translates yield integrability by finite induction. |
| 13.17 | `cfSignRowMoments` | Inline only | Exact. The second and fourth moments follow from the two-branch polynomial expansions and induction. |
| 13.18 | `cfNegativeExpQuadratic` | Inline only | Exact. Multiply the positive exponential series estimate by the nonnegative negative-tilt polynomial. |
| 13.19 | `cfNegativeSquareTilt` | Inline only | Exact under the displayed real moments and integrability hypotheses. Unit input provides those moments through 13.17. |
| 13.20 | `cfIndependentSignLower` | Inline only | Exact. Independent row integrals multiply and the negative tilt is optimized at one third of the tolerance. |
| 13.21 | `cfFairSignLower` | Inline only | Exact. The weighted two-atom law and unscaled unit row give the moment hypotheses on the same probability space as 13.11. |
| 13.22 | `cfFairSignTails` | Inline only | Exact for the inclusive relative error event. It uses the union of the two inclusive tails and the rate comparison. |
| 13.23 | `cfQuarterNetTransfer` | Inline only | Exact given a strict failure bound for every fixed ambient unit vector at half tolerance. The net is fixed before the draw. |
| 13.24 | `cfSignUnitVector` | Inline only | Exact. Coordinate expansion identifies the energy with the average of squared sign readings. The strict event is contained in the inclusive event. |
| 13.25 | `cfSignEmbedding` | Inline only | Exact for the sign matrix law and fixed subspace. Applying the transfer at half tolerance gives the full dimension-dependent bound. |
| 13.26 | `cfSignEmbeddingBudget` | Inline only | Exact. The logarithmic row threshold implies the requested probability budget. |
| 13.27 | `cfSign3316` | Inline only | Exact. The real exponential series certifies the logarithmic bound and the sign model gives the actual failure probability. |
| 13.28 | `cfAgreementCount` | Inline only | Choose the agreement set and one sign per row. These choices determine both columns even at the endpoints of the count. |
| 13.29 | `cfAgreementMass` | Inline only | Normalize the count by the size of the full two-column sample space. Unattainable match counts have zero mass. |
| 13.30 | `cfAgreementEnergy` | Inline only | A matching row contributes a correction of four times the coordinate product to the baseline. Its sign is unrestricted. |
| 13.31 | `cfTieCriterion` | Inline only | The test works without dividing by either coordinate. A witness count must be between zero and the number of rows. |
| 13.32 | `cfUnitPairBoundary` | Inline only | For the input of two ones a tie needs exactly a quarter of the rows to agree. At twelve rows the boundary has mass 55/1024. |
| 14.1 | `cfPairStage` | `Walsh.butterfly`, `Walsh.balanced`, `Walsh.linear`, `Walsh.isometry`, `Walsh.inverse` | All binary depths. The normalized transform uses a scalar h with 2h² equal to one. The algebra works for either sign of h. |
| 14.2 | `cfStageCost` | `Walsh.width`, `Walsh.all_wires`, `Walsh.operations` | Binary words enumerate every wire once. The recursive sum and difference count omits normalization and data movement. |
| 14.3 | `cfMixedRow` | `Walsh.signed_law`, `Walsh.entry_sum`, `Walsh.simultaneous`, `Walsh.row_cap`, `Walsh.mass` | The same simultaneous entry event bounds all rows. Sign relabeling gives equality under every scalar test for a fixed output index. The actual tail allocation is now proved in 14.5–14.7. The deterministic cap and sum assume orthonormal columns. |
| 14.4 | `cfPeak` | `Walsh.entry`, `Walsh.signed_entry`, `Walsh.flat`, `Walsh.constant_image`, `Walsh.late_sign` | A signed coordinate subspace has exactly the stated row energy after clearing the dimension. The constant unit vector with entry h raised to k becomes a spike. A final sign cannot change its squared entries. |
| 14.5 | `cfMixEntryTail` | Inline only | Exact. Rescale by √n and apply both inclusive fair-sign tails to the strict squared-entry event. |
| 14.6 | `cfMixAllEntries` | Inline only | Exact. Finite subadditivity controls every row-column pair on the same draw. |
| 14.7 | `cfMixRowBudget` | Inline only | Exact. The logarithmic entry threshold gives the simultaneous bound for all rows. |
| 14.8 | `cfMixSignsSquare` | Inline only | Exact. Neither atom of the marginal law lies in the exceptional measurable event. |
| 14.9 | `cfMixGram` | Inline only | Exact. Expand finite sums, use orthogonality of H and cancel the products of identical signs. |
| 14.10 | `cfMixGramAE` | Inline only | Exact. The marginal support law and a finite intersection give an almost sure Gram identity. |
| 14.11 | `cfSampleFrameEnergy` | Inline only | Exact. For any coefficient vector, expansion and the column Gram identities preserve its squared length. |
| 14.12 | `cfMixRowCap` | Inline only | Exact. Apply W to its row and compare one squared coordinate with the full energy. |
| 14.13 | `cfMixTotalEnergy` | Inline only | Exact. Sum the squared entries by column and use the unit-energy hypotheses. |
| 14.14 | `cfMixCoordinateFlat` | Inline only | Exact. The embedding selects distinct coordinates. Their squared sign factors are one and the common entry square is 1/n. |
| 15.1 | `cfLinearNet` | `Walsh.linear_net`, `Walsh.direction`, `Walsh.near_reading`, `Walsh.coarse`, `Walsh.tight_pair` | Exact over the reals. The nonnegative half-radius comparison squares to the stated coarse factor. |
| 15.2 | `cfNormalization` | `Walsh.missing_factor`, `Walsh.sampling_bounds`, `Walsh.uniform_mean`, `Walsh.empirical_mean`, `Deviation.chord`, `Deviation.both_rates`, `Deviation.two_tails`, `Deviation.uniform_rows`, `Deviation.sketch_event` | Exact for every positive sample count and every choice of indices. The two real scaling factors give energies one and one quarter. |
| 15.3 | `cfConditional` | `Walsh.conditional`, `Walsh.ceiling_gap`, `Walsh.attained` | Exact. Split actual finite sets of failures by first-stage label. The unrestricted fibers have at most t elements. |
| 15.4 | `cfTwoFailures` | `Walsh.hundredth`, `Walsh.exact_budget`, `Walsh.dense_cost` | Exact for the probabilities in the exercise. The factorization discussion concerns the number of rows. |
| 15.5 | `cfSampleMaximumNormalizedRow` | Inline only | Exact given column orthonormality. A maximizing row exists for n positive, and the total energy and cap bound it. |
| 15.6 | `cfHalfNet` | Inline only | Exact. Specialize 12.6 to radius one half and the resulting packing bound. |
| 15.7 | `cfSampleUnitInner` | Inline only | Exact. Expand the squared distance between two unit vectors. |
| 15.8 | `cfSampleHalfCapture` | Inline only | Exact for nonzero rows and any supplied half-net. Normalize, choose a nearby unit point, and square the comparison. |
| 15.9 | `cfSampleHalfCaptureSharp` | Inline only | Exact. The two real coordinate vectors attain equality at distance one half. |
| 15.10 | `cfSampleMixedRowsHalfnet` | Inline only | Exact. Fix a half-net, test each mixed row against its points, and use the shared-draw finite union bound. |
| 15.11 | `cfSampleUniformAverage` | Inline only | Exact. The uniform law is normalized counting measure and integration gives the finite average. |
| 15.12 | `cfSampleNormalizedSampleEnergy` | Inline only | Exact for arbitrary nonnegative integer dimensions. Squaring the actual normalization gives the arithmetic mean of the scaled energies. |
| 15.13 | `cfSampleChord` | Inline only | Exact. Convexity at zero and s bounds the exponential at a reading between zero and B. |
| 15.14 | `cfSampleBoundedMgf` | Inline only | Exact under the stated boundedness and mean-one assumptions. The comparison controls integrability as well as the moment. |
| 15.15 | `cfSampleBoundedSumMgf` | Inline only | Exact. Independence factors the exponential moment at the same shared tilt. |
| 15.16 | `cfSampleLogTilt` | Inline only | Exact. The tangent inequality of the exponential at the logarithmic tilt gives optimality, with equality at that tilt. |
| 15.17 | `cfSampleLogOnePlusLower` | Inline only | Exact. Apply the logarithm bound at the reciprocal of one plus the argument. |
| 15.18 | `cfSampleLogRateDeriv` | Inline only | Exact on d greater than minus one. The derivative uses the chain and product rules. |
| 15.19 | `cfSampleSquareQuarterDeriv` | Inline only | Exact on the real line by the power rule. |
| 15.20 | `cfSampleLogUpperRate` | Inline only | Exact on the closed interval from zero to one. The mean value theorem compares the upper rate with the quadratic. |
| 15.21 | `cfSampleLogLowerRate` | Inline only | Exact on the half-open interval from zero to one. The mean value theorem compares the lower rate with the quadratic. |
| 15.22 | `cfSampleTiltPolynomial` | Inline only | Exact. Cubing the tangent bound and checking the nonnegative polynomial gives the fixed-tilt estimate. |
| 15.23 | `cfSampleTiltRate` | Inline only | Exact. Substitute the polynomial bound and collect the remaining terms. |
| 15.24 | `cfSampleBoundedSumTails` | Inline only | Exact. Both inclusive tails apply on the space of independent bounded readings with mean one. |
| 15.25 | `cfSampleFixedSamplingTails` | Inline only | Exact for uniform reads of a fixed orthonormal-column frame. The arithmetic mean has the same energy as the stated sketch. |
| 15.26 | `cfSampleFixedSamplingUniform` | Inline only | Exact. The quarter-net transfer uses the same row sample for all directions and bounds strict relative failure. |
| 15.27 | `cfSampleLogBudget` | Inline only | Exact. Exponentiate the logarithmic threshold and cancel the positive factors. |
| 15.28 | `cfSampleCombinedBudget` | Inline only | Exact. Integrate fiber measures on the product, using the conditional bound only on the measurable good set. |
| 15.29 | `cfSampleSampleAfterMixing` | Inline only | Exact. Construct the measurable joint event, apply the conditional bound to its fibers, and account for the null Gram exception. |
| 15.30 | `cfSampleSignedMixingAndSamplingBest` | Inline only | Exact under the flat real orthogonal mixing model and independent uniform sampling. The deterministic minimum chooses the row budget before randomization. |
| 15.31 | `cfSampleAttainCount` | Inline only | Exact. Count the actual failure fibers on the 100 by 100 table. |
| 16.1 | `rsPlane` | `Sensitivity.plane`, `Sensitivity.cauchy`, `Sensitivity.visible`, `Sensitivity.witness`, `Sensitivity.optimal`, `Sensitivity.nested`, `Sensitivity.units` | The cleared identity extends to a field. For an orthonormal basis the row score is the least nonnegative coordinate bound. A larger range increases it weakly. Right composition by an onto map preserves it given bases for both ranges. |
| 16.2 | `rsLeastScore` | Inline only | Exact. The Gram identity and squared Cauchy–Schwarz prove admissibility, with a separate zero-score case and a sharp positive case. |
| 16.3 | `rsGreatestRatio` | Inline only | Exact. Positive coefficient dimension ensures an attaining nonzero output even at score zero. |
| 16.4 | `rsNestedScore` | Inline only | Exact. Admissibility is preserved when restricting to the smaller range. |
| 16.5 | `rsEqualRangeScore` | Inline only | Exact. Apply the nested comparison twice. The theorem consumes range equality, proved for the concrete rescaling in 16.9. |
| 16.6 | `rsProjectionDiagonal` | Inline only | Exact. The coordinate-vector sum computes the diagonal for any matrix. The frame trace and cap are in 14.12–14.13. |
| 16.7 | `rsRegionGram` | Inline only | Exact. Two disjoint supports and the positive m yield the identity column Gram matrix. |
| 16.8 | `rsRegionScores` | Inline only | Exact. Compute the squared row lengths of both types of rows for m positive. |
| 16.9 | `rsRegionRange` | Inline only | Exact. Explicit coefficient maps in both directions prove equality of the ranges for m positive. |
| 16.10 | `rsRareRow` | `Sensitivity.regions`, `Sensitivity.rare` | Exact under the stated two-region design. The proof evaluates both real probabilities, using the frame and the equal-range result. |
| 16.11 | `rsDeletionGram` | Inline only | Exact. The omitted product and the original column Gram identity determine each entry. |
| 16.12 | `rsDeletionAction` | Inline only | Exact. Finite-sum distribution identifies the downdated action on every coefficient vector. |
| 16.13 | `rsDeletionDirections` | Inline only | Exact. Specialize the action to the row and to vectors with zero row reading. The formula applies to the zero row as well. |
| 16.14 | `rsDeletion` | `Sensitivity.determinant`, `Sensitivity.diagonal`, `Sensitivity.diagonal_sum`, `Sensitivity.cap`, `Sensitivity.drops_iff` | Exact for the displayed integer determinant identity. The general rank implication is proved separately in 16.17. |
| 16.15 | `rsDeletionSupport` | Inline only | Exact. The coordinate bound gives necessity. The row coefficient gives a witness when the score equals one. |
| 16.16 | `rsRestrictionLoses` | Inline only | Exact. Subtract the two represented outputs, and use zero for the reverse direction. |
| 16.17 | `rsColumnRankDrop` | Inline only | Exact. Apply rank-nullity on the image of the original design and identify the restricted kernel. The equality of the two represented ranges is explicit. |
| 16.18 | `rsRemoved` | `Sensitivity.removed`, `Sensitivity.repeated` | Exact for the integer mass inequality. The separate frame and common null vector in 16.19–16.20 certify the counterexample in the solution. |
| 16.19 | `rsRepeatedGram` | Inline only | Exact. The squares and mixed products of the explicit normalized columns give their Gram identity. |
| 16.20 | `rsMassCounterexample` | Inline only | Exact. Compute all three scores and exhibit a nonzero coefficient vector that both retained rows annihilate. |
| 17.1 | `rsUniformCoherence` | `Sensitivity.coherence` | Uses the finite maximizing row, frame trace and row cap, then the Chapter 16 inequality on represented outputs. The positive counts justify all divisions. |
| 17.2 | `rsUniformEnergy` | `Sensitivity.uniform` | Expectation for arbitrary unit outputs under uniform marginals. Independence is unnecessary. |
| 17.3 | `rsChargeReal` | `Sensitivity.contribution` | Real comparison with explicit positive denominators. |
| 17.4 | `rsDrawCutoff` | Inline only | The natural ceiling test covers zero numerator when b is positive. |
| 17.5 | `rsAllReadsIn` | Inline only | Product of probabilities of measurable inverse images for independent uniform draws. No draws gives the empty product. |
| 17.6 | `rsRegionSampleRank` | `Sensitivity.rank_test` | Rank–nullity and the two actual normalized readings. Covers a deterministic choice of labels with repetitions. |
| 17.7 | `rsRegionSampleScale` | Inline only | Preserves injectivity under any nonzero common scalar, including the positive sampling normalization. |
| 17.8 | `rsRegionFailureUnion` | Inline only | Finite events under the same probability measure. Positivity of s is used to prove disjointness. |
| 17.9 | `rsRegionRankFailure` | `Sensitivity.failures` | The event is defined using the rank of the sampled linear map. It equals the prior disjoint union. |
| 17.10 | `rsFourRowsFirst` | `Sensitivity.four_rows` | Exact threshold equivalence for the scalar failure formula, with the probability interpretation for positive s supplied by the preceding corollary. |
| 17.11 | `rsUniformSubsetMiss` | `Sensitivity.incidence`, `Sensitivity.includes`, `Sensitivity.missed` | Uniform counting law on subsets and the binomial counting identity. Requires s at most the population size. |
| 17.12 | `rsWithout` | `Sensitivity.without` | The inline arithmetic compares 20(n−s) and n. The previous result supplies the probability interpretation at positive n. |
| 17.13 | `rsDesignatedMiss` | Inline only | Direct probability on the model of independent uniform reads. There is one missing label, regardless of the effect on rank. |
| 17.14 | `rsMissLogIntegral` | Inline only | The reciprocal is interval integrable on the strictly positive interval. The formal proof uses monotonicity of the integral. |
| 17.15 | `rsMissLogTangent` | `Sensitivity.log_band` | Independent proof using the exponential tangent and a strict quadratic remainder from squaring. |
| 17.16 | `rsMissLogTest` | Inline only | Real scalar test for the complementary fraction. Requires a positive tolerance. |
| 17.17 | `rsMissLogBudget` | Inline only | Uses the strict lower bound and exact test with the same n and δ. |
| 17.18 | `rsFlatRotationCoordinate` | Inline only | Exact conclusion for any flat real matrix and any coordinate input. |
| 17.19 | `rsFixedRotationConcentrates` | Inline only | Produces the actual adversarial unit vector for an arbitrary fixed matrix with orthonormal rows. |
| 17.20 | `rsRotationReal` | Inline only | The actual real normalization preserves energy and yields (√2,0) on input (1,1). |
| 17.21 | `cfSameSample` | Inline only | The sample is a uniform subset with the prescribed size. The exceptional response alone identifies a hit on these two files. |
| 18.1 | `rsCategoricalProbability` | Inline only | Constructs the actual probability measure from the weights. |
| 18.2 | `rsCategoricalIntegrable` | Inline only | Covers all real readings. The measure constructor takes the nonnegative part of each weight. |
| 18.3 | `rsCategoricalAverage` | Inline only | Exact expectation under the measure, with sum one needed only to call it a probability law. |
| 18.4 | `rsWeightedEntry` | Inline only | Derives the multiplier identity from an actual real square root. |
| 18.5 | `rsGroupWeightedRows` | `Sensitivity.grouping`, `Sensitivity.coalesce` | Uses actual finite label fibers and constructs the square roots instead of assuming them. |
| 18.6 | `rsWeightedGramMean` | `Sensitivity.gram`, `Sensitivity.unbiased` | The probability model is Mathlib HasLaw and integral linearity. No independence is used. |
| 18.7 | `rsZeroScoreRow` | Inline only | Connects a zero real score to every entry of the actual row. |
| 18.8 | `rsWeightedGramSupport` | Inline only | The support premise is about leverage and is converted to the exact zero-row hypothesis. |
| 18.9 | `rsBlindResponse` | Inline only | The actual proposal is a point mass, and the two sampled energies are evaluated on its support. |
| 18.10 | `rsWeightedOperatorForm` | Inline only | Identifies the quadratic form of the actual continuous Euclidean operator. |
| 18.11 | `rsWeightedOuterPositive` | Inline only | Uses positivity of the self outer product and nonnegative scalar multiplication. |
| 18.12 | `rsWeightedOuterAction` | Inline only | Computes the action in both types of direction, including the zero row. |
| 18.13 | `rsWeightedOuterNorm` | Inline only | Uses the rank-one norm identity, whose upper bound and attaining direction are the same argument. |
| 18.14 | `rsWeightedDirectionalCap` | Inline only | Proves the directional bound on coordinate vectors without spectral theory. |
| 18.15 | `rsWeightedOperatorCap` | `Sensitivity.charge` | Uses the actual row, identifies its Euclidean norm and applies the bound with positive denominators. |
| 18.16 | `rsWeightedEigenvalueCap` | Inline only | Bounds every eigenvalue of the displayed real Gram operator with an actual vector witness. |
| 18.17 | `rsScoreBudget` | `Sensitivity.lower`, `Sensitivity.tight` | Works for finite real scores and includes zero weights in the tightness conclusion. |
| 18.18 | `rsLeverageOptimal` | `Sensitivity.minimax`, `Sensitivity.leverage_law` | Shows admissibility, attainment, lower bound and uniqueness in the real frame model. |
| 18.19 | `rsTwoMassesReal` | `Sensitivity.two_regions` | Computes both real ratios in each proposal and gives a cutoff for every real budget. |
| 18.20 | `rsUniformSafeguard` | `Sensitivity.mass`, `Sensitivity.floor`, `Sensitivity.insured` | The transferred bound requires an old budget. The independent bound uses only the score cap and the uniform floor. |
| 18.21 | `rsMixQuarter` | `Sensitivity.quarter`, `Sensitivity.quarter_law` | Instantiates both real budget bounds under the same normalized mixed proposal. |
| 18.22 | `categorical_singleton` | Inline only | The categorical measure of a singleton is the nonnegative part of the weight at its label. |
| 18.23 | `uniform_region_label` | Inline only | Uniform weights assign equal singleton masses to any two labels in a table with m+1 rows. |
| 18.24 | `half_region_law` | Inline only | For m>0, the half-region weights give a probability law that puts mass one half on the solitary label. |
| 18.25 | `stale_uniform_scaling_bias` | Inline only | Take the one-column frame (1,0). Use a single draw concentrated on the first row and keep the scale from the uniform two-row law. The original Gram entry is one and the expected sampled entry is two. |
| 18.26 | `weighted_row_for_zero_probability` | Inline only | A zero probability gives a zero scaled row in the formula for every draw count and coordinate. |
| 18.27 | `draws_in_support` | Inline only | For a finite tuple of reads with the given categorical marginal, almost surely every observed label has positive weight. |
| 18.28 | `sampling_matrix_apply` | Inline only | Row k of SW has precisely the scaled entries at label I(k). |
| 18.29 | `sampling_matrix_gram` | Inline only | Every entry of (SW)ᵀ(SW) is the sum of the products of the two corresponding returned entries. |
| 18.30 | `feasible_at_label` | Inline only | For a nonnegative score and weight, the constraint ℓ≤Bp is equivalent to either p=0 with ℓ=0, or p>0 with ℓ/p≤B. |
| 18.31 | `categorical_mix` | Inline only | For nonnegative weights and 0≤γ≤1, the categorical measure of the mixed weights is the corresponding mixture of the original and uniform measures. |
| 19.1 | `rsTwoVariance` | `Sampling.equally_likely`, `Sampling.center` | The cleared two-point identity is checked for integer inputs. The real variance formula is established in 19.2. |
| 19.2 | `categorical_sample_average_variance` | Inline only | With identical categorical marginals and independent draws, the sample average has the population mean. Its variance is the population second moment minus the squared mean, divided by s. |
| 19.3 | `categorical_centered_square` | Inline only | If u is the population mean, the squared difference between the sample average and u is integrable. Its integral equals the variance from the preceding theorem. |
| 19.4 | `mean_gram_entry_eq_scaled` | Inline only | For nonnegative proposal weights, every entry of G is the sum of the corresponding weighted products of Chapter 18. |
| 19.5 | `actual_gram_eq_mean` | Inline only | For S built from the realized labels at ω, G is exactly (SW)ᵀ(SW). |
| 19.6 | `gram_second_frob` | Inline only | Summing the second moments of all single readings gives ∑ᵢℓᵢ²/pᵢ. |
| 19.7 | `expected_gram_frobenius_error` | Inline only | Assume s>0, the columns of W are orthonormal, and positive-score rows have positive weight. With independent draws of the categorical law and nonnegative weights, the loss ‖G−I‖² in Frobenius norm is integrable and has expectation (∑ᵢℓᵢ²/pᵢ−r)/s. |
| 19.8 | `rsImbalance` | `Sampling.imbalance`, `Sampling.excess_sum` | The cleared two-block identity is over integers. The real score excess is established in 19.9. |
| 19.9 | `moment_excess` | Inline only | Let L be the score sum. For normalized weights and zero scores at zero weights, the difference ∑ᵢℓᵢ²/pᵢ−L² equals ∑ᵢ(ℓᵢ−Lpᵢ)²/pᵢ. |
| 19.10 | `moment_minimum` | Inline only | Under the preceding support and normalization conditions, nonnegative weights give second moment at least L². Equality holds exactly when every score equals L times its weight. |
| 19.11 | `leverage_moment_attained` | Inline only | If scores are nonnegative and L>0, weights ℓᵢ/L are nonnegative, sum to one, satisfy the support condition and give second moment L². |
| 19.12 | `frame_score_total` | Inline only | For an orthonormal-column frame with r columns the score sum is r. |
| 19.13 | `gram_frobenius_loss_minimum_bound` | Inline only | For the independent draws of the exact loss theorem, assume also normalized proposal weights. Then the expected squared Frobenius loss is at least r(r−1)/s. |
| 19.14 | `leverage_gram_moments` | Inline only | When r,s are positive and the proposal uses normalized leverage, the squared Frobenius loss is integrable and has expectation r(r−1)/s. |
| 19.15 | `rank_one_leverage_gram_exact` | Inline only | For independent leverage samples of a one-column frame and s>0, the sampled Gram equals the identity almost surely. |
| 19.16 | `rank_two_gram_positive_loss` | Inline only | For an orthonormal two-column frame and any supported normalized proposal, finitely many positive independent draws have strictly positive expected squared Frobenius loss. |
| 19.17 | `rsNoVariance` | `Sampling.rank_one`, `Sampling.rank_two` | For a positive natural rank, the numerator r(r−1) is zero precisely when r=1. |
| 19.18 | `matrix_operator_le_frobenius` | Inline only | For a real matrix the norm of its Euclidean operator is at most the square root of its squared Frobenius norm. |
| 19.19 | `matrix_operator_markov` | Inline only | On a finite measure space with integrable squared Frobenius loss, the measure of operator error greater than ε>0 is at most the integral of that loss divided by ε². |
| 19.20 | `leverage_gram_operator_risk` | Inline only | With positive rank and draw count and independent leverage sampling, the probability of operator error greater than ε>0 is at most r(r−1)/(sε²). |
| 19.21 | `rsMarkov` | `Sampling.markov`, `Sampling.markov_budget` | For r=100, ε=1/4 and risk tolerance 1/100, find the least integer sample count certified by this estimate. |
| 19.22 | `cfEqualColumn` | Inline only | The two values are reciprocal sampling probabilities times the fixed row score 1/2. Positivity of both probabilities is used before clearing denominators. |
| 19.23 | `cfUnboundedRowRisk` | Inline only | Constructs the probabilities and proves a strict inequality for the risk expression in 19.22 for each finite nonnegative target. |
| 20.1 | `exp_chord` | Inline only | For any real tilt θ, positive R, and 0≤x≤R, exp(θx)≤1+x(exp(θR)−1)/R. |
| 20.2 | `exp_in_eigenbasis` | Inline only | For a real symmetric matrix A, the matrix exponential of θA is diagonal in an orthonormal eigenbasis of A, with entries exp(θλᵢ). |
| 20.3 | `trace_exp_eigenvalues` | Inline only | The trace of exp(θA) is ∑ᵢ exp(θλᵢ). |
| 20.4 | `trace_exp_bounds_eigenvalue` | Inline only | If θt≤θλᵢ for one eigenvalue, then exp(θt)≤tr exp(θA). |
| 20.5 | `exp_chord_psd` | Inline only | If A is real symmetric with eigenvalues between 0 and R, the difference I+(exp(θR)−1)A/R−exp(θA) is positive semidefinite. |
| 20.6 | `exp_is_psd` | Inline only | The exponential of any real multiple of a real symmetric matrix is positive semidefinite. |
| 20.7 | `trace_product_nonneg` | Inline only | For positive semidefinite A and B, tr(AB)≥0. |
| 20.8 | `trace_product_mono` | Inline only | If A and C−B are positive semidefinite, then tr(AB)≤tr(AC). |
| 20.9 | `weighted_exponential_chord` | Inline only | For a finite table of symmetric matrices with spectrum between 0 and R, take nonnegative weights summing to one. If their weighted mean is mI, the weighted mean of exp(θX) is bounded in quadratic form order by (1+m(exp(θR)−1)/R)I. |
| 20.10 | `trace_step_of_exponential_chord` | Inline only | For fixed symmetric H, assume the weighted exponential mean is at most αI in quadratic form order. Assume also the Golden–Thompson trace comparison for H and each θXᵢ. The weighted trace after one draw is at most α tr exp(H). |
| 20.11 | `trace_read_average_bound` | Inline only | Inducts on the number of reads using the one-step trace comparison for symmetric accumulators. Golden–Thompson enters as an explicit premise in this lemma and is supplied in 20.50. |
| 20.12 | `trace_growth_scalar_bound` | Inline only | For a positive sample count s and R>0 with sR≥1, α=1+(exp(θR)−1)/(sR) is positive and αˢ≤exp((exp(θR)−1)/R). |
| 20.13 | `row_psd` | Inline only | The row contribution formed from the square-root-scaled row is positive semidefinite. |
| 20.14 | `sum_rows_is_gram` | Inline only | For a fixed tuple of row labels, the sum of their row contribution matrices is (SW)ᵀ(SW). |
| 20.15 | `mean_single_row` | Inline only | With orthonormal columns, a positive draw count s, nonnegative weights and support on every positive-score row, the weighted mean of one row contribution is I/s. |
| 20.16 | `row_trace` | Inline only | With nonnegative weights, the trace of one row contribution is ℓᵢ/(spᵢ), using the total inverse convention. |
| 20.17 | `row_eigenvalue_cap` | Inline only | If s>0, B≥0 and ℓᵢ≤Bpᵢ, each eigenvalue of the row contribution is at most B/s. |
| 20.18 | `independent_tuple_law` | Inline only | A finite tuple of independent measurable reads with categorical marginals has their product law. |
| 20.19 | `product_atom_mass` | Inline only | For normalized nonnegative weights, the product measure of a singleton tuple is the product of its coordinate weights. |
| 20.20 | `finite_integral_atoms` | Inline only | On a finite space with measurable singletons and finite measure, the integral of any real function is the sum of its values times the singleton masses. |
| 20.21 | `integrate_independent_tuple` | Inline only | For independent reads with normalized categorical weights, the integral of a real function of the read tuple equals its finite sum with product weights. |
| 20.22 | `trace_read_average_eq_sum` | Inline only | The recursive trace average equals the finite sum over complete read tuples weighted by the product of their weights. |
| 20.23 | `rsDerivative` | `Sampling.derivative`, `Sampling.slope` | Checks the cleared square numerator. The real logarithm comparison and both full rate estimates are checked separately in 20.25–20.26. |
| 20.24 | `upper_log_by_derivative` | Inline only | For x≥0, log(1+x)≥2x/(2+x). |
| 20.25 | `chernoff_rates` | Inline only | For 0≤ε<1, the lower-tail rate ε+(1−ε)log(1−ε) is at least ε²/2, and the upper-tail rate (1+ε)log(1+ε)−ε is at least ε²/3. |
| 20.26 | `combine_chernoff_tails` | Inline only | Given the two spectral-rate bounds with common positive R and nonnegative dimension factor r, the union has measure at most 2r exp(−ε²/(3R)). |
| 20.27 | `chernoff_budget` | Inline only | For positive r, B, δ and ε, a draw count at least 3B log(2r/δ)/ε² makes 2r exp(−sε²/(3B)) at most δ. |
| 20.28 | `log_twenty_thousand_lt_ten` | Inline only | The natural logarithm of 20,000 is less than 10. |
| 20.29 | `spectral_band_controls_quadratic` | Inline only | If every eigenvalue of a symmetric operator lies between 1−ε and 1+ε, every quadratic reading differs from the vector's squared norm by at most ε times that norm. |
| 20.30 | `gram_symmetric` | Inline only | The Euclidean linear map associated with AᵀA is symmetric. |
| 20.31 | `gram_band_embeds_range` | Inline only | For a frame W with orthonormal columns and sketch S, the closed spectral band from 1−ε to 1+ε for (SW)ᵀ(SW) implies the same squared-length factors for every vector in the column range of W. |
| 20.32 | `spectral_band_controls_operator` | Inline only | A symmetric operator with all eigenvalues between 1−ε and 1+ε and ε≥0 differs from the identity by at most ε in operator norm. |
| 20.33 | `gram_operator_risk_from_spectral_tails` | Inline only | Proves failure event inclusion and the rate-to-risk conversion. The actual spectral bounds are supplied in 20.44 and the matrix comparison premise is discharged in 20.50. |
| 20.34 | `coverage_implies_budget` | Inline only | If r,β>0 and βℓ/r≤p, then ℓ≤(r/β)p. |
| 20.35 | `uniform_law_score_budget` | Inline only | For a nonempty orthonormal-column frame of positive rank, uniform weights satisfy the score budget B=cr, where c=n times the maximum score divided by rank. |
| 20.36 | `forty_eight_thousand_budget` | Inline only | At r=B=100, ε=1/4, and s=48,000, the upper risk bound is at most 1/100. |
| 20.37 | `gram_target_risk_given_matrix_tails` | Inline only | Transforms the logarithmic budget into the real probability target under the given spectral tails. |
| 20.38 | `bounded_trace_moment_event` | Inline only | Let μ be a finite measure. If a nonnegative integrable f is at least exp(a) on a set A and its integral is at most r exp(b), then μ(A)≤r exp(b−a). |
| 20.39 | `optimized_trace_upper` | Inline only | Let μ be finite, with R>0 and ε≥0. For each real θ suppose fθ is nonnegative and integrable, and its integral is at most r exp((exp(θR)−1)/R). On a set U suppose fθ≥exp(θ(1+ε)) for θ≥0. Then μ(U)≤r exp(−((1+ε)log(1+ε)−ε)/R). |
| 20.40 | `optimized_trace_lower` | Inline only | Keep the hypotheses of Theorem 20.39 on μ, R and the family fθ. Take 0≤ε<1. On a set L suppose fθ≥exp(θ(1−ε)) for every θ≤0. Then μ(L)≤r exp(−(ε+(1−ε)log(1−ε))/R). |
| 20.41 | `trace_moment_of_weighted_gram` | Inline only | Uses the actual product law of the reads, the matrix chord, and the trace recurrence. Takes Golden–Thompson as a premise for the tilted rank-one contribution and any Hermitian partial sum. Result 20.50 supplies it. |
| 20.42 | `finite_integrable_atoms` | Inline only | Every real function on a finite space with measurable singletons is integrable for a finite measure. |
| 20.43 | `mean_gram_psd` | Inline only | The actual Gram for the specified nonnegative weights is positive semidefinite on every realized draw tuple. |
| 20.44 | `conditional_weighted_gram_spectral_tails` | Inline only | Uses a finite integral of the trace exponential and chooses the sign of the tilt separately for the two inclusive spectral events. Golden–Thompson is explicit here. |
| 20.45 | `matrix_eigenvalues_congr` | Inline only | When symmetric matrices are equal, their eigenvalue functions agree at each index. |
| 20.46 | `euclidean_eigenvalues_correspond` | Inline only | Every real eigenvalue in the Euclidean map's indexed list occurs in the Hermitian matrix's indexed list. |
| 20.47 | `conditional_weighted_gram_operator_risk` | Inline only | Transfers the matrix eigenvalues to the Euclidean operator and bounds its strict failure event. Comparison of the trace exponential remains a premise here. |
| 20.48 | `conditional_leverage_risk_48000` | Inline only | Substitutes the normalized leverage law and the exact real risk estimate. The conditional matrix comparison is discharged in 20.51. |
| 20.49 | `real_golden_thompson` | Inline only | Transports the complex theorem through the real-to-complex matrix homomorphism; checks Hermitian preservation, continuity, exponential and trace transport. The four attributed support modules are separate imported proofs. |
| 20.50 | `weighted_gram_operator_risk` | Inline only | Supplies the matrix comparison from 20.49 using the Hermitian property of the real tilted row contribution. The conclusion controls the actual weighted Gram on a common probability law. |
| 20.51 | `leverage_risk_48000` | Inline only | Supplies the matrix comparison for the normalized leverage distribution. No analytic moment, rate or matrix inequality is passed as a hypothesis. |
| 20.52 | `gram_operator_band_embeds_range` | Inline only | If (SW)ᵀ(SW) differs from the identity by at most ε in Euclidean operator norm, the sketch preserves squared lengths on the column range of W within the factors 1−ε and 1+ε. |
| 20.53 | `weighted_embedding_failure` | Inline only | Uses deterministic all-direction capture to compare the strict range failure event with the operator event. The concentration conclusion holds for the actual law. |
| 20.54 | `rsDominance` | `Sampling.leverage_rule`, `Sampling.uniform_rule`, `Sampling.coverage_rule` | Checks the cleared grid calculation. The real coverage bound is proved separately in 20.34. |
| 20.55 | `rsChernoffCount` | `Sampling.both_tails`, `Sampling.exponential`, `Sampling.ten`, `Sampling.leverage_budget` | Checks the integer comparison and ratio against the earlier Markov certificate. The real logarithm and tail are checked separately in 20.28 and 20.51. |
| 20.56 | `weightedRead_measurable` | Inline only | Expands the selected entry over labels and checks measurability of the finite sum, including the total inverse at zero. |
| 20.57 | `weightedRangeFailure_iff` | Inline only | Identifies the two strict failure events using the orthonormal frame and the exact weighted read formula. |
| 20.58 | `weightedRangeFailure_measurable` | Inline only | Pulls back the open union of strict coefficient tests through the measurable tuple of sampled rows. |
| 20.59 | `weightedTwoPassBudget` | Inline only | Constructs the good pilot set and the joint event, proves the fresh weighted bound on every good fiber and combines it with the bad-pilot probability via 15.28. |
| 20.60 | `rsAllocate` | `Sampling.two_pass` | Checks the cleared additive allocation. The weighted conditional law and product-measure argument for the exercise are proved in 20.59. |
| 20.61 | `cfFairBadDirection` | Inline only | The mean is the arithmetic mean of the two squared outputs for a fixed input. Erasure and doubling use different inputs chosen after the sign is known. |
| 20.62 | `cfPlaneMixed` | Inline only | Tests the explicit quadratic form for every pair of real coordinates. Necessity follows from a single diagonal direction. The result also holds for indefinite forms. |
| 21.1 | `rsBands` | `Coverage.count_axis`, `Coverage.only_three`, `Coverage.example_word`, `Coverage.regroup`, `Coverage.test_axes` | A twelve-letter word realizes all four counts. For arbitrary words on distinct labels the simultaneous quadratic-form inequalities are equivalent to the count bands in the block model. |
| 21.2 | `rsMissPair` | `Coverage.restrict`, `Coverage.one_missing`, `Coverage.two_missing`, `Coverage.negative`, `Coverage.moments`, `Coverage.support_square`, `Coverage.sandwich` | Enumerating independent words gives exact marginal and joint miss counts. The second-moment and support inequalities yield both risk bounds after clearing the outcome count. |
| 21.3 | `rsMissBudget` | `Coverage.rational_risk`, `Coverage.necessary` | Invert the fraction over an ordered field, then deduce the integer requirement from the actual missing-word count. The later logarithmic interpretation is separate. |
| 21.4 | `rsSixLabels` | `Coverage.critical`, `Coverage.exactly`, `Coverage.six`, `Coverage.full_deal`, `Coverage.calibration`, `Coverage.repetition` | At the critical length the successful words are exactly the list generated without replacement. The full deal preserves every squared reading. Six letters give 720 successes and 45936 failures among 46656 words. |
| 21.5 | `uniformFiniteBlock` | Inline only | Let every draw have the uniform law on a finite alphabet and let the draws be mutually independent. For a finite set of draw indices T and a set of labels A, the probability that all those draws land in A is (card(A)/r) raised to card(T). |
| 21.6 | `uniformFiniteBlockReal` | Inline only | In the same model the real-valued probability of the block event is (card(A)/r) raised to card(T). |
| 21.7 | `uniformBlockAfterHistory` | Inline only | Let P and T be disjoint finite sets of indices. The probability of a specified measurable history on P and of all the T draws landing in A is the probability of the history times (card(A)/r) raised to card(T). |
| 21.8 | `uniformWindowAfterPrefix` | Inline only | For a prefix of length n, the probability of a measurable history and of remaining in A for the next k draws is the mass of the history times (card(A)/r) raised to k. |
| 21.9 | `necessaryLogarithmicRows` | Inline only | Let r>1 and 0<δ<1. If r(1−1/r) raised to s is at most δ/(1−δ), then s is at least log(r(1−δ)/δ) divided by log(r/(r−1)). It is also at least (r−1) log(r(1−δ)/δ). |
| 21.10 | `geometricWaiting_find` | Inline only | If the first draw outside A after a prefix of length n occurs at offset q, the sum of the indicators of staying in A for the next k draws is q+1. |
| 21.11 | `geometricWaiting_never` | Inline only | If all subsequent draws belong to A, the waiting variable equals infinity. |
| 21.12 | `geometricWaiting_average` | Inline only | For any measurable history of the first n draws, the integral of the waiting variable over that history is its probability times the reciprocal of 1−card(A)/r, with the extended nonnegative convention at zero. |
| 21.13 | `geometricWaiting_measurable` | Inline only | If the draws are measurable and label singletons are measurable, the waiting variable is measurable. |
| 21.14 | `geometricWaiting_eventual` | Inline only | If A has uniform mass strictly below one, almost surely a later draw lies outside A. |
| 21.15 | `uniformCoverage_eventual` | Inline only | With independent uniform draws from a finite alphabet, almost surely some finite prefix contains every label. |
| 21.16 | `geometricWaiting_factor` | Inline only | If j<r, the real value of the geometric factor 1/(1−j/r) is r/(r−j). |
| 21.17 | `clockMeans_sum` | Inline only | Summing r/(r−j) over j from zero through r−1 gives r times the rth harmonic number. |
| 21.18 | `clockMeans_bounds` | Inline only | For r≥1 the sum of the stage means lies between r log(r+1) and r(1+log r). At r=0 the sum and the scaled bounds are defined to be zero. |
| 21.19 | `seenLabels_mono` | Inline only | The set of labels in a prefix is monotone in the prefix length. |
| 21.20 | `seenLabels_step` | Inline only | Appending draw n to the prefix of length n inserts its label in the seen set. |
| 21.21 | `clockHit_unique` | Inline only | Two prefix lengths that both satisfy the first-hit condition for j must be equal. |
| 21.22 | `clockHit_card` | Inline only | At the first prefix length reaching j labels, the seen set has cardinality j. |
| 21.23 | `clockTime_hit` | Inline only | If a prefix containing at least j labels exists, the defined clock time satisfies the first-hit condition. |
| 21.24 | `clockTime_zero` | Inline only | The first prefix reaching zero distinct labels has length zero. |
| 21.25 | `clockWait_eq` | Inline only | If n is the first hit of j and m is the first hit of j+1, the waiting variable starting at n with the labels already seen equals m−n. |
| 21.26 | `seenLabels_prefix` | Inline only | If two paths agree at every index less than n, their seen sets agree at every prefix length m≤n. |
| 21.27 | `clockHistory_prefix` | Inline only | For a length n and a set A of size j, the event of first reaching j at n with seen set A is the inverse image of a subset of the prefix tuple space. |
| 21.28 | `clockHistory_disjoint` | Inline only | At a fixed stage j, different pairs of first-hit length and seen set have disjoint histories. |
| 21.29 | `clockStage_on` | Inline only | On a specified history the stage variable equals the waiting variable for that history's prefix and seen set. |
| 21.30 | `covered_hit` | Inline only | On any path with a finite covering prefix, each threshold j≤r is reached by some prefix. |
| 21.31 | `clockHistory_measurable` | Inline only | With measurable draws on a finite alphabet with measurable singletons, each first-hit history is measurable. |
| 21.32 | `clockStage_measurable` | Inline only | With measurable draws, the stage waiting variable is measurable. |
| 21.33 | `clockStage_average` | Inline only | For stage j≤r, the nonnegative integral of the stage variable is the reciprocal of 1−j/r. We use the finite values for j<r. |
| 21.34 | `clockStage_telescope` | Inline only | On a path with a finite covering prefix, summing the first j stage waits for j≤r yields the time of the first j-label hit. |
| 21.35 | `coverageClock_aemeasurable` | Inline only | Under the stated measurable independent uniform draws, the first covering time is almost everywhere measurable as a nonnegative extended variable. |
| 21.36 | `coverageClock_mean` | Inline only | For independent uniform draws from a finite alphabet with r labels, the expected first covering time is r times the rth harmonic number. |
| 21.37 | `coverageClock_bounds` | Inline only | The mean time to cover r labels is at least r log(r+1) and at most r(1+log r). |
| 21.38 | `absent_measurable` | Inline only | For a measurable sequence of draws into a space with measurable singletons, the event Aₐ is measurable for every prefix length s. |
| 21.39 | `absent_mass` | Inline only | Under independent uniform draws the probability of Aₐ is p=(1−1/r) raised to s. |
| 21.40 | `double_absent_mass` | Inline only | For different labels a and b the probability of Aₐ intersected with Aᵦ is (1−2/r) raised to s. |
| 21.41 | `oneOn_nonneg` | Inline only | The real indicator of any event is nonnegative at every outcome. |
| 21.42 | `oneOn_le_one` | Inline only | The indicator of any event is at most one at every outcome. |
| 21.43 | `oneOn_mul` | Inline only | The product of two event indicators equals the indicator of their intersection, including when both events coincide. |
| 21.44 | `oneOn_integrable` | Inline only | The indicator of a measurable set is integrable under any finite measure. |
| 21.45 | `oneOn_mean` | Inline only | The integral of a measurable event indicator under a finite measure is the real mass of that event. |
| 21.46 | `missingCount_mean` | Inline only | With measurable independent uniform draws, the expected missing count is m=rp. |
| 21.47 | `double_absent_bound` | Inline only | For r at least two and distinct a and b, the probability of missing both is at most p². |
| 21.48 | `missingCount_second` | Inline only | For r at least two the second moment of W is at most m+m². |
| 21.49 | `missingCount_square_integrable` | Inline only | The square of the missing count is integrable for every finite measure and every measurable sequence on the finite alphabet. |
| 21.50 | `riskFromSquare` | Inline only | Let an integrable real W with integrable square vanish off a measurable set E in a finite measure space. Suppose its integral is m≥0 and the integral of W² is at most m+m². Then E has mass at least m/(1+m). |
| 21.51 | `missBudgetFromFailure` | Inline only | Let r≥2. Suppose the draws are measurable, independent and uniform. Outside a measurable exception set E of probability at most δ<1, every label occurs in the first s draws. Then the expected number of missing labels, r times (1−1/r) raised to s, is at most δ/(1−δ). |
| 21.52 | `blockSampleNecessary` | Inline only | Suppose r≥2 and the block labels are independent, uniform and measurable. On the complement of a measurable event of probability at most δ, assume that for every vector x the rescaled sampled energy r/s times the sum of its sampled coordinate squares is at least (1−ε) times its squared norm. For s positive, ε<1 and 0<δ<1, both lower bounds of Theorem 21.9 follow. |
| 21.53 | `repeatedAxisGram` | Inline only | Inner products of all column pairs for any positive copy count. |
| 21.54 | `repeatedAxisWeights` | Inline only | Pointwise squared row length, sampling weight and normalized coherence score for a nonempty alphabet. |
| 21.55 | `repeatedAxisEnergy` | Inline only | Quadratic form for a positive sample size with arbitrary repeated row indices. |
| 21.56 | `supportCauchy` | Inline only | The support bound via the expanded Cauchy–Schwarz square, including a null support. |
| 21.57 | `missingSandwich` | Inline only | A finite horizon with at least two labels. Both bounds concern the same union of miss events. |
| 21.58 | `missingBoundGap` | Inline only | The exact width of the probability interval and its quadratic upper bound for nonnegative means. |
| 21.59 | `repeatedAxisRank` | Inline only | Full column rank expressed by the kernel test on the unscaled rectangular sample. Zero observations are allowed. |
| 21.60 | `repeatedAxisSampleGram` | Inline only | Entries of the rescaled sample Gram matrix for any positive sample size and copy count. |
| 21.61 | `fixedRiskThreshold` | Inline only | Explicit rank threshold at fixed risk, conditional on the necessary inequality of 21.52. |
| 21.62 | `deadlineEvent` | Inline only | The missing-label event agrees almost everywhere with the discrete clock tail, including an empty prefix. |
| 21.63 | `coverageByMarkov` | Inline only | Markov on the covering time. A nonempty alphabet makes the lower bound on its real mean positive. |
| 21.64 | `eitherCoverageBudget` | Inline only | Sufficient budgets for the coverage event alone. Neither controls the spread of nonzero sample energies. |
| 21.65 | `repeatedAxisCoherence` | Inline only | Supremum of the normalized leverage scores with positive rank and positive multiplicity. |
| 21.66 | `scaledAxisRank` | Inline only | A common nonzero factor preserves the sampled kernel and its coverage criterion. |
| 21.67 | `uniformRowLabel` | Inline only | A uniform row has the uniform label law by counting its fibre. |
| 21.68 | `projectedRows` | Inline only | Measurability and independence of projected labels follow from those of the original draws. |
| 21.69 | `exactSupportImprovement` | Inline only | Comparison between the lower risk bounds when the exact second moment is positive and strictly smaller. |
| 21.70 | `balancedFrameLowerBound` | Inline only | Necessary logarithmic budget directly from the rescaled row energy. The good event works simultaneously for every vector. |
| 22.1 | `rsTwoMaps` | `Leverage.columnBounds`, `Leverage.rowBounds`, `Leverage.safeWeight` | Use the given factorization, orthonormal basis, onto change of coordinates, pilot embedding and isometric transformed columns. Right compression has its own row event. |
| 22.2 | `rsNormalize` | `Leverage.weightTotal`, `Leverage.zeroBudget`, `Leverage.probabilityLaw`, `Leverage.ratioBounds`, `Leverage.sampling` | Positive total score makes normalization legal. Zero weights cannot hide a positive score. The bound holds on the support. |
| 22.3 | `rsNullRow` | `Dimension.kernel`, `Dimension.hiddenRow`, `Dimension.perpendicular`, `Dimension.adaptiveFailure`, `Dimension.noUniformSketch` | For fewer outputs than inputs elimination produces a nonzero kernel vector. Its positive energy contradicts a uniform relative error below one. The two-coordinate case has a direct witness. |
| 22.4 | `rsCompressWork` | `Leverage.workCutoff` | In the stated operation model 196 columns save work and 197 cost more. No hardware or timing model is inferred. |
| 22.5 | `cfPilotFactor` | Inline only | Starts from an exact factorization on a finite-dimensional domain. Injectivity and the lower inequality imply bijectivity of the square factor without any determinant calculation. |
| 22.6 | `cfPilotCoordinates` | Inline only | Requires an isometry and a linear equivalence supplied as factors. Range equality and the coordinate inequalities are proved without constructing the factors again. |
| 22.7 | `cfDualCancel` | Inline only | The cancellation is a real inequality including x equal to zero. No sign hypothesis on y or z is required. |
| 22.8 | `cfDualTest` | Inline only | Uses finite-dimensional adjoints. Only one preimage is assumed and no uniform inverse bound is used. |
| 22.9 | `cfRelativeRows` | Inline only | Applies to any test vector in the finite-dimensional target. A coordinate unit vector gives the row statement, including the zero case. |
| 22.10 | `cfRowsAndSolve` | Inline only | Vanishing of the adjoint readings is equivalent for every test vector. The identity of compositions uses a pointwise right solve for maps with any common source. |
| 22.11 | `cfUnequalBudget` | Inline only | For a finite family the proof establishes positivity of the normalizer, total mass one, nonnegativity and the bound even at zero scores. |
| 22.12 | `cfBudgetSharp` | Inline only | The two scores are t and 1−t. The witness chooses the first weight at the lower endpoint and the second at the upper endpoint. The tested ratio is strictly above any proposed smaller constant. |
| 22.13 | `cfFrameWitness` | Inline only | Two real entries with the required squares form a unit column. The rational example checks the first probability and ratio exactly. |
| 22.14 | `cfAccuracyFactors` | Inline only | Combines a relative energy interval and a relative weight interval. The constants are (1−γ)/(1+θ) and (1+γ)/(1−θ), respectively. |
| 22.15 | `cfFourBudget` | Inline only | Proves the cutoff equivalence with a positive denominator, the two boundary evaluations and the impossibility beyond three fifths. |
| 22.16 | `cfBalancedSplit` | Inline only | Compares each admissible pair against its arithmetic mean twice, with equality characterized. The constraint is on the sum of tolerances. |
| 23.1 | `rsTilt` | `Slope.scalar`, `Slope.shift`, `Slope.stationary`, `Slope.pairing`, `Slope.true_loss`, `Slope.unique_fit`, `Ridge.solve_injective`, `Ridge.full_rank_fit` | The scalar identity is algebraic. Shifting by a fitted vector gives the centered normal equation. Positive energy off the origin gives existence and uniqueness by a finite kernel argument. The separate lower-band proof quantifies the required energy. Original loss additivity requires an orthonormal basis and a perpendicular residual. |
| 23.2 | `rsResidualMass` | `Slope.two_blocks`, `Slope.centered`, `Slope.contribution`, `Slope.moment`, `Slope.weighted`, `Slope.second_moment`, `Slope.scaled_moment`, `Slope.leverage_exact` | Finite supported rows have nonzero probabilities, total mass one and columnwise orthogonality of the residual. Independence is implemented as a product mean. For actual probabilities enforce positivity. The normalized estimate divides by the square of a positive sample count. |
| 23.3 | `rsSignBalance` | `Slope.full_example`, `Slope.gap`, `Slope.best`, `Slope.ratio`, `Slope.balance`, `Slope.pooled_objective` | The uniform fitted value and its squared-error cutoff follow from a quadratic objective over an ordered field. The normalized two-row illustration takes the normalization scalar as input. |
| 23.4 | `rsPairEnergy` | `Slope.uniform`, `Slope.biased`, `Slope.pooled`, `Slope.dependent`, `Slope.workers`, `Slope.two_draw_example` | Explicitly distinguish the uniform exercise and the preceding biased sampling experiment. Count all four ordered words, then use a sample-dependent sign change to destroy centering and independence. Proposition 23.5 proves the pooled limits. |
| 23.5 | `rsStrongLaw` | Inline only | Apply the strong law to pairwise independent identically distributed real indicators on a probability space. Continuity gives the four limits on one event. The almost sure result gives no finite-sample rate. |
| 23.6 | `cfPooledBias` | Inline only | Evaluates the mean using the three possible count outcomes in the two-row model and compares absolute biases about the population coefficient zero. |
| 23.7 | `cfPoolWorkers` | Inline only | Starts with the local normal equations. Only positive total curvature is needed for the unique global minimizer of the sum of scalar quadratics. |
| 23.8 | `cfUnequalWorkers` | Inline only | Compares a vote and two frequencies using exact rational arithmetic under the specified proposal. One frequency uses sample counts and one gives each worker the same weight. |
| 23.9 | `cfWorkerCounts` | Inline only | The sum identities use only the count equations and remain valid for real inputs. Interpreting division by the total as a frequency requires positive sample size. |
| 23.10 | `cfFlipDetection` | Inline only | The weighted identities hold for every real test function on the square, with any decidable selection set. The last scalar evaluation specializes the mean change. |
| 24.1 | `rsFit` | `Slope.pairing`, `Slope.displacement`, `Slope.certificate` | A centered sketched minimizer and lower curvature band give the squared-norm bound directly by completing the square. The original residual may vanish. |
| 24.2 | `rsFitBudget` | `Slope.log_budget`, `Slope.costs`, `Slope.markov`, `Slope.tilt_risk`, `Slope.joint` | Given the exponential laws, the curvature tail at exponent eight meets the target. Finite Markov and a union bound handle a common history. The matrix concentration estimate is external. |
| 24.3 | `rsWitness` | `Slope.minimum`, `Slope.success` | On a list of eligible energies, the returned value belongs to that list and is minimal. The empty list produces no candidate. Crossing the threshold is equivalent to the existence of a qualifying trial. |
| 24.4 | `rsSharedPilot` | `Slope.repeat_law`, `Slope.powers`, `Slope.shared_pilot`, `Slope.five`, `Slope.pilot_example`, `Slope.unequal_trials`, `Slope.five_trials` | For independent trials the product mean factors. Given a bad pilot probability at most one thousandth, each good pilot may have five distinct conditional failure probabilities bounded by one quarter. The conditional joint failure factors by hypothesis. No such factorization is required on bad pilots. |
| 24.5 | `cfFitDefect` | Inline only | A coercivity bound suffices. The result allows a nonzero equation residual and does not assume self-adjointness or an exact solve. |
| 24.6 | `cfFitSplit` | Inline only | The perpendicularity hypothesis is quantified over the full image of the isometry. The conclusion is about squared residual loss and covers a zero reference residual. |
| 24.7 | `cfFitAttain` | Inline only | An explicit scalar witness attains the displacement bound for nonnegative tilt and error at every positive curvature. |
| 24.8 | `cfFitOnePercent` | Inline only | The exact threshold for the sufficient certificate is 1/50. At 3/100 the excess is 9/625, which exceeds the allowance but does not by itself establish failure of a particular fit. |
| 25.1 | `rsCondition` | `Refine.coordinates`, `Refine.sketch_identity`, `Refine.design`, `Refine.eigen`, `Refine.interval`, `Refine.parameters`, `Refine.target`, `Refine.condition` | Use the supplied factorization, inverse, orthonormal columns and range embedding. Bound the Rayleigh quotients and every given eigenpair. A nonnegative condition estimate satisfying the ratio equation is compared with any nonnegative target. |
| 25.2 | `rsConditionTargets` | `Refine.ratios`, `Refine.targets`, `Refine.square_root_unique`, `Refine.two_designs` | Both ratios and the minimal integer certificates are exact. The second singular-value estimate is identified with any supplied nonnegative square root of two. |
| 25.3 | `rsRightSolve` | `Refine.triangular`, `Refine.adjoint`, `Refine.adjoint_inverse`, `Refine.original_step`, `Refine.inverse_gram` | The plane calculation includes the transpose solve. For arbitrary finite matrices, the changed gradient uses the inverse transpose first and the inverse second. The sampled Gram solve is exact. |
| 25.4 | `rsAmortize` | `Refine.reuse`, `Refine.initialization`, `Refine.common`, `Refine.no_response_control` | Five responses break even. A shared range embedding controls the iteration for every response. An explicit two-row design shows that even distortion zero permits arbitrarily poor initial loss. |
| 26.1 | `rsBalance` | `Refine.balance`, `Refine.endpoints`, `Refine.parameters`, `Refine.iterate_error`, `Refine.contracts`, `Refine.square_identity`, `Refine.fitted` | A positive interval gives a unique balancing step, including equal endpoints. Polarization and a polynomial identity prove contraction of coordinate and prediction errors for every finite design satisfying the two range bounds. |
| 26.2 | `rsUndamped` | `Refine.undamped`, `Refine.undamped_interval`, `Refine.boundary`, `Refine.oscillates` | The second endpoint gives the attainable interval maximum. At distortion one half the scalar construction uses a supplied square root of two and shows sign reversal for all iterations. |
| 26.3 | `rsGeometric` | `Refine.geometric`, `Refine.decay`, `Refine.one_step`, `Refine.repeated`, `Refine.common`, `Refine.sampled_step` | Induct on a nonnegative multiplier over an ordered field. The fixed embedding and supplied minimizer suffice for every iterate. The sampled unit correction reaches its own minimizer in a single step. |
| 26.4 | `rsPrecision` | `Refine.third`, `Refine.fitted_norm`, `Refine.million`, `Refine.precision`, `Refine.extremal_scalar`, `Refine.tight_third` | The actual loss excess and fitted error under the one-third event obey the integer certificates. The norm statement uses nonnegative lengths satisfying the squared equations. The endpoint scalar recurrence attains both factors. |
| 27.1 | `rsPlateau` | `Ridge.weighted_history`, `Ridge.geometric`, `Ridge.propagate`, `Ridge.plateau`, `Ridge.floor_level`, `Ridge.excess_contracts`, `Ridge.third` | The recurrence is an implementation hypothesis. Iteration gives an explicit weighted history for variable noise. A uniform budget yields the invariant ceiling and a one-step bound on the positive part of the excess. |
| 27.2 | `rsStop` | `Ridge.paired`, `Ridge.spectrum`, `Ridge.reading`, `Ridge.certify`, `Ridge.safe_stop`, `Ridge.trial`, `Ridge.indistinguishable`, `Ridge.strict_reading` | Derive the two-sided gradient test for actual matrices from lower and upper squared gains, a minimizer and a vector measurement error bound. A two-row design attains both numerical ceilings for the same measured gradient. The ceilings use the gain assumptions alone. A scalar sketch with distortion 24/25 retains the ambiguity across the threshold of thirty. |
| 27.3 | `rsRelativeStop` | `Ridge.relative` | The cleared implication holds even at a zero optimum. A nonnegative excess and strict separation of the two input bounds give the ratio comparison with positive denominators. |
| 27.4 | `rsDrift` | `Ridge.drift`, `Ridge.constant_drift`, `Ridge.later` | For arbitrary corrections shared by both recurrences the discrepancy is its initial value plus all perturbations. With zero corrections and a fixed positive perturbation the stored value increases strictly at every step. |
| 28.1 | `rsShrink` | `Ridge.solve`, `Ridge.unique`, `Ridge.sharp`, `Ridge.maximize`, `Ridge.weight`, `Ridge.strict_score`, `Ridge.versus_ordinary`, `Ridge.filtered`, `Ridge.resolution`, `Ridge.variation` | Positive regularization makes the inverse action well defined without a rank assumption. The scalar equality cases and strict row comparison are explicit. The spectral formula uses a supplied orthonormal left eigenbasis. Resolution estimates are finite inequalities with cleared denominators. |
| 28.2 | `rsRidgePair` | `Ridge.regions`, `Ridge.uniform_pair` | The two-region energy is optimized separately in both coordinate directions. At the specified regularization both scores equal 1/101 and their total is one. At zero the two regions carry equal total leverage. |
| 28.3 | `rsCeiling` | `Ridge.ceiling`, `Ridge.local_bound`, `Ridge.below_one`, `Ridge.attain_ceiling` | The cleared inequality bounds an arbitrary row of an actual matrix by a strict subunit ceiling. The ceiling is attained when all other rows are orthogonal to that row. |
| 28.4 | `rsPenalty` | `Ridge.balance`, `Ridge.project_linear`, `Ridge.fixes`, `Ridge.idempotent`, `Ridge.orthogonal`, `Ridge.first_block`, `Ridge.second_block`, `Ridge.copies`, `Ridge.on_column`, `Ridge.all_copies` | The data and penalty scores sum to the column count. Given a scalar whose square equals the penalty, they are the diagonal entries of the augmented orthogonal projector. The replicated-column formulas include the empty data table. |
| 29.1 | `rsTailScale` | `Projection.data_scores`, `Projection.positive_rank`, `Projection.rank_energy`, `Projection.head_tail`, `Projection.scaled`, `Projection.coarse`, `Projection.exact_scale`, `Projection.threshold_file` | Use a list of nonnegative squared singular values and a positive estimate of the tail sum. The normalized column energies are inputs to the bridge from row scores. The tail bound applies at every positive head size. |
| 29.2 | `rsPenaltyError` | `Projection.normalizer`, `Projection.isotropic`, `Projection.bounded`, `Projection.summands`, `Projection.vanishing`, `Projection.normalized_rows`, `Projection.transport`, `Projection.discrepancy`, `Projection.quarter` | On the positive support, each normalized draw has the correct mean and the asserted quadratic-form bound. Coordinate transport takes a supplied right inverse. The matrix concentration theorem is external. Removing the common penalty gives both error signs. |
| 29.3 | `rsHidden` | `Projection.hidden`, `Projection.zero_draw`, `Projection.sharp_path` | For 0 < e < 1 and positive original energy f, losing all sampled energy is permitted exactly when the penalty reaches f/e−f. At one quarter this is three times the energy. |
| 29.4 | `rsPath` | `Projection.path`, `Projection.forward_only` | One fixed sample controls the entire upward path for any nonnegative penalty profile and tolerance. Penalties three and two witness the failure of the reverse implication. |
| 30.1 | `rsExchange` | `Projection.exchange_gain`, `Projection.cost_identity`, `Projection.capture`, `Projection.frontier`, `Projection.minimum_cost`, `Projection.frame`, `Projection.attains` | The gain is exact. For a Gram operator diagonal in the supplied coordinates, the weighted inequality covers every orthonormal frame. An injection selecting the leading axes attains the bound, including ties. |
| 30.2 | `rsTwoCosts` | `Projection.complement_cost`, `Projection.sum_charges`, `Projection.two_estimates`, `Projection.spike_result`, `Projection.spike_optimal`, `Projection.bills`, `Projection.hundred`, `Projection.same_sketch` | Complementary frames give both energy bounds. The diagonal family with one large entry m and m unit entries has optimal residual m. Both estimates cost m+1 times the residual after removing the tolerance. |
| 30.3 | `rsOffset` | `Projection.tail_correction`, `Projection.mixed_cost`, `Projection.assemble`, `Projection.uniform`, `Projection.selection`, `Projection.tenth`, `Projection.comparison`, `Projection.inexact` | A common correction follows from the supplied leading, tail and mixed estimates, orthonormal leading basis, orthogonality and a lower bound for every candidate cost. At one fortieth these imply the one-tenth search comparison. Probability estimates for these hypotheses are separate. |
| 30.4 | `rsSelectionTrap` | `Projection.trap`, `Projection.separate` | The two exact corrections differ. A common correction exists precisely when 101 times the relative tolerance is at least 100. The one-tenth target is impossible. |
| 31.1 | `rfNoSlack` | `Range.row_kernel`, `Range.same_range`, `Range.disjoint_kernels`, `Range.coeff`, `Range.lifted`, `Range.lift_frame`, `Range.lift_factors`, `Range.vector_split`, `Range.pointwise`, `Range.frobenius`, `Range.frobenius_minimum`, `Range.spectral_minimum` | Given an orthonormal frame, the actual coordinate product minimizes both errors. The Frobenius identity forces the entire coefficient matrix at equality. A supplied small factorization lifts with an orthonormal left frame. Existence of an SVD is assumed. |
| 31.2 | `rfNonunique` | `Range.first_axis_error`, `Range.first_axis_frob`, `Range.forced`, `Range.endpoints`, `Range.minimizers`, `Range.all_directions`, `Range.midpoint`, `Range.diagonal_example` | All one-row minimizers for diagonal input are characterized by testing both axes and proving sufficiency on every vector. The endpoints, midpoint and both numerical errors are checked. |
| 31.3 | `rfStorage` | `Range.work`, `Range.threshold` | The two dense multiplication counts and the temporary and retained arrays are counted separately. With width at most each dimension the saving is equivalent to the strict product test. These are counts under the given storage model. |
| 31.4 | `rfLastWidth` | `Range.final_width`, `Range.storage_examples` | For any positive dimensions the largest saving width is computed by integer division. Widths 47 and 48 are distinguished and truncating to 40 saves 1600 entries. |
| 32.1 | `rfTrialResidual` | `Range.hit_from_inverse`, `Range.coordinates_hit`, `Range.graph`, `Range.cancellation`, `Range.exact_trial`, `Range.exact_sample` | For supplied factors and a right inverse, the leading block cancels exactly in arbitrary dimensions. The graph statement additionally uses a right inverse for the leading scale. An exact trial gives exact recovery by any orthonormal frame containing the sample. |
| 32.2 | `rfTransfer` | `Range.image_split`, `Range.trial_energy`, `Range.trial_comparison`, `Range.energy_le`, `Range.frob_bound`, `Range.dual`, `Range.trial_gain`, `Range.spectral_bound`, `Range.relative`, `Range.relative_length` | Both deterministic matrix bounds follow from block orthogonality and the right inverse. Spectral estimates use squared gains on every vector and a dual quadratic test. Eigenvalue attainment and square root existence are unnecessary. The relative step takes the leakage budget as input. |
| 32.3 | `rfTilted` | `Range.sampled_column`, `Range.tilted_error`, `Range.tilted_identity`, `Range.tilted_optimum`, `Range.tilted_example` | Completing squares yields an optimal coefficient row for every nonzero tilted sample. The numerical case certifies optimal error four against every row, trial error five and the perpendicular calculation. |
| 32.4 | `rfMissLeading` | `Range.gain_from_energy`, `Range.kernel_test`, `Range.optimal_tail`, `Range.no_inverse`, `Range.second_axis`, `Range.missed_gain`, `Range.unbounded` | A kernel witness proves a lower bound for every rank-one product in two dimensions in both norms. The first axis attains it. The missed axis gives exact squared error, a unit sample, no right inverse and loss exceeding every prescribed positive integer. |
| 33.1 | `rfReciprocal` | `Tails.gram_column`, `Tails.dot_column`, `Tails.unique_minimum`, `Tails.matrix_minimum`, `Tails.removed_reciprocal`, `Tails.sum_mean`, `Tails.first_pair`, `Tails.second_pair`, `Tails.conditional_energy`, `Tails.inverse_energy`, `Tails.mean_minimum`, `Tails.shell_obstruction` | Full row rank gives the unique minimum right inverse and the reciprocal residual formula. Isotropic second moments give conditional leakage. The finite mean of the inverse requires the radial recurrence with ν = p + 1. Divergence requires lower shell estimates and unbounded growth. Gaussian rotation, almost sure rank, the radial law and density integrals remain analytic inputs. |
| 33.2 | `rfWidth` | `Tails.average_error`, `Tails.width`, `Tails.savings` | The two expectations transfer the pointwise bound to the mean under explicit moment and conditioning hypotheses. The width comparison is an equivalence over ordered fields with positive denominators. |
| 33.3 | `rfTwoScales` | `Tails.mean_square`, `Tails.two_scales` | Positivity and linearity yield the squared mean comparison. Given the stated second moment bound at k = 12 and p = 10, the norm factor follows and the same factor fails for the numerical bound on the square. |
| 33.4 | `rfRepeated` | `Tails.markov`, `Tails.four_trials` | An integrable indicator gives the one trial bound. Four possibly different failure probabilities give the claimed product bound when the joint probability factors. |
| 33.5 | `rfSlice` | Inline only | The lower endpoint is one. A positive argument gives a negative exponential rate and a finite integral. |
| 33.6 | `rfPositive` | Inline only | The exceptional event is contained in the event that one continuous scalar coordinate vanishes. |
| 33.7 | `rfLaplace` | Inline only | Independence enters through the exponential moment of the sum of squares. The parameter is strictly above one. |
| 33.8 | `rfMoment` | Inline only | Nonnegativity permits integration in both orders before finiteness is known. The tail power gives the sharp cutoff. |
| 33.9 | `rfTuple` | Inline only | The basis is fixed. Taking all coordinates gives the product law, including a product over an empty index set. |
| 33.10 | `rfLength` | Inline only | Positive dimension permits the scalar result to be applied to a full set of orthonormal coordinates. |
| 33.11 | `rfProjectLaw` | Inline only | The output law lives on the fixed subspace with its own inner product. |
| 33.12 | `rfProjected` | Inline only | Dimension p+1 turns the threshold n greater than two into p greater than one. |
| 33.13 | `rfSplit` | Inline only | A fixed label is removed from the finite product. The residual tuple and that label have the product law. |
| 33.14 | `rfFull` | Inline only | At each stage the remaining orthogonal space has positive dimension. The new row misses the old span almost surely. |
| 33.15 | `rfCostMeasurable` | Inline only | The distance is the infimum of continuous tests using fixed coefficients. The cost uses the Lean convention for inversion at zero. |
| 33.16 | `rfFrozen` | Inline only | The other rows are fixed and independent in the linear algebra sense. Their number fixes the dimension of the orthogonal complement. |
| 33.17 | `rfRowAverage` | Inline only | Apply the product integrability criterion in both directions. The bad tuples of remaining rows form a null set. |
| 33.18 | `rfTotal` | Inline only | Each charge is bounded by the nonnegative sum. In the finite regime add the expectations, regardless of dependence. |
| 33.19 | `rfDualCost` | Inline only | The squared cost identity holds even on the span. Unit pairing requires that the new row be outside it. |
| 33.20 | `rfDualMinimum` | Inline only | The difference between feasible columns is orthogonal to the shortest choice. The norm gap vanishes only at that choice. |
| 33.21 | `rfPerpMeasurable` | Inline only | Polarization uses distances to the variable span. Testing against basis vectors recovers measurability without choosing a moving basis. |
| 33.22 | `rfBest` | Inline only | Independent rows give feasibility in every column. Summing the orthogonal decompositions gives uniqueness for the whole array. |
| 33.23 | `rfInverseLaw` | Inline only | Measurability holds everywhere and right inversion holds almost surely. The moment threshold concerns the squared Frobenius norm. |
| 33.24 | `rfScalar` | Inline only | The probe direction is fixed. Variance equals squared length even for the zero vector. |
| 33.25 | `rfLeakFixed` | Inline only | Keep the entire inverse fixed. Linearity only uses the marginal probe laws for this conditional mean. |
| 33.26 | `rfLeakLaw` | Inline only | The row blocks are independent. If the weight sum is zero the leakage vanishes, even below the inverse moment threshold. |
| 33.27 | `rfErrorMean` | Inline only | An integrable majorant gives an upper bound. A divergent majorant alone gives no lower bound for the actual error. |
| 33.28 | `rfFlatten` | Inline only | Product measures over pairs of labels describe both nested drawings. The flattening is reversible. |
| 33.29 | `rfTranspose` | Inline only | Permute the coordinates of the flattened product before regrouping by the transposed row. |
| 33.30 | `rfBlocksLaw` | Inline only | The rotation is fixed and is applied separately to each independent column. The split uses disjoint coordinate labels. |
| 33.31 | `rfInSpan` | Inline only | A fixed linear combination of sampled products is feasible. Its basis coefficients come from the corresponding coordinate rows. |
| 33.32 | `rfCancel` | Inline only | A right inverse cancels every unwanted leading coordinate. Trailing coefficients are scalar products with rows of the second block. |
| 33.33 | `rfOrthogonalSum` | Inline only | Pairwise orthogonality removes every cross term. Zero trailing images cause no division. |
| 33.34 | `rfComparison` | Inline only | Leading errors use the trial elements from 33.32. For trailing targets, the zero element of the sampled span suffices. |
| 33.35 | `rfLoss` | Inline only | The distance formula gives measurable loss with a constant bound for every input. This permits integration under any probability law. |
| 33.36 | `rfGaussianRange` | Inline only | Assume a positive leading width and p greater than one. The tail images in the given basis must be pairwise orthogonal. The conclusion concerns the whole sampled range. |
| 33.37 | `rfGammaChange` | Inline only | The identity of weighted densities may fail on a Lebesgue null set. All shape and rate parameters are positive. |
| 33.38 | `rfGammaTilt` | Inline only | The tilted rate must stay positive. Its normalization proves both finiteness and the value of the exponential moment. |
| 33.39 | `rfMgfDetermines` | Inline only | Analytic continuation uses a connected common domain and agreement on a set accumulating inside it. |
| 33.40 | `rfChiSquared` | Inline only | Positive degrees give a positive shape. The rate parameter is one half. Uniqueness transfers the moment identity to the law. |
| 33.41 | `rfGammaReciprocal` | Inline only | Mathlib supplies the gamma recurrence. The change of weight is legitimate only for shape greater than one. |
| 33.42 | `rfGammaNecessary` | Inline only | On the unit interval the exponential has a positive lower bound. Divergence at shape one is included. |
| 33.43 | `rfDensityMoment` | Inline only | The density proof tests the reciprocal by its distribution. Zero degrees would give a point mass outside this gamma family. |
| 33.44 | `rfNormalColumns` | Inline only | The inverse Gram matrix requires independent rows. The minimum column lies in the span and its squared norm is a diagonal entry. |
| 33.45 | `rfNormalEntries` | Inline only | The row coordinates are real. Compute the matrix product entry by entry on the full row rank locus. |
| 34.1 | `rfSaved` | `Tails.stable_range`, `Tails.geometric`, `Tails.flat_rank`, `Tails.average_error`, `Tails.savings` | Checks the stable rank range, the finite geometric estimate and the flat case. Sections 34.5–9 derive the spectral estimate for the actual Gaussian sample. The saving holds for arbitrary field valued energies. |
| 34.2 | `rfTiltLimit` | `Tails.sign_length`, `Tails.fold_sign`, `Tails.trial_form`, `Tails.least_trial`, `Tails.projected_line`, `Tails.deficit`, `Tails.exact_tilt`, `Tails.approach` | For every realized sign vector the least squares fit gives the projected loss. A sum of squares proves the sharp squared norm, exhibits a maximizing input and checks the perpendicular directions. An explicit threshold controls the distance from the limiting ratio. |
| 34.3 | `rfTwoDiagnostics` | `Tails.diagnostics` | The squared error and squared correlation identities imply both strict comparisons for nonnegative lengths. The normalized leading coordinate is specified by its squared ratio. |
| 34.4 | `rfTailSplit` | `Tails.split_frame`, `Tails.flat_spectral`, `Tails.flat_frobenius` | In tail coordinates with an arbitrary orthonormal retained frame, a nonzero kernel vector attains the spectral bound and summing the coordinate losses gives the Frobenius identity. The leading block is assumed captured. |
| 34.5 | `rfColumnsToNorm` | Inline only | Measurability of a fixed finite set of basis readings gives measurability of the operator norm. |
| 34.6 | `rfSplitOperator` | Inline only | A split orthonormal basis separates the leading column energy from the squared operator bound on the trailing subspace. |
| 34.7 | `rfShiftedTail` | Inline only | The tail probability is bounded by the mean excess divided by the positive threshold increment, using an almost sure comparison. |
| 34.8 | `rfPointwiseWorst` | Inline only | Orthogonal trailing images and the leakage comparison bound the residual for a single successful sample. |
| 34.9 | `rfGaussianSpectral` | Inline only | Gaussian columns give an integrated squared spectral bound and a shifted tail test under the stated split and width assumptions. |
| 34.10 | `rfExampleThreshold` | Inline only | The shifted test reaches a tenth at the stated width. Failure of the direct certificate is a limitation of that test. |
| 34.11 | `rfTwoPointExcess` | Inline only | The two weights and two losses give equality for the closed event. The strict event on these same atoms has mass zero. |
| 34.12 | `rfPlaneDot` | Inline only | Orthonormal synthesis preserves the two-coordinate dot product and the quarter turn gives a perpendicular vector. |
| 34.13 | `rfPlaneProject` | Inline only | The complement projection formula is evaluated on plane inputs with positive leading parameter. |
| 34.14 | `rfPlaneGain` | Inline only | A sharp squared norm for the plane row is attained using its representing vector. |
| 34.15 | `rfRowSingular` | Inline only | A rank-one map with two nonzero factors has one-dimensional range and the stated squared singular gain. |
| 34.16 | `rfSignAxes` | Inline only | Coordinatewise multiplication by real signs preserves inner products and is an involution. |
| 34.17 | `rfMoveLine` | Inline only | Transport of a line through a sign change commutes with the diagonal action and yields the conjugated residual. |
| 34.18 | `rfSignSpectral` | Inline only | Conjugation by the sign isometry preserves the worst residual norm. |
| 34.19 | `rfSignFrobenius` | Inline only | The sum of squared residuals on the standard basis survives the sign change term by term. |
| 34.20 | `rfTailCoordinates` | Inline only | A nonempty unit tail gives two orthonormal coordinate vectors after normalization. |
| 34.21 | `rfActualPlane` | Inline only | The all-positive sampled line reduces the diagonal residual to a plane action and identity on the orthogonal complement. |
| 34.22 | `rfAddComplement` | Inline only | A plane gain of at least one dominates the fixed complement in the full operator norm. |
| 34.23 | `rfSignLoss` | Inline only | For every realized sign vector, positive tail size and leading entry at least one, the full residual has the claimed squared norm. |
| 35.1 | `rfJensenPair` | `Powers.pair`, `Powers.averaged`, `Powers.moment`, `Powers.directions`, `Powers.reading`, `Powers.residual`, `Powers.rayleigh`, `Powers.spectral` | The variance identity and finite weighted power inequality include missing mass at zero. The spectral comparison takes a singular system, an orthonormal projector basis, a maximizing unit vector and a uniform powered bound as data. Section 35.7 removes the attainment hypothesis. |
| 35.2 | `rfMomentBudget` | `Powers.tangent`, `Powers.power_order`, `Powers.rooted`, `Powers.decreasing` | The root test bounds a finite probability mean for every positive integer exponent and nonnegative numerator. Tail ratios decrease under powering. The moment estimate is an input. Sections 35.27–32 derive that input for Gaussian draws. |
| 35.3 | `rfSixProducts` | `Powers.through`, `Powers.next`, `Powers.passes_count`, `Powers.products`, `Powers.minimum_work` | Equal ranges survive each exact basis change. The count includes extraction and proves that q at least two is necessary and sufficient for this test. No numerical stability of orthogonalization is assumed. |
| 35.4 | `rfUnbroken` | `Powers.scale_warning` | The exponent is nineteen. The exact denominator is sixteen times the comparison denominator. The warning concerns scale only and predicts no specific rounding error. |
| 35.5 | `rfGainStep` | Inline only | The adjoint identity and the inner product inequality give the next gain estimate, including a zero input. |
| 35.6 | `rfOddGain` | Inline only | Alternating a bounded map with its adjoint propagates a gain to each odd power. |
| 35.7 | `rfPowerComparison` | Inline only | One output contraction is used for both sides of the odd-power norm comparison. Attainment is unnecessary. |
| 35.8 | `rfIntegralPower` | Inline only | A positive integer moment bound controls the mean of a measurable nonnegative loss on a probability space. |
| 35.9 | `rfFilterLeft` | Inline only | Reassociating the operator compositions identifies the right and left Gram recurrences on every vector. |
| 35.10 | `rfSampleMoment` | Inline only | The pointwise contraction comparison passes to an integral for the same random contraction under the given regularity assumptions. |
| 35.11 | `rfAddZeroWeight` | Inline only | The squared coordinates of a subunit vector become probability weights by adding the missing mass at zero. |
| 35.12 | `rfLeftLength` | Inline only | An eigenbasis for the left Gram operator evaluates the squared adjoint norm as a weighted sum. |
| 35.13 | `rfRayleighPair` | Inline only | A common basis and the given powered eigenvalue relation yield the two Rayleigh quotient comparison. |
| 35.14 | `rfEigenCycle` | Inline only | The left Gram eigenvalue follows the odd exponent for each step of the right-hand recurrence. |
| 35.15 | `rfRayleighFromCycle` | Inline only | The common basis comparison applies to the actual powered map obtained from that recurrence. |
| 35.16 | `rfLongInput` | Inline only | A scalar identity operator with an input longer than one violates the unrestricted inequality. |
| 35.17 | `rfNormalizeMoment` | Inline only | Factoring the positive scale out of the even powers gives an exact equality for every natural order. |
| 35.18 | `rfTailContracts` | Inline only | Each normalized entry lies in the unit interval, so increasing the order cannot increase its contribution. |
| 35.19 | `rfFlatTail` | Inline only | A flat positive tail contributes its full cardinality even after raising the order. |
| 35.20 | `rfTwoTail` | Inline only | The two entries at full and half scale give an exact factor of sixteen in the decay of the excess. |
| 35.21 | `rfTransportBasis` | Inline only | A linear image takes two sets with equal spans to two sets with equal spans. |
| 35.22 | `rfAllBasisChanges` | Inline only | Repeated exact span replacement preserves the range at every iteration. No rounding model is used. |
| 35.23 | `rfCountableTest` | Inline only | The lengths on a fixed dense sequence suffice to check the norm bound. |
| 35.24 | `rfMeasuredNorm` | Inline only | Measurability on countably many test points gives measurability of the norm without a maximizing selection. |
| 35.25 | `rfMeasuredProduct` | Inline only | For a fixed operator and measurable tests, the contraction hypothesis dominates both scalar readings. |
| 35.26 | `rfMeasuredMoment` | Inline only | The measurable test formulation applies the moment estimate to a separable source. |
| 35.27 | `rfPoweredData` | Inline only | The trailing orthogonality data and the powers of the trailing lengths are transported to the iterated map. |
| 35.28 | `rfComplementTests` | Inline only | Testing projection away from sampled images gives measurable lengths for fixed input vectors. |
| 35.29 | `rfGaussianPower` | Inline only | The integral of the original residual raised to the specified even power is controlled using the powered Gaussian sample. |
| 35.30 | `rfNoMoment` | Inline only | Vanishing of the positive moment forces almost sure vanishing of the nonnegative reading. |
| 35.31 | `rfGaussianCapture` | Inline only | The zero tail scale yields almost sure capture for the Gaussian construction without division by the scale. |
| 35.32 | `rfGaussianScaled` | Inline only | A positive tail bound gives the normalized moment and mean estimate for the actual draw. |
| 35.33 | `rfTailSupport` | Inline only | The support of positive powers after k leading values is bounded by the excess rank. Extra slots contribute zero. |
| 35.34 | `rfRankTail` | Inline only | The positive first trailing singular value normalizes the tail. Each retained positive power is at most one. |
| 35.35 | `rfOrderZero` | Inline only | The order-zero sum includes the zero entry with exponent zero, which prevents the positive-order support argument. |
| 35.36 | `rfGaussianRank` | Inline only | The Gaussian power estimate uses ordered actual singular values, a positive scale and a nonempty trailing block. |
| 35.37 | `rfRankPasses` | Inline only | The least admissible pass count is tested against the bound from the preceding corollary for the stated dimensions. |
| 36.1 | `rfAtOne` | `Powers.endpoint`, `Powers.parity`, `Powers.odd`, `Powers.invariant`, `Powers.bounded`, `Powers.history` | The polynomial recurrence yields the endpoint, parity, the odd factorization, the interval bound and membership of each filtered sample combination in the actual block history. Sections 36.5–10 also prove the trigonometric formula and exact degree. |
| 36.2 | `rfLeakRoot` | `Powers.increasing`, `Powers.ratio`, `Powers.small`, `Powers.growth`, `Powers.ratio_bound`, `Powers.cancellation`, `Powers.projected`, `Powers.root`, `Powers.fraction` | The squared projection bound holds for every unit input under the stated exponential laws, a singular system, a padded right inverse on all leading rows, a tail operator bound and a basis containing the history. The rational root comparison is exact. Section 36.34 derives the bound for the full history in singular coordinates. Rank truncation is separate. |
| 36.3 | `rfFilter` | `Powers.five`, `Powers.quotient_example` | The six recurrence values, fifth power, endpoint and worked comparison of the two normalized leakage ratios are exact in an ordered field. |
| 36.4 | `rfHistory` | `Powers.storage_cost`, `Powers.capacity` | Summing one full width for each retained block gives the candidate count. Width twenty-four fits exactly through round seven. This calculation excludes temporary memory and rank reduction. |
| 36.5 | `rfChebZones` | Inline only | The first-kind polynomial has exact degree and the two real interval representations used in the filter. |
| 36.6 | `rfCoshSmall` | Inline only | The small-argument hyperbolic cosine estimate retains the comparison with the value at one. |
| 36.7 | `rfEdgeGrowth` | Inline only | The inverse hyperbolic cosine lower bound supplies a quantitative exponential response beyond the cutoff. |
| 36.8 | `rfSkipEven` | Inline only | Two applications of the Chebyshev step eliminate the intervening parity. |
| 36.9 | `rfOddFactor` | Inline only | An identity of polynomials factors out one variable and expresses the remainder in its square. |
| 36.10 | `rfOddDegree` | Inline only | The quotient polynomial has exact degree q, and evaluation requires no division by a possibly zero argument. |
| 36.11 | `rfOddOrdered` | Inline only | A coupled induction compares recurrence values and forward differences for two parameters above one. |
| 36.12 | `rfOddRatio` | Inline only | The normalized inverse response decreases in the weak sense beyond the edge. |
| 36.13 | `rfOddCutoff` | Inline only | At a positive cutoff the largest admissible ratio obeys the exponential estimate. |
| 36.14 | `rfCompareFifth` | Inline only | The two fifth-order filters are evaluated with identical edge normalization and the original target in the numerator. |
| 36.15 | `rfTanhSign` | Inline only | The hyperbolic tangent subtraction law supplies the derivative sign on the nonnegative half-line. |
| 36.16 | `rfLogFilter` | Inline only | The two log cosh terms have the asserted derivative with positive arguments for the logarithms. |
| 36.17 | `rfContinuousOrder` | Inline only | For real orders at least one the response quotient is monotone, independently of any polynomial representation. |
| 36.18 | `rfHistoryFilter` | Inline only | Linear combinations of retained stages realize a polynomial of bounded degree for every column. |
| 36.19 | `rfHistoryCheb` | Inline only | The odd Chebyshev column belongs to the retained history up to the stated integer round. |
| 36.20 | `rfHistoryCoordinates` | Inline only | Linear synthesis transports this membership into the chosen output coordinates. |
| 36.21 | `rfChebReflect` | Inline only | Reflection of the polynomial argument gives the parity factor at all natural orders, including zero. |
| 36.22 | `rfSumErrors` | Inline only | The two scalar error contributions obey the sharp Euclidean two-coordinate inequality. |
| 36.23 | `rfBlockOutput` | Inline only | Orthogonal input splitting and separate output bounds give an operator norm estimate. |
| 36.24 | `rfExpBlocks` | Inline only | The exponential coefficient yields the squared correction under the root after the split estimate. |
| 36.25 | `rfTrialBound` | Inline only | Approximation by a trial vector in the retained space controls the projection error on the high subspace. |
| 36.26 | `rfOnRowsPerp` | Inline only | Orthogonality to a coordinate subspace forces the corresponding coordinates to vanish. |
| 36.27 | `rfRowsNorm` | Inline only | Coordinatewise absolute bounds yield a norm bound by summing the squares. |
| 36.28 | `rfColumnMix` | Inline only | A coefficient vector synthesizes an element of the space containing the given filtered columns. |
| 36.29 | `rfTailThroughBound` | Inline only | A filter bounded by one on the trailing coordinates cannot increase the padded coupling norm. |
| 36.30 | `rfPriceHigh` | Inline only | Scaling the high input by the target-to-response ratios bounds its norm and preserves support. |
| 36.31 | `rfMatchHigh` | Inline only | A right inverse on the full leading block matches the high target and cancels all intervening rows. |
| 36.32 | `rfLowRows` | Inline only | Outside the high support the diagonal bound controls the image of the entire orthogonal input component. |
| 36.33 | `rfFilterTests` | Inline only | The same odd polynomial gives the high-row ratio estimate and the trailing response bound. |
| 36.34 | `rfHistorySpectral` | Inline only | The projected diagonal map is controlled on the full history with the given leading inverse. No subsequent rank truncation is asserted. |
| 36.35 | `rfMiddleExample` | Inline only | A three-coordinate example distinguishes solving the high row alone from imposing both leading constraints. |
| 36.36 | `rfCheckDegree` | Inline only | A sufficient degree budget bounds the dimensionless leakage multiplier using the exponential test. |
| 37.1 | `rfCompare` | `Truncation.right_split`, `Truncation.rank_iff`, `Truncation.short`, `Truncation.extremal`, `Truncation.compare`, `Truncation.projected_trial`, `Truncation.leading_bound`, `Truncation.sample_bound` | The proof derives the two matrix trial bounds, the exact error split, and optimality from a supplied spectral basis of the compressed matrix. Competitors supply a right frame of width k with zero coefficients allowed. Frame completion and Gaussian integration are external. |
| 37.2 | `rfSeparateMax` | `Truncation.upper`, `Truncation.lower`, `Truncation.interlace`, `Truncation.spectral`, `Truncation.displayed_gram`, `Truncation.displayed_best`, `Truncation.exhibit`, `Truncation.separate_maxima` | A dimension argument transfers any rank factorization error bound to the compressed tail using supplied spectral coordinates. The example verifies the small optimum, squared losses on every input and unit witnesses attaining the separate maxima. |
| 37.3 | `rfScore` | `Truncation.exact_tail`, `Truncation.score`, `Truncation.budget` | The exact matrix energy identity and both directions of the budget comparison hold for any orthonormal frames. A selected spectral frame identifies the score with the leading energy. No floating point tolerance is modeled. |
| 37.4 | `rfBudgetChoice` | `Truncation.affordable` | For each natural prefix length of the displayed list, the energy test succeeds exactly from three onward. The residual amounts at two, three and four are verified. |
| 37.5 | `rfLowestWeights` | Inline only | Moving a fixed amount of weight to the lower entries gives a lower bound. A nonnegative threshold permits excess total mass. |
| 37.6 | `rfTestMass` | Inline only | Expansion in a complete right singular basis and Bessel bound the weights from an orthonormal test family. |
| 37.7 | `rfPartialEnergy` | Inline only | Partial orthonormal systems bound the full squared singular sum. Equality holds for every complete orthonormal basis. |
| 37.8 | `rfShortLower` | Inline only | The kernel dimension of any feasible map supplies enough orthonormal directions for the lower bound on the residual. |
| 37.9 | `rfShortBest` | Inline only | Prescribing basis images constructs one optimum. The rank and exact error follow without uniqueness or a strict gap. |
| 37.10 | `rfSplitShort` | Inline only | Subspace inclusion preserves rank and orthogonal projection splits the lifted error into two squared Frobenius costs. |
| 37.11 | `rfBestInSpace` | Inline only | For a budget smaller than input dimension the projected problem admits an optimizer. The comparison covers every admissible ambient competitor. |
| 37.12 | `rfShortSpace` | Inline only | If the range budget covers all of S, projection is optimal even against competitors with unrestricted rank into S. |
| 37.13 | `rfShortTrial` | Inline only | The right inverse yields an actual rank-limited competitor with the exact leakage cost. The trailing images alone must be pairwise orthogonal. |
| 37.14 | `rfFitMinimum` | Inline only | The infimum over admissible coefficients is attained. The proof handles budgets at least the input dimension and the zero comparator. |
| 37.15 | `rfLiftFit` | Inline only | Lifting through the column map onto its range allows fixed coefficients across rank changes. Both rank inequalities use dimension of images. |
| 37.16 | `rfFitLaw` | Inline only | Strict sublevels are open by a fixed feasible trial near each list. Integrability uses the constant bound on the optimum. |
| 37.17 | `rfGaussianFit` | Inline only | The enlarged list must be measurable and include the sampled span almost surely. No measurable singular vector selection is assumed. |
| 37.18 | `rfGaussianShort` | Inline only | Coordinate evaluation followed by A gives a measurable sample list. Its span is the required space even with dependent columns. |
| 38.1 | `rfMissMass` | `Truncation.centered`, `Truncation.forward_center`, `Truncation.adjoint_center`, `Truncation.eigen`, `Truncation.covariance_denominator`, `Truncation.lower_score`, `Truncation.trace`, `Truncation.unit_interval`, `Truncation.misplaced` | The two centered actions, covariance eigenvector law, explained energy bound, projector weights and mass equality are proved in matrix coordinates. The spectral basis and the mean equation are supplied. |
| 38.2 | `rfGap` | `Truncation.fraction`, `Truncation.weighted`, `Truncation.angles`, `Truncation.bills`, `Truncation.gap`, `Truncation.recover_mass` | The reconstruction excess equals the missed head bill less the tail gain, and bounds the missing mass times the gap. Dividing requires a positive gap. The angle identity uses supplied squared singular values of the overlap matrix. |
| 38.3 | `rfNearTie` | `Truncation.zero_mean`, `Truncation.gram_pair`, `Truncation.pair_loss`, `Truncation.orthogonal_answers`, `Truncation.relative_tie` | The three-row construction takes two scales with the specified squares. It verifies centering, the diagonal Gram operator, the loss of any line, orthogonal witnesses, equality in the gap estimate and the exact relative factor. |
| 38.4 | `rfCenters` | `Truncation.translate`, `Truncation.merge`, `Truncation.stream` | The finite-list translation law yields the two-batch decomposition from the mean equations. The example checks both within-batch losses and both contributions about the global center. |
| 39.1 | `rfSymFailure` | `Columns.form_mix`, `Columns.null`, `Columns.symmetrize`, `Columns.negative`, `Columns.factor`, `Columns.gram_eigenpair`, `Columns.projector`, `Columns.full_gram` | On (1,−2), the original form gives one. Twice the symmetrized projection gives minus two, so the symmetrized projection itself gives minus one. A supplied symmetric generalized inverse gives the projector and Gram factorization. Spectral factors and singular pairs are inputs. |
| 39.2 | `rfCompletion` | `Columns.same_kernel`, `Columns.agreement`, `Columns.minimum`, `Columns.unique_minimum`, `Columns.plane_square`, `Columns.completion`, `Columns.ray`, `Columns.no_upper` | For any positive semidefinite matrix, a symmetric H satisfying GHG = G yields a positive least completion. No square root or full column rank is assumed. The interval and unbounded ray are proved over ordered fields. |
| 39.3 | `rfZeroPivot` | `Columns.null`, `Columns.zero_diagonal`, `Columns.zero_pivot` | A null quadratic form forces the entire matrix image to vanish. Every zero diagonal forces a zero row, and the two-dimensional criterion includes the sign of the remaining diagonal. |
| 39.4 | `rfDuplicate` | `Columns.compressed`, `Columns.reduced`, `Columns.redundant`, `Columns.observations`, `Columns.duplicate` | Test combinations shrink the answer in positive order. A reverse combination restores it. The two numerical queries have explicit generalized inverses, identical answers and no ordinary inverse for the repeated block. |
| 40.1 | `rfTraceBridge` | `Columns.trace_gram`, `Columns.projected_gram`, `Columns.remainder_gram`, `Columns.deficit`, `Columns.truncation`, `Columns.spectral_trace`, `Columns.gram_spectrum`, `Columns.trace_norm`, `Columns.loss`, `Columns.transfer` | For a supplied Gram factor and nested orthogonal projectors the squared Frobenius loss equals the trace deficit. A supplied eigenbasis of the positive residual certifies the singular value sum. The expectation transfer assumes the earlier bound. The Gaussian law, basis existence and optimal rank comparison are external. |
| 40.2 | `rfWrongOrder` | `Columns.diagonal`, `Columns.diagonal_positive`, `Columns.wrong_order` | Both positive matrices have trace six. Neither dominates the other. The difference has a certified right singular basis with singular values four and four. |
| 40.3 | `rfTraceBox` | `Columns.update_trace`, `Columns.signed_stream`, `Columns.monotone`, `Columns.budget`, `Columns.robust` | Signed outer products give the exact stream trace. Under positive order, an upper estimate of the total and a lower estimate of the retained trace certify both deficit bounds. |
| 40.4 | `rfTraceRounding` | `Columns.rounding`, `Columns.monotone` | The interval bounds are sharp over all admissible values. One example crosses the rank-three limit and another meets it. Every retained amount at least as large as the fourth-rank amount meets the budget. |
| 41.1 | `rfShifted` | `Holdout.quotient`, `Holdout.eigen`, `Holdout.condition` | Positive order and a supplied quadratic residual bound give the quotient interval. With a supplied normalizing change of variables the same interval holds for every eigenpair. Comparing the extreme eigenvalues gives the condition estimate. Existence of the change of variables and spectral decomposition is external. |
| 41.2 | `rfSevenSteps` | `Holdout.inverse`, `Holdout.stretch`, `Holdout.exterior`, `Holdout.component`, `Holdout.cg_comparison`, `Holdout.cg_norm`, `Holdout.scalar_step`, `Holdout.seven` | Checks the shifted inverse on a retained frame. The Chebyshev estimate uses eigenvalues rescaled to start at one, a trial error satisfying the polynomial identity and an energy comparison supplied by conjugate gradient theory. It gives the seven step strict inequality for positive initial norm. A scalar operator is solved in one step. |
| 41.3 | `rfFlatShift` | `Holdout.flat` | On the omitted coordinates the equal eigenvalues give an exact quadratic gain, an attaining unit vector and both certificates after summing the diagonal. A positive shift and nonempty tail are required. |
| 41.4 | `rfOverestimate` | `Holdout.excess`, `Holdout.wrong_order` | Checks the diagonal form on every vector. The largest residual reading on unit vectors is zero. Both extreme coordinate quotients and their ratio are exact. |
| 42.1 | `rfFactor` | `Holdout.left`, `Holdout.regression`, `Holdout.updates`, `Holdout.recovery`, `Holdout.reconstructed`, `Holdout.dot_mean`, `Holdout.dot_times`, `Holdout.dot_cov`, `Holdout.mean_entry`, `Holdout.second_entry`, `Holdout.entry`, `Holdout.mean_product`, `Holdout.unbiased`, `Holdout.conditional_recovery`, `Holdout.gaussian_input`, `Holdout.cancel`, `Holdout.average_pair`, `Holdout.averaged_energy`, `Holdout.batches` | Checks linear updates, least squares, the energy split and the exact iterated expectation with a supplied orthonormal complement and entry covariances. Centering gives unbiasedness. Averaging uses zero cross moments. The Gaussian interpretation requires conditional rotation, full rank, the radial recurrence of Chapter 33 and the tower law. |
| 42.2 | `rfRankMonotone` | `Holdout.rank_order`, `Holdout.allocation_bound` | A pointwise rank cap controls the reciprocal. Positive expectation transfers a given first sketch bound to the product bound using the conditional formula and tower hypothesis. |
| 42.3 | `rfAllocation` | `Holdout.allocation`, `Holdout.best_split` | Compares the three choices and shows the smaller value 85/27 at width eighteen. Every other feasible integer lies below eighteen or at least nineteen and has strictly larger product bound. |
| 42.4 | `rfBlind` | `Holdout.axis_blind`, `Holdout.blind` | Two distinct multiples of the first axis give identical observations. More generally every shorter linear measurement identifies two distinct inputs by the finite kernel theorem. |
| 43.1 | `rfBothSides` | `CoreSketch.reflect`, `CoreSketch.right_half`, `CoreSketch.left_half`, `CoreSketch.omitted`, `CoreSketch.one_side`, `CoreSketch.row_fit`, `CoreSketch.blocks`, `CoreSketch.overlap` | For supplied orthonormal frames and their complements the four-block identity holds for every rectangular core. The one-sided losses together count the outside block twice. The ideal core counts it once. |
| 43.2 | `rfCore` | `CoreSketch.solves`, `CoreSketch.left_inverse`, `CoreSketch.expand_left`, `CoreSketch.expand_right`, `CoreSketch.recover`, `CoreSketch.affine`, `CoreSketch.affine_right`, `CoreSketch.mean_extra`, `CoreSketch.expected`, `CoreSketch.safe` | Supplied left inverses give the three contamination terms. Iterated linear averages with centering against fixed matrices and the two second moment laws yield the exact risk and the cleared bound. The Gaussian laws, integrability and almost sure rank conditions are external. |
| 43.3 | `rfMergedCenter` | `CoreSketch.outer_left`, `CoreSketch.outer_tr`, `CoreSketch.rank_one`, `CoreSketch.add_sketch`, `CoreSketch.centered`, `CoreSketch.merge_integer` | The actual two-sided map preserves a rank-one update and sums of worker matrices. Given the global count and row sum, the scaled centered sketch follows by one signed correction. The integer identity uses no division. |
| 43.4 | `rfCoupled` | `CoreSketch.tilted`, `CoreSketch.paired`, `CoreSketch.examples` | Only the product of the two factors enters a pure outside block. At factors two and two the expected loss is five times the outside energy e, including when e is zero. A quotient of losses requires e positive. An asymmetric pair of factors is compared with equal factors for each pure block. |
| 44.1 | `rfMissBudget` | `Validation.dominant`, `Validation.small`, `Validation.event_le`, `Validation.independent_test`, `Validation.zero_norm`, `Validation.budget` | A supplied unit eigenvector of the Gram matrix gives the deterministic bound in every direction. With a one dimensional small ball estimate and the joint probability from independent probes, positivity of expectation yields the risk bound. Gaussian rotation and the density estimate are inputs. |
| 44.2 | `rfUnseen` | `Validation.holdout`, `Validation.axes` | In any proper orthonormal frame containing the probes, the residual annihilates them, is idempotent and attains squared gain one. The two coordinate residual is computed on every input. The frame is supplied. |
| 44.3 | `rfEffective` | `Validation.weighted_mean`, `Validation.weighted_scale`, `Validation.weighted_cross`, `Validation.constant`, `Validation.unbiased`, `Validation.deviation`, `Validation.variance`, `Validation.positive_sum`, `Validation.sandwich`, `Validation.equal_weights` | In singular coordinates, the first moments and pairwise centered products of squared coordinates give unbiasedness and the exact variance of the average. The Gaussian second and fourth moments are inputs. Nonnegative weights give the effective count bounds. Equal nonzero weights attain the upper bound. |
| 44.4 | `rfVarianceBudget` | `Validation.chebyshev`, `Validation.sufficient`, `Validation.effective_budget`, `Validation.floor_budget`, `Validation.uneven` | Positivity of expectation proves the probability comparison including equality at the threshold. The cleared effective count test yields the two budget cutoffs. A mixed spectrum illustrates an intermediate budget. |
| 45.1 | `rfMenu` | `Stopping.allowances`, `Stopping.either`, `Stopping.menu`, `Stopping.selected`, `Stopping.diagonal`, `Stopping.unique_acceptance` | Finite integer weights give the sum bound and the union estimate, including a choice based on the observed reports or no returned index. The diagonal example attains the full factor. Each candidate needs its own valid marginal guarantee. |
| 45.2 | `rfReserve` | `Stopping.one_step`, `Stopping.reserve`, `Stopping.average`, `Stopping.union`, `Stopping.adaptive` | The spending identity, the minimum remaining reserve, averaging over observed histories and the simultaneous guarantee hold for every finite horizon. The conditional miss bounds are supplied. The infinite-horizon probability limit is external. |
| 45.3 | `rfSharedBatch` | `Stopping.minimum`, `Stopping.menu` | The integer comparison proves that six is the minimum batch size for this common allowance. The single-candidate probe estimate is an input from the previous chapter. |
| 45.4 | `rfCertifiedShift` | `Stopping.certified` | Clearing the shift denominator gives seven from the trace and seven halves from the spectral test. The comparison assumes positive order and the stated event of successful validation. |
| 46.1 | `trFour` | `Trace.isotropic_trace`, `Trace.sign_trace` | The inline integral identity sums four probes. The arbitrary-dimensional result derives the second moments of the full sign ensemble. |
| 46.2 | `trTrade` | `Probes.samples`, `Probes.equal_polynomials`, `Probes.spectrum` | Keep both antipodal signs in the census. The two spectra agree even though the exact sampler changes. |
| 46.3 | `trBlind` | `Probes.blind`, `Probes.complement` | Evaluate all four signs and identify the complementary direction. |
| 46.4 | `trSkew` | `Trace.decompose`, `Trace.skew_vanishes`, `Trace.trace_sym`, `Trace.recover_entry`, `Trace.visible_iff`, `Trace.isotropic_trace`, `Trace.sign_trace` | For a commutative ring with a half, equality on every quadratic probe is equivalent to equality of symmetric parts. Unbiasedness needs only linear averaging and the identity second moment. |
| 46.5 | `trAxisCensus` | Inline only | Uniform sampling of one coordinate scaled by the square root of the count has identity second moment despite dependence. |
| 46.6 | `trAxisSpread` | Inline only | Diagonal readings give the exact coordinate-sampling variance. Off-diagonal entries do not enter these readings. |
| 46.7 | `trAxisNeedle` | Inline only | Only the distinguished coordinate can report a nonzero diagonal entry. The zero-amplitude case is allowed. |
| 46.8 | `trFittedBlind` | Inline only | The one-vector fit is a projection. The residual annihilates the fitted sign vector even when its trace is positive. |
| 46.9 | `trFittedFresh` | Inline only | At a fixed observed sign vector the second probe law must supply the required second moments. Unconditional isotropy alone is insufficient. |
| 47.1 | `trThree` | Inline only | Completed by 47.5. Two preimages per output, with all three pair products checked. |
| 47.2 | `trFourth` | Inline only | Completed by 47.6. The original fair cubes give zero first sums and second sums equal to eight and sixteen times their respective sizes. |
| 47.3 | `trPositive` | Inline only | Exact. The sum-of-squares recursion is on natural units. The proof expands the square of the total by induction and applies one nonnegative cross-term comparison. The nearby paragraph about nonnegative real eigenvalues is a separate obligation. |
| 47.4 | `trZeroMean` | Inline only | Completed by 47.7. Arbitrary real k, both sign cases, trace and the exact zero exception. |
| 47.5 | `trReduction` | Inline only | Two preimages per output, with all three pair products checked. |
| 47.6 | `trPairVariance` | Inline only | The original fair cubes give zero first sums and second sums equal to eight and sixteen times their respective sizes. |
| 47.7 | `trZeroRelative` | Inline only | Arbitrary real k, both sign cases, trace and the exact zero exception. |
| 47.8 | `trToggleRules` | Inline only | Boolean flip, involution, real sign changes and unit squared character. No finiteness needed here. |
| 47.9 | `trOddEndpoint` | Inline only | A coordinate changing the sign of a product of distinct increasing pairs is chosen by comparing endpoints. |
| 47.10 | `trCancelFlip` | Inline only | The finite cube is permuted by one fixed flip and the real sum equals its negative. |
| 47.11 | `trCubeOrthogonal` | Inline only | Both first and mixed sums over the cube, including the equal-pair factor equal to the cube size. |
| 47.12 | `trNoDrift` | Inline only | Unnormalized sum over the cube of any real weighted combination of increasing-pair characters. |
| 47.13 | `trCubeEnergy` | Inline only | An arbitrary finite set of increasing pairs and real weights. A double sum retains exactly the matching terms. |
| 47.14 | `trSplitTable` | Inline only | Finite real symmetric table, diagonal and twice the strictly upper sum by transposition. |
| 47.15 | `trRealDeviation` | Inline only | Subtraction of the diagonal leaves the exact signed upper-triangle expression at each vertex. |
| 47.16 | `trRealSignVariance` | Inline only | Uniform mean and mean squared error for a symmetric real table in any finite dimension, including zero. |
| 47.17 | `trByLabel` | Inline only | Weighted summation by finite labels. This identity does not require positive weights. |
| 47.18 | `trLocalScore` | Inline only | Finite seed weights with the stated restriction equations for all sets of at most four indices. Scores factor through a fixed such set. |
| 47.19 | `trAddScores` | Inline only | Linearity of the marginal comparison with a common denominator for all terms. |
| 47.20 | `trTwoScores` | Inline only | Finite two-coordinate scores with first and second moments transferred separately. Shared indices are allowed. |
| 47.21 | `trFourVariance` | Inline only | One and two moment calculations for symmetric real tables from uniform laws on at most four bits. Probabilities use nonnegative weights. |
| 47.22 | `trWeightsTotal` | Inline only | Normalization follows from the empty restriction. The cube has positive cardinality even in dimension zero. |
| 47.23 | `trTripleFaces` | Inline only | Every three-coordinate output has exactly one seed and all outputs have even parity. Compare the explicit squared sums in 47.6. |
| 47.24 | `trNormalDerivatives` | Inline only | Real differentiation of the exponential of half the square through order four at zero. |
| 47.25 | `trNormalMoments` | Inline only | Standard Gaussian on the real line. Use its transform on the entire real line and identify its moments by differentiation at zero. |
| 47.26 | `trNormalSquare` | Inline only | L2 integrability and variance of the squared real coordinate under the standard Gaussian law. |
| 47.27 | `trGaussianSpectrum` | Inline only | Weighted sum of independent squares under a finite product of standard normal measures. No positivity restriction on the coefficients. |
| 47.28 | `trGaussianBasis` | Inline only | Measurable reading with a given orthonormal diagonal representation. Existence of an eigenbasis is a separate obligation. |
| 47.29 | `trEigenReading` | Inline only | Real symmetric matrix on a finite index type. The coefficients are coordinates in its orthonormal eigenbasis. |
| 47.30 | `trEigenMass` | Inline only | The entrywise square sum equals the spectral square sum by the trace of the matrix square. Symmetry is essential. |
| 47.31 | `trGaussianMatrix` | Inline only | One standard Gaussian probe in finite-dimensional real Euclidean space. The mean is the trace and the variance includes the whole diagonal. |
| 47.32 | `trDiagonalSaving` | Inline only | Compares the Gaussian variance with the uniform sign mean squared error in the original coordinates. Equality holds precisely for a zero diagonal. |
| 47.33 | `trRealBudget` | Inline only | Positive semidefinite real matrix. The cross terms use each unordered pair of eigenvalue indices exactly once. |
| 47.34 | `trEnergyPos` | Inline only | For any real matrix with the same finite row and column index type, positive squared Frobenius norm is equivalent to being nonzero. |
| 47.35 | `trEffectiveCount` | Inline only | For a nonzero positive semidefinite real matrix the trace ratio lies in the dimension interval. The variance comparison is for one Gaussian probe. |
| 47.36 | `trOuterReading` | Inline only | The outer-product quadratic form factors into two identical signed sums. The identity is pointwise. |
| 47.37 | `trOuterMass` | Inline only | The squared diagonal sum involves fourth powers. The full squared sum is the square of the trace. |
| 47.38 | `trSparseRowLaw` | Inline only | Four-way fairness suffices for the centered second moment of the quadratic reading. The mean is the trace. |
| 47.39 | `trSparseFourth` | Inline only | Rearranging the centered second moment gives the fourth moment of the original linear reading. |
| 47.40 | `trSparseZero` | Inline only | Nonnegative summands vanish individually. The criterion includes empty support as well as a single active coordinate. |
| 47.41 | `trUpperFourth` | Inline only | The symmetric entrywise square table counts strict upper pairs once. Its two triangles explain the coefficient six. |
| 47.42 | `trTiltStep` | Inline only | All real tilts lie in the interior of the Gaussian integrability set. The differentiation theorem applies for every natural power. |
| 47.43 | `trNormalRowMean` | Inline only | Equal weights under the product normal law give mean one, variance 2/m and its square root as standard deviation. |
| 48.1 | `trAmplify` | Inline only | Exact for the integer identity behind the fourfold slack. The probabilistic result still needs the majoritarian subset bound under independence and group failure probabilities. Median.reciprocal gives the same denominator factorization. |
| 48.2 | `trBudget` | Inline only | Exact for the stated natural-number budget and reciprocal comparison. The group-level probability depends on the separate amplification argument and on the preceding sign variance estimate. |
| 48.3 | `trMedian` | Inline only | Exact for the three-point integer interval lemma. Its disjunction encodes the endpoint constraints for each possible good pair. Median.robustness supplies a general deterministic proof for a sorted split at the middle element. |
| 48.4 | `trRepeat` | Inline only | See 48.5. All odd sizes and equality of failure events. The last implication works for any real set function. |
| 48.5 | `trSharedMedian` | Inline only | All odd sizes and equality of failure events. The last implication works for any real set function. |
| 48.6 | `trBatchLaw` | Inline only | Positive sample count, square integrability and pairwise independence. Common means and variances are explicit. |
| 48.7 | `trBatchRisk` | Inline only | Chebyshev for the actual average at a positive relative threshold. The single-reading variance cap is an input. |
| 48.8 | `trBatchEighth` | Inline only | An open failure event outside a closed interval is included in the weak tail used by Chebyshev. |
| 48.9 | `trOneMedian` | Inline only | Existence and uniqueness for every real tuple of odd length. Ties are allowed. |
| 48.10 | `trBadIndices` | Inline only | Follows the sorting permutation back to a set of exactly k+1 original indices. No distributional assumptions. |
| 48.11 | `trWitnessRisk` | Inline only | Joint independence of events and an individual risk bound give a product estimate for any specified finite intersection. |
| 48.12 | `trMedianRisk` | Inline only | Probability of existence of a failing median, using an upper bound on the number of possible witness sets. |
| 48.13 | `trMedianOfBatches` | Inline only | Pairwise independence inside groups. Requires joint independence of their failure events. Common variance bound given. |
| 48.14 | `trMillionth` | Inline only | Applies the median bound to 41 groups of 256 readings. The tolerance comparison is strict. |
| 48.15 | `trIndependentMisses` | Inline only | Mutual independence of measurable group outputs implies the event hypothesis of Theorem 48.12. |
| 48.16 | `trSingleBudget` | Inline only | Exact sample threshold for the stated Chebyshev bound at tolerance one quarter. This is a comparison of certificates, with no assertion of a necessary sample size for an estimator. |
| 48.17 | `trGaussianInputs` | Inline only | Nonzero real positive semidefinite matrix. Derives the mean, square integrability, positive trace and relative variance cap from the one-probe formula. |
| 48.18 | `trGaussianEighth` | Inline only | An end-to-end application to a batch of pairwise independent Gaussian vectors. The condition on size is m times the squared tolerance at least sixteen. |
| 48.19 | `trSharedSeed` | Inline only | One shared approximate inverse, eight equiprobable seeds and any odd number of identical outputs. Conditional failure is the finite ratio on a non-null singleton. |
| 49.1 | `trRotated` | Inline only | Exact for the cleared two-plane trace identity. The proof uses the two integer numerators. See 49.7–49.10 for the general real identity. |
| 49.2 | `trMoreNoise` | Inline only | See 49.5. Uniform sign average, two masses, centered moments and both sums of squared entries. |
| 49.3 | `trMix` | Inline only | Exact for adding the two integer group totals. See 49.23 for the mixed error on a finite family of probability spaces with branchwise square integrability. |
| 49.4 | `trCost` | Inline only | See 49.6. Constructive two-batch schedule with labelled outputs. See 49.10 for the projected reading and 49.17 and 49.22 for the probability statements. |
| 49.5 | `trPlaneLaw` | Inline only | Uniform sign average, two masses, centered moments and both sums of squared entries. |
| 49.6 | `trBatched` | Inline only | Constructive two-batch schedule with labelled outputs. See 49.10 for the projected reading and 49.17 and 49.22 for the probability statements. |
| 49.7 | `trProjectors` | Inline only | Two finite real coordinate spaces with QᵀQ equal to the identity on the column labels. Empty spaces are allowed. |
| 49.8 | `trTraceSplit` | Inline only | Both mixed traces vanish. Rectangular cyclicity identifies the compression term for any square real A. |
| 49.9 | `trPayColumns` | Inline only | The sum of the actual column pairings gives the trace of the compression even without orthonormality. |
| 49.10 | `trOneRead` | Inline only | The input projection and single-product correction are equal to the corresponding matrix operations. |
| 49.11 | `trEnergyTrace` | Inline only | Energy denotes the squared Frobenius norm. The trace is taken on row labels for a rectangular real matrix. |
| 49.12 | `trProjectedEnergy` | Inline only | Symmetry and idempotence are sufficient. These are discharged for both pilot projectors in 49.7. |
| 49.13 | `trComplementLoss` | Inline only | The exact squared energy lost is that of DAP. Vanishing of this block is the equality condition. |
| 49.14 | `trInvariant` | Inline only | Tests the block on every vector and derives the converse with coordinate vectors. |
| 49.15 | `trExpandReading` | Inline only | Entry formula for any real square matrix, including the actual signed coordinate function in Chapter 47. |
| 49.16 | `trIsotropicMean` | Inline only | Assumes integrable pair products with identity second moments. No centering of each coordinate is required. |
| 49.17 | `trFixedPilot` | Inline only | Hold Q fixed and impose isotropy on that probability space. No claim follows from marginal isotropy alone. |
| 49.18 | `trSpikeLaw` | Inline only | Normalized counting averages for the n possible spike labels with n positive. |
| 49.19 | `trSpikeBias` | Inline only | The same label chooses the probe and column. The output is one for each label while the trace exceeds one. |
| 49.20 | `trUniformCube` | Inline only | Transport any reading of the full sign cube under its uniform law. The empty index type gives one vertex. |
| 49.21 | `trSignsOnSpace` | Inline only | Single-probe square integrability and variance computed from the actual sign law and 47.16. |
| 49.22 | `trSignCorrections` | Inline only | Symmetric A and pairwise independent uniform probes on the fixed pilot law. Includes the constant contribution, positive sample count and one-sided energy bound. |
| 49.23 | `trPilotRisk` | Inline only | Finite weighted sum over pilot branches with branch-specific probability spaces. The identity also holds for signed weights of total one. |
| 49.24 | `trAverageResidual` | Inline only | Nonnegative probabilities and a fixed positive number of probes. This bound uses a supplied average residual estimate. |
| 49.25 | `trJointPilot` | Inline only | Arbitrary pilot information in a joint probability space. Square integrability and a constant conditional expectation give the variance identity without assuming countably many outputs. |
| 49.26 | `trNoColumns` | Inline only | The empty matrix has a vacuous column Gram identity and contributes no trace. Its complementary action is the identity. |
| 49.27 | `trDroppedRuns` | Inline only | A finite sign calculation contrasts the all-runs error with the full-basis branch. Only the empty branch has a random correction. |
| 49.28 | `trOneRowLaw` | Inline only | Uniform signs on the finite cube give the integrability and population variance of the rank-one reading. |
| 49.29 | `trRowAverage` | Inline only | Pairwise independence suffices for the variance of the average. The relative tail estimate needs a positive trace and tolerance. |
| 49.30 | `trRowsScaled` | Inline only | Each row is scaled before squaring. A positive row count turns the resulting energy into the arithmetic average. |
| 49.31 | `trRowsBudget` | Inline only | The sufficient row budget uses positive tolerance and risk. The strict tail event is contained in the weak one. |
| 50.1 | `trTailBound` | Inline only | Exact for natural-valued units. The induction first bounds the weighted square sum by the trace budget times the sum of tail values, then invokes the sum bound. See 50.7 and 50.8 for the ordered real eigenvalue estimate. |
| 50.2 | `trHutch` | Inline only | Exact for the denominator comparison and integer product count. See 50.11–50.15 for the risk transfer with explicit moment and pilot hypotheses. The conditional pilot step in 50.23 still has to be realized for the stated joint Gaussian law. |
| 50.3 | `trBreakEven` | Inline only | Completed by 50.5. Positive integer equivalence and both boundary comparisons. |
| 50.4 | `trBalance` | Inline only | Completed by 50.6. Signed square gap, feasibility, positivity, maximum and uniqueness over counts. |
| 50.5 | `trCrossover` | Inline only | Positive integer equivalence and both boundary comparisons. |
| 50.6 | `trOptimalSplit` | Inline only | Signed square gap, feasibility, positivity, maximum and uniqueness over counts. |
| 50.7 | `trSortedCap` | Inline only | Tail indices are zero based. Includes k at or beyond the dimension and repeated or zero values. |
| 50.8 | `trSpectralRemainder` | Inline only | Real eigenvalues in decreasing order, with the original trace recovered by reindexing. No full rank assumption. |
| 50.9 | `trNoScale` | Inline only | The zero trace equivalence uses positive semidefiniteness. Nonzero indefinite matrices can have trace zero. |
| 50.10 | `trCoordinatesExact` | Inline only | Identity compression gives the sum of pairings. Counts the column labels in the oracle model of 49.9. |
| 50.11 | `trOneResidual` | Inline only | The conditional variance bound is a hypothesis on a joint probability space. 49.22 concerns a fixed basis. |
| 50.12 | `trTwoFactors` | Inline only | Transfers the expected pilot energy bound to a variance bound assuming the conditional hypotheses of 50.11. |
| 50.13 | `trReciprocal` | Inline only | Rounding a positive accuracy to a reciprocal. Both a non-strict lower bound and strict upper bound are retained. |
| 50.14 | `trOneNinth` | Inline only | Chebyshev for the weak failure event. The variance hypothesis is explicit and the mean must be positive. |
| 50.15 | `trIndependentPilots` | Inline only | Independent measurable real outputs imply independent failures. Unlike 50.14 the median event has strict inequality. |
| 50.16 | `trRoundedExample` | Inline only | Exact ceiling and budget for 3/40. Minimal r for this upper bound only. No optimality claim over all algorithms. |
| 50.17 | `trCubicGain` | Inline only | Finite nonnegative lengths. Cauchy–Schwarz in square-root weights includes zero residual without a division. |
| 50.18 | `trPilotTrial` | Inline only | Real inner product geometry for any contractive linear map annihilating the proposed column. |
| 50.19 | `trColumnGain` | Inline only | Two specified integrable mixed products. Identifying their means under Gaussian sampling remains a separate obligation. |
| 50.20 | `trWholeGain` | Inline only | Sums branchwise bounds on the expected squared lengths. No independence of different columns in the response is used. |
| 50.21 | `trGainStep` | Inline only | The reciprocal comparison uses the tangent bound and r at least two. No inversion of the running energy. |
| 50.22 | `trGainAverage` | Inline only | Uses a conditional inequality, square integrability and nonnegative variance to remove the conditioning. |
| 50.23 | `trPilotSchedule` | Inline only | Conditional recurrence implies a trace-based estimate at the chosen width. The measurable energy process for the actual Gaussian pilot and the sharper estimate in 33 are separate. |
| 50.24 | `trGaussianL2` | Inline only | Symmetry gives square integrability of the quadratic reading, including the zero matrix. |
| 50.25 | `trGaussianPair` | Inline only | Both readings use the same Gaussian draw. The cross term is twice the entrywise inner product. |
| 50.26 | `trPilotDot` | Inline only | A real scalar quadratic reading is unchanged by transposing the matrix. |
| 50.27 | `trPilotMean` | Inline only | Symmetrization preserves both the reading and the trace. The conclusion needs no symmetry. |
| 50.28 | `trPilotCoordinate` | Inline only | Separate the coordinate reading from the product with the entire quadratic form. Integrability is established in both cases. |
| 50.29 | `trPilotMoments` | Inline only | Use the Gram matrix of the residual family. The direction is formed from the same Gaussian coefficients as the coordinate tests. |
| 50.30 | `trRejectRange` | Inline only | At a zero direction, removal acts as the identity. The perpendicular space then includes all vectors. |
| 50.31 | `trRejectLength` | Inline only | The energy removed from a column is a squared norm. Hence every individual column contracts. |
| 50.32 | `trRejectMeasurable` | Inline only | The zero branch is measurable. A fixed starting column supplies a uniform bound for the squared output length. |
| 50.33 | `trOneGaussianStep` | Inline only | The length budget is positive. Average the energy gain over one draw while retaining the length bound pointwise. |
| 50.34 | `trFuelBound` | Inline only | The square of the length budget bounds the energy almost surely. This gives a second moment under any probability law with that budget. |
| 50.35 | `trPairMeasurable` | Inline only | The new family depends on both the state and the draw. The finite family of coordinate updates is jointly measurable. |
| 50.36 | `trAdvanceGain` | Inline only | Use a product law for the fresh draw. Integrating the quadratic gain uses the second moment bound from 50.34. |
| 50.37 | `trEvolutionBound` | Inline only | The initial family is deterministic. Iteration preserves the budget and gives a mean bound at every natural time. |
| 50.38 | `trEvolutionWidth` | Inline only | Substitute the odd width in the time estimate. The comparison also holds for a single draw. |
| 50.39 | `trBasisEnergy` | Inline only | Apply Parseval to each row. This is a Frobenius identity for arbitrary rectangular input. |
| 50.40 | `trEigenStart` | Inline only | Positive semidefiniteness turns lengths in the eigenbasis into eigenvalues. The estimate from 50.37 uses strictly positive trace. |
| 50.41 | `trResidualBasis` | Inline only | Output contraction preserves a trace budget on the columns in the eigenbasis. The energy counts the one-sided residual. |
| 50.42 | `trInsertDirection` | Inline only | Adjoining a vector only removes its component orthogonal to the old span. A dependent vector leaves the span unchanged. |
| 50.43 | `trFreshLinear` | Inline only | Linearity interchanges one weighted sum and the fixed output map. This allows projection before drawing a new direction. |
| 50.44 | `trBlockLast` | Inline only | The order of the columns may end with any prescribed label. The zero-column case initializes the recursion. |
| 50.45 | `trBlockLaw` | Inline only | The law of the block matches the sequential construction. Measurability includes linearly dependent blocks. |
| 50.46 | `trRotateBlock` | Inline only | Coordinate changes preserve products when the source family is transformed along with the inputs. |
| 50.47 | `trRotateLaw` | Inline only | Apply the fixed orthogonal change to each independent Gaussian draw. This identifies the law computed with an eigenbasis. |
| 50.48 | `trActualPilot` | Inline only | The pilot uses the actual span of the observed products. The trace bound includes a zero matrix and any nonnegative target k. |
| 50.49 | `trFrame` | Inline only | Any orthonormal basis of the fixed subspace represents its projector. Empty and full frames are allowed. |
| 50.50 | `trDEntries` | Inline only | Test the complementary projector on coordinate columns. This avoids a measurable selection of an orthonormal basis. |
| 50.51 | `trFreeze` | Inline only | For a fixed pilot and positive probe count, the fresh sign mean is correct. Its error bound uses the one-sided residual. |
| 50.52 | `trReportMeasurable` | Inline only | Entrywise measurability and finite matrix operations give a joint real-valued report. |
| 50.53 | `trProductRisk` | Inline only | The common conditional mean and the integrable error envelope imply a square moment under the product law. |
| 50.54 | `trCompleteRisk` | Inline only | The pilot and sign block are independent. The resulting bound is unconditional and allows zero trace. |
| 50.55 | `trZeroReport` | Inline only | For a positive semidefinite matrix, zero trace forces every output to vanish, including on null sets. |
| 50.56 | `trActualNinth` | Inline only | Positive trace and accuracy make the failure threshold positive. The single-run event includes equality. |
| 50.57 | `trActualMedian` | Inline only | Resample both blocks independently. Compare the unique odd median with the target using the strict failure event. |
| 50.58 | `trTranscriptLaw` | Inline only | An exact matrix-vector oracle suffices. The exact count uses the observed dimension, so deficient blocks can cost less. |
| 50.59 | `trTranscriptBudget` | Inline only | The worst-case cost of each run is 30u+2. Counting all independent runs adds no query for sorting. |
| 50.60 | `trRangeIdentity` | Inline only | The pointwise distance identity also holds for a zero or dependent sample. Summing in an arbitrary orthonormal basis gives the energy. |
| 50.61 | `trLastLabels` | Inline only | A finite relabelling converts the zero-based filtered tail into a sum on the trailing labels. |
| 50.62 | `trTailPilot` | Inline only | Apply 33.36 to an eigenbasis. A positive leading width at most the dimension and p greater than one give the spectral estimate. |
| 50.63 | `trTwiceTail` | Inline only | Use the smaller of k and the dimension. The zero-width comparison uses the entire energy. The bound also covers empty tails and the empty matrix. |
| 51.1 | `trSymmetry` | Inline only | Exact for the pair and cleared denominators. The full finite/probability symmetrization needs the general variance identity and measurable leave-one-out construction. |
| 51.2 | `trPaired` | Inline only | Exact for the two values encoded by trLeave. The preceding geometric argument still needs to connect the parallel/perpendicular sign probes to those values and check their equal probabilities. |
| 51.3 | `trShare` | Inline only | Exact for the accounting inequality conditional on r ≤ m. The claims about reconstructing a leave-one-out projector and the corresponding readings from stored products are separate. |
| 51.4 | `trRankLoss` | Inline only | See 51.5. Dimension of the actual image span for each indexed deletion in the real plane. |
| 51.5 | `trDeletedRanks` | Inline only | Dimension of the actual image span for each indexed deletion in the real plane. |
| 51.6 | `trLeaveScatter` | Inline only | The difference between average squared error and squared error of the average is empirical spread for each observation. |
| 51.7 | `trLeaveRisk` | Inline only | The integrated identity requires measurable readings and integrable squared errors. The splits may share data. |
| 51.8 | `trLeaveCommon` | Inline only | The common diagonal and off-diagonal raw error moments determine the square of the average in expectation. Centering is needed for covariances. |
| 51.9 | `trLeaveEndpoints` | Inline only | The cross-moment bounds apply with at least two readings. The equality tests use the sum and the pairwise differences. |
| 51.10 | `trPlaneProjection` | Inline only | Sign coordinates in the plane give the symmetric squared projection formula under exchange of pilot and omitted vector. |
| 51.11 | `trPlaneAll` | Inline only | The enumeration uses all sixteen ordered sign pairs. Both readings agree, so averaging need not reduce variance. |
| 52.1 | `trOuterEntry` | Inline only | Completed by 52.5. Full outer product at arbitrary indices with division restricted to nonzero core. |
| 52.2 | `trCoreFailure` | Inline only | Completed by 52.6. Exact product-space probability and entrywise zero approximation with scalar pseudoinverse. |
| 52.3 | `trRegimes` | Inline only | Exact for nonnegative integer u and v. The exposition's asymptotic scaling with real parameters is a separate comparison. |
| 52.4 | `trQueryScales` | Inline only | Exact for the integer arithmetic. The qualitative statement about run time is an interpretation of the asymptotic estimate, with no runtime comparison claimed. |
| 52.5 | `trCrossedMatrix` | Inline only | Full outer product at arbitrary indices with division restricted to nonzero core. |
| 52.6 | `trCoreLaw` | Inline only | Exact product-space probability and entrywise zero approximation with scalar pseudoinverse. |
| 53.1 | `trEqualMass` | Inline only | See 53.5. Real diagonal action, inner product and invariance under equal squared length on the repeated eigenspace. |
| 53.2 | `trBiased` | Inline only | See 53.6. Explicit eight-outcome law with the same axis weights as the earlier twelve axis tickets, paired signs, both coordinate means, all second moments and normalized reading. |
| 53.3 | `trTwoNodes` | Inline only | Exact over the integer domain. Uses the total to factor the first-moment difference, and the nonzero node difference forces equality of the weights. |
| 53.4 | `trMomentTrap` | Inline only | See 53.7. Normalized two-point functionals for arbitrary real t, affine exactness and a quantified impossibility for quadratic exactness. |
| 53.5 | `trMomentReal` | Inline only | Real diagonal action, inner product and invariance under equal squared length on the repeated eigenspace. |
| 53.6 | `trAxisIsotropy` | Inline only | Explicit eight-outcome law with the same axis weights as the earlier twelve axis tickets, paired signs, both coordinate means, all second moments and normalized reading. |
| 53.7 | `trOneNodeObstruction` | Inline only | Normalized two-point functionals for arbitrary real t, affine exactness and a quantified impossibility for quadratic exactness. |
| 54.1 | `trSplitIndex` | Inline only | Exact. The degree and upper bounds are natural numbers, and the stated split is verified. The vector recurrence and the last odd degree of Lanczos exactness are separate. |
| 54.2 | `trTwoErrors` | Inline only | Exact in the cleared integer model. The prose allows general real approximations. State the ordered-real triangle comparison where it is used for the two probability integrals. |
| 54.3 | `trOneStep` | Inline only | Completed by 54.5. Real spectral mean, square, one-node value, variance, and residual norm squared. |
| 54.4 | `trBadRule` | Inline only | Completed by 54.6. Positivity for all nonnegative functions, mass one, node membership and unequal first moments. |
| 54.5 | `trResidual` | Inline only | Real spectral mean, square, one-node value, variance, and residual norm squared. |
| 54.6 | `trFalsePositive` | Inline only | Positivity for all nonnegative functions, mass one, node membership and unequal first moments. |
| 55.1 | `trPolyTest` | Inline only | Completed by 55.5. Both directions of the real inequality with positivity, cancellation and natural subtraction. |
| 55.2 | `trLogEight` | Inline only | Completed by 55.6. Real scalar tail and two-sided dimension factor. |
| 55.3 | `trCombine` | Inline only | Exact in the integer error units. The log-determinant application also needs the real-valued triangle inequality instantiated with the conditional sample quantities. |
| 55.4 | `trLogBias` | Inline only | Completed by 55.7. Logarithm of the reciprocal, both squared weights, quotient and strict sign of the estimate. |
| 55.5 | `trBoundIff` | Inline only | Both directions of the real inequality with positivity, cancellation and natural subtraction. |
| 55.6 | `trEightAllowance` | Inline only | Real scalar tail and two-sided dimension factor. |
| 55.7 | `trSignedLog` | Inline only | Logarithm of the reciprocal, both squared weights, quotient and strict sign of the estimate. |
| 56.1 | `trCongruence` | Inline only | Exact in the integer case, with an elementary commutative-ring generalization needed for the real matrix statement as read in context. It does not establish the preceding arbitrary-dimensional scalar log-det identity. |
| 56.2 | `trNoCommute` | Inline only | See 56.5. Both products, determinant ratio, whitener, nonzero row and proportionality certificate, trace and shifted determinant. |
| 56.3 | `trMixedNorm` | Inline only | Exact over the finite list of nonnegative integer units. The surrounding eigenvalue application uses a corresponding real-valued inequality and real spectral/trace bounds. |
| 56.4 | `trSummaries` | Inline only | Exact for the two lists, their common bound and the sharp comparison for the second list. |
| 56.5 | `trFullCongruence` | Inline only | Both products, determinant ratio, whitener, nonzero row and proportionality certificate, trace and shifted determinant. |
| 57.1 | `trMore` | Inline only | Exact for monotonicity of the integer certificate. The probabilistic connection is still a separate obligation, requiring independent mean estimates on the fixed-pilot law. |
| 57.2 | `trOneOrTwo` | Inline only | The three integer checks at forty and forty-one are correct. To certify the largest integer V and the minimum probe count, make monotonicity in V and the positive probe requirement explicit. |
| 57.3 | `trBuy` | Inline only | Exact for the stated natural-number count and the enlarged/saved allocation. |
| 57.4 | `trTwoPilots` | Inline only | Exact for integer extra overhead units. The two budget totals and tie threshold are the underlying arithmetic. |
| 58.1 | `trCensus` | Inline only | Correct cleared mean and variance calculations. The fourfold multiplicities, actual matrix entries, and equation with the off-diagonal formula still need a common model and the general variance result. |
| 58.2 | `trPointwise` | Inline only | Exact for the cleared integer identity conditional on the squared inner product s. Prove that the leading-direction deflation produces the second displayed reading in the actual matrix model. |
| 58.3 | `trAxis` | Inline only | See 58.5. Explicit quadratic contributions and uniform pair averages for both variance calculations. |
| 58.4 | `trDiagonalCheck` | Inline only | See 58.6. Every real sign vector, both coordinate masses and normalized centered second moment. |
| 58.5 | `trAxisLaw` | Inline only | Explicit quadratic contributions and uniform pair averages for both variance calculations. |
| 58.6 | `trDiagonalLaw` | Inline only | Every real sign vector, both coordinate masses and normalized centered second moment. |
| 58.7 | `trSameLength` | Inline only | Equal lengths give an orthogonal reflection exchanging the update directions. Gaussian invariance yields equality of the image laws. |
| 58.8 | `trAlignedExperiment` | Inline only | Both update directions have squared length fourteen. Every aligned sign reading is eighteen, and the original all-positive reading is forty. |
| 58.9 | `trFortyContrast` | Inline only | Each string has mass one sixteenth. One witness suffices to separate the two probabilities without assuming the complete census. |
| 59.1 | `trCorrect` | Inline only | Exact cleared pointwise identity for integers, including exact cancellation at one. The prose states a real-control interpretation. Port the algebra over the ordered-real model and show that the control is the squared projection with expectation fourteen. |
| 59.2 | `trFitted` | Inline only | See 59.5. Fitted and independent probability spaces, exact masses and both expected values, including conditional cancellation for any fixed coefficient. |
| 59.3 | `trComplete` | Inline only | Exact for the cleared integer binomial identity. To support the minimization above it, prove the real identity, positivity of the scaling factor, and attainment at c/v after establishing the variance expansion. |
| 59.4 | `trConstant` | Inline only | See 59.6. Almost-everywhere invariance, integrability, covariance and variance in one probability space. |
| 59.5 | `trFitLaw` | Inline only | Fitted and independent probability spaces, exact masses and both expected values, including conditional cancellation for any fixed coefficient. |
| 59.6 | `trConstantControl` | Inline only | Almost-everywhere invariance, integrability, covariance and variance in one probability space. |
| 60.1 | `trOrdering` | Inline only | Exact for the available integer menu and its cleared risk inequalities. The law of the sample-mean variance and the translation to the real risks are separate dependencies. |
| 60.2 | `trLate` | Inline only | Exact for the cleared predicate, including both availability constraints. A real risk statement follows once division by the positive sample counts is connected to the predicate. |
| 60.3 | `trAllocation` | Inline only | Completed by 60.5. Fixed expected cost, real risk gap, unique optimum and values at the two feasible allocations. |
| 60.4 | `trHardCap` | Inline only | Completed by 60.6. Equal-probability means and both maxima checked. |
| 60.5 | `trRealAllocation` | Inline only | Fixed expected cost, real risk gap, unique optimum and values at the two feasible allocations. |
| 60.6 | `trCaps` | Inline only | Equal-probability means and both maxima checked. |
