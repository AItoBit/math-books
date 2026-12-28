# Stochastic Processes · Review of the 39-page edition

The test for this edition is whether a reader can explain why a probability model leads to the expression that Lean checks. Three revisions have the greatest impact. Complete the inventory transition rule on pp. 15–16, distinguish the two renewal denominators on p. 13, and connect the independent trials on p. 35 to the product on p. 36. These gaps are visible even when the displayed algebra is correct.

The page numbers refer to the [original PDF](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%204/Semester%202/StochasticProcesses.pdf). The [companion manuscript](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/MathBooks/StochasticProcesses.lean) supplies the declarations in namespace `MathBooks.StochasticProcesses`. This review compares the printed claims, proof steps and source statements. Proposed additions below are editorial recommendations. A separate Lean run is needed to certify any implementation.

## Opening pages

### Page 1 · Reading a counting path

- **Add** the two values N(2) = 2 and N(6) = 5 to the graph, with a guide at each time. A student should be able to recover the displayed difference of three from the points alone.
- **Change** the question below the title into a prediction task. Ask whether this one path determines the waiting time to the next jump. Return to the question when the Poisson assumptions appear on p. 7.
- **Remove** the repetition of the interval endpoints in the caption. Write “Count arrivals in (2, 6]. A filled point gives the value at a jump.”

### Page 2 · Two ways through the course

- **Add** a notation key for Ω, μ, Xₙ(ω), E[X], the indicator of an event and “almost surely.” Give one outcome and its path in the ticket-counter example.
- **Change** the reading routes into prerequisite links. Chapter 10 uses the mass formula from Chapter 2. Chapter 7 uses the strong law from Chapter 1. Chapter 9 returns to the tail integral on p. 4.
- **Remove** the single dense paragraph of conventions. Introduce the σ-algebra with a finite partition, then explain which events the observer can distinguish.

## 1. Conditioning, tails and moments

### Page 3 · Conditioning on an event

- **Add** a four-outcome example with equally likely outcomes, A = {1, 2} and B = {2, 3, 4}. Then P(A | B) = 1/3 and P(B | A) = 1/2. Show that both weighted products equal 1/4.
- **Change** the union-bound proof to name the piece Dₙ obtained by removing every earlier Aᵢ with i < n from Aₙ. Explain why `boole` accepts arbitrary sets, while `total_probability` needs measurable B.
- **Remove** the reference to the strong law from this page’s footer. Put the zero-measure convention for null B beside the Bayes exercise and distinguish it from conditioning on a positive-probability event.

### Page 4 · From a tail to a mean

- **Add** a picture of the tail of a variable taking 0 and 2 with probability 1/2 each. Its height is 1/2 on [0, 2), giving area one. Relate the open integration domain in `mean_from_tail` to the zero area of a single endpoint.
- **Change** the exponential example to specify a positive rate and nonnegative times for a proper waiting-time law. The identity `exponential_memoryless` holds for all real arguments. In `neg_log_le_iff`, identify the extra condition u ≤ 1 needed to obtain a nonnegative waiting time.
- **Remove** the isolated variance workshop prompt from the foot of the page and place it with its hint on p. 5. Keep the two lines of the square completion beside `bounded_variance_from_moments`.

### Page 5 · Sharpness, roots and boundary data

- **Add** the equality case for `bounded_variance`. For a > 0 give mass 1/2 to each of 0 and a, obtaining E[X²] = a²/2 and E[X]² = a²/4. The Lean proof assumes both integrability conditions explicitly.
- **Change** the first-step exercise to ask why a root may fail to identify a hitting probability. For p = 1/3 both 1 and 1/2 satisfy the equation. For p = 1/2 they coincide. The omitted p = 1 case directly gives a = 1.
- **Remove** any implication that `fair_ruin_time_recurrence` identifies an expected duration by itself. Supply the endpoint values at 0 and k, the discrete interior 1 ≤ x < k, and a uniqueness argument by taking first differences. Move the strong-law statement with its proof.

### Page 6 · The strong law

- **Add** the summability calculation. For nonnegative X, the sum of P(X > i) over integers i ≥ 1 is at most E[X]. For x ≥ 1, summing x²/i² over integers i ≥ x gives at most 2x by an integral comparison. For 0 ≤ x < 1 use x² ≤ x and the same bound on the reciprocal-square sum.
- **Change** the paragraph into steps. Use truncations at positive indices, pairwise independence to add variances, Chebyshev’s inequality along geometric subsequences, and the first Borel–Cantelli lemma. Explain why monotonicity of the **uncentered** truncated sums permits interpolation. Treat both signs separately.
- **Remove** the impression that the short call to `strong_law_ae_real` supplies these pedagogical steps. Label it as the imported result used by `strong_law`. Explain that `Finset.range n` starts at zero and the limit ignores the n = 0 average.

## 2. Poisson arrivals and splitting

### Page 7 · Rate and expected count

- **Add** a units check. A rate λ of two per hour over half an hour gives parameter r = 1 and zero-count probability exp(−1). Explain the atom at zero when r = 0.
- **Change** the notation so `poissonPMFReal` takes an expected count r and the two-interval exercise uses a rate λ. Display the normalization calculation exp(−r) ∑ rⁿ/n! = 1 beside `poisson_normalized`.
- **Remove** the footer’s forward reference to a superposition theorem “above.” Here `poisson_mass_eq` identifies a singleton mass. A process also requires consistent increments over different time intervals.

### Page 8 · A survival ratio and a convolution

- **Add** the event identity {T > s + t} ⊆ {T > s} for t ≥ 0. For a first arrival T, explain why {T > u} equals {N(u) = 0}. This gives the probabilistic step before `interarrival_survival_ratio`.
- **Change** the product calculation to work n = 2 explicitly. The splits (0, 2), (1, 1) and (2, 0) produce b², 2ab and a² after taking out exp(−a−b)/2. Explain why k ≤ n makes natural subtraction safe in `poisson_product`.
- **Remove** the second stand-alone derivation of the same exponential cancellation seen on p. 4. Use the space for the conditional-event argument and keep the convolution statement with its proof.

### Page 9 · Splitting conditional on a total

- **Add** the missing event calculation. If X and Y are independent Poisson counts with respective parameters a and b, then {X = k, X + Y = n} = {X = k, Y = n − k} for k ≤ n. Independence gives the numerator. The convolution gives the denominator, strictly positive when a + b > 0.
- **Change** “two independent counters” to “two independent Poisson counts.” For a = 1, b = 2, n = 3 and k = 1 the conditional probability is 4/9. If k > n it is zero, a case outside `poisson_conditioned_count`.
- **Remove** the inference that the quotient alone formalizes conditional probability. The theorem reduces a ratio of masses. For a = b = 0 the only possible total is zero and must be discussed separately.

### Page 10 · From masses to laws

- **Add** the checks z = 0 and z = 1 in `poisson_pgf`. They recover the zero atom and normalization respectively. Explain why the constant term survives at z = 0.
- **Change** the superposition proof to exhibit the disjoint union of events {X = k, Y = n − k} for k from 0 to n. State why equality on all natural-number atoms determines the measure. `independent_counts` takes the two laws and independence as hypotheses and invokes a library theorem.
- **Remove** ambiguous use of “rates” when only one pair of random variables is present. Use “mean parameters” unless the proof also treats increments over intervals.

## 3. Renewals viewed through their epochs

### Page 11 · Which epoch counts?

- **Add** a timeline with successive durations 2, 0, 3. The epochs start 0, 2, 2, 5. At time 2 the count is 2 even though two epochs coincide.
- **Change** the existence argument to take the least index j with Sⱼ > t. Since S₀ ≤ t, this index is positive and N = j − 1 works. Explain how `epoch_monotone` gives uniqueness.
- **Remove** vague references to “the last epoch” where the index matters. If every duration is zero, no finite N brackets t ≥ 0. The next theorem assumes a bracket has been found.

### Page 12 · What exactly is being summed?

- **Add** the counting convention for `defective_renewal_tail_mean`. If K counts continuations before failure, then P(K ≥ n) = pⁿ and E[K] = p/(1−p). Starting the series at zero counts the initial trial and gives E[K + 1] = 1/(1−p).
- **Change** the uniform-duration example to show the triangle of area t²/2 for two independent uniform durations when 0 ≤ t ≤ 1. At t = 2 the proposed area would be 2, impossible for a probability. The series identity `uniform_renewal_sum` itself holds for all real t.
- **Remove** the abrupt switch from these distributions to an unspecified “ratio.” Define both averages on p. 13 with their units and state which elapsed time is used.

### Page 13 · Completed cycles and calendar time

- **Add** the two denominators side by side. With cumulative reward Aₙ and epoch Sₙ, let Rₙ = Aₙ/n and Tₙ = Sₙ/n. Then Rₙ/Tₙ = Aₙ/Sₙ for positive n and Sₙ. The calendar-time expression is Aₙ/t = Rₙ(n/t) for n = N(t) > 0 and t > 0.
- **Change** the solution to display Sₙ/n ≤ t/n < [Sₙ₊₁/(n + 1)](1 + 1/n). The bracket and N(t) → ∞ justify the squeeze. The limit m > 0 permits reciprocation. Combining this with Rₙ → r gives the rate r/m for completed rewards per unit of calendar time.
- **Remove** any suggestion that `renewal_reward_ratio` alone proves the calendar-time limit. That theorem assumes arbitrary convergent sequences with m ≠ 0. `renewal_rate_from_epoch_limit` supplies the count rate. Inclusion of unfinished rewards needs a separate negligible-remainder argument.

## 4. Finite Markov chains and inventory

### Page 14 · Why multiply transition matrices?

- **Add** a diagram with rows (3/4, 1/4) and (1/2, 1/2). Starting from state 0, the two routes to state 1 in two steps give (3/4)(1/4) + (1/4)(1/2) = 5/16.
- **Change** the definition to make time homogeneity explicit. For histories of positive probability ending at i, the conditional probability of j on the next step is Pᵢⱼ, independent of the earlier history and time. Then prove row normalization by summing first over the destination.
- **Remove** the isolated colon wrapping below the header of `stochastic_mul`. Break the signature before its hypotheses. Place the base case of `stochastic_pow` beside the explanation that P⁰ represents no move.

### Page 15 · Stationarity and stock levels

- **Add** a check on the preceding matrix. The weights (2/3, 1/3) give flows (2/3)(1/4) = (1/3)(1/2). Show their sum is one and both are nonnegative before calling them a distribution.
- **Change** the proof of `chapman_kolmogorov` to distinguish the matrix identity, valid for any real square matrix, from the Markov argument that identifies its entries with transition probabilities. State that `detailed_balance_stationary` uses row sums and also allows signed weights.
- **Remove** the change of meaning of S from state type to stock target without warning. Use B for the target in the running example. Give 0 ≤ s ≤ B, 0 ≤ x ≤ B, and specify that x = s causes no reorder.

### Page 16 · Completing the transition rule

- **Add** the missing case j > b, with b the supply after reordering. Since max(0, b − d) ≤ b, the transition mass is zero. For finite demand support D and nonnegative weights summing to one, each d contributes to exactly one state in 0,…,b. Summing those masses gives one.
- **Change** the worked solution to include a row. At b = 2 with equally likely demands 0, 1, 2, 3, the row on 0, 1, 2 is (1/2, 1/4, 1/4). Point to `inventory_transition_zero` for the tail and `inventory_transition_positive` for 0 < j ≤ b.
- **Remove** any attempt to use the positive-state formula without its upper bound. In natural numbers b − j becomes zero for j > b, which would incorrectly assign the mass of zero demand to an impossible state.

## 5. Continuous time and uniformization

### Page 17 · From jump rates to clock ticks

- **Add** a generator with rows (−2, 2) and (1, −1). Clock rate ν = 2 gives rows (0, 1) and (1/2, 1/2). At ν = 1 the first diagonal would be −1. This demonstrates the purpose of the rate bound.
- **Change** the clock description to specify a Poisson clock independent of the embedded chain. Explain how conditioning on the number of ticks gives a mixture of matrix powers with weights exp(−νt)(νt)ⁿ/n!. Label that construction separately from `uniformized_stochastic`, which verifies the single-tick matrix.
- **Remove** the repeated definition of stochasticity from the exposition by pointing back to `RowStochastic`. Retain both inequalities and row sums in the actual proof.

### Page 18 · Balance equations

- **Add** the component calculation (πP)ⱼ = πⱼ + (πQ)ⱼ/ν. For the preceding generator solve 2π₀ = π₁, giving the normalized vector (1/3, 2/3). Verify it on the clock matrix.
- **Change** the wording of `uniformized_balance_iff` to note that the displayed equivalence holds for each j and any nonzero ν. The clock interpretation additionally needs the positive rate bound from p. 17.
- **Remove** the implicit jump from a product of ratios to a probability distribution. In `birth_death_balance` only the last divisor must be nonzero for cancellation. To interpret all ratios, impose positive death rates on the traversed edges and check the sum of weights before normalizing.

### Page 19 · Three levels and one return bound

- **Add** a labeled 0 ↔ 1 ↔ 2 diagram with forward rate ρ and backward rate 1. For ρ = 2 the weights normalize to (1/7, 2/7, 4/7). At ρ = 0 all mass lies at 0. Both satisfy `capacity_two_balance`.
- **Change** the return argument to display the retained k = i term in the composition sum. `return_supermultiplicative` needs only entrywise nonnegativity and the stated composition law. Row sums are needed to call the entries probabilities.
- **Remove** the unexplained detour through `stationary_conditional_mass` by applying it to levels {1, 2} in the ρ = 2 example. The conditional mass at 2 is 2/3. At ρ = 0 the conditioning event is null. The finite sum identity alone does not establish a stationary law for a modified chain.

## 6. Martingales and bounded stopping

### Page 20 · What the observer knows

- **Add** a two-toss tree with the information after each toss. Write E[Xₙ₊₁ | 𝓕ₙ] = Xₙ almost surely and show the two continuation values averaging to the current value for a fair walk. Derive the tower step from equality of integrals on each earlier event.
- **Change** the stopping proof to display Xσ − Xτ as the sum over 0 ≤ k < N of the increment Xₖ₊₁ − Xₖ multiplied by the indicator of {τ ≤ k < σ}. Both events defining this indicator belong to 𝓕ₖ. This explains why each term has mean zero.
- **Remove** the overlap between the definition of a stopping time and the sampling theorem. Give the definition first, then specify the pointwise bound τ ≤ σ ≤ N. Check the copyable text for 𝓕, which can be extracted from the PDF as the wrong character.

### Page 21 · Which convergence follows?

- **Add** the example Xₙ = 2ⁿ if the first n fair tosses are all heads, and zero otherwise. The next conditional mean equals Xₙ, E|Xₙ| = 1 and Xₙ → 0 almost surely. The means do not tend to the mean of the limit.
- **Change** the upcrossing argument to define a completed upcrossing and show why unequal lower and upper limits straddle a rational interval. Fatou’s lemma then rules out infinite absolute limits. `submartingale_convergence` concludes almost-sure convergence, with a uniform L¹ bound in its hypotheses.
- **Remove** any ambiguity between that theorem and convergence in L¹. Introduce `variance_increment_sum` as a telescoping lemma. Orthogonality or a variance recursion for a stochastic model must be supplied separately.

### Page 22 · What the algebra proves

- **Add** the probabilistic premises for the branching example. For an adapted integrable population Z with E[Zₙ₊₁ | 𝓕ₙ] = mZₙ and m > 0, pull out the deterministic factor m⁻⁽ⁿ⁺¹⁾ and use `branching_normalized_step`. The one-step martingale test then applies.
- **Change** the walk workshop to require p, q > 0 and p + q = 1 for the model. `random_walk_exponential_step` uses nonzero real factors, which permit negative positions in the integer powers. Let p = q = 1/2 to check the constant solution.
- **Remove** any suggestion that `azuma_exponent` proves a concentration inequality. It evaluates a scalar substitution for V ≠ 0. For V > 0, completing the square gives V(θ−a/V)²/2 − a²/(2V), with a ≥ 0 needed when θ is restricted to nonnegative values.

## 7. Walks, drift and a reflected queue

### Page 23 · Endpoints and paths

- **Add** a two-step comparison. The orders (−2, 3) and (3, −2) both end at 1 but have running minima −2 and 0. The workloads at step two are therefore 3 and 1. Use this as the question that drives the next two pages.
- **Change** the reversal proof to say explicitly why 0 ≤ j < n makes n − 1 − j a valid index and applying the map twice returns j. Keep the empty range case of `reverse_increment_sum`.
- **Remove** the overlap between this definition of partial sums and `epoch` on p. 11. Explain the new feature in one sentence. Increments may now be negative, so the endpoint can fall below its previous minimum.

### Page 24 · Drift and clipping

- **Add** the intermediate bound Sₙ ≥ nm/2 for all sufficiently large n on each path where the strong law holds, with m > 0 the common mean. The point at which the inequality begins can depend on the outcome.
- **Change** the reservoir example to fix the update order. For x = 4, y = 3, C = 5 and a = 2, capping before release yields 3, whereas releasing before capping would give 5. `dam_reflecting_update` moves the release into **both** arguments of the minimum.
- **Remove** the visual separation of the definitions `runningMin` and `delay`. Lay them alongside the first two updates of the running example. Show explicitly that the initial zero participates in the minimum.

### Page 25 · Reflection and the exponential root

- **Add** the third step −3 to the path (−2, 3). The new endpoint is −2, tying the old minimum. Both the recursion and the reflection formula give workload zero. The tie shows why weak inequalities suffice.
- **Change** the induction to name the provisional value Sₙ₊₁ − Mₙ and write max(0, Sₙ₊₁ − Mₙ) = Sₙ₊₁ − min(Mₙ, Sₙ₊₁). The equality is pathwise for all real increments in `lindley_reflected_walk`.
- **Remove** the abrupt reference to an adjustment root. Explain that if E[exp(θX)] = 1 and X is integrable with negative mean, Jensen gives the premise exp(θE[X]) ≤ 1 of `adjustment_root_positive`. Existence of a nonzero root remains a separate question.

## 8. Brownian scaling and bridges

### Page 26 · A density and a marginal law

- **Add** the density at positive time t in the form exp(−(y−x)²/(2t))/√(2πt). Under u = (y−x)/√t the factor √t in dy cancels. At t = 0 the law is the point mass at x.
- **Change** the covariance motivation to write Bₜ = Bₛ + (Bₜ − Bₛ) for 0 ≤ s ≤ t. The cross term vanishes by independence and centering. Identify continuous paths as an almost-sure assumption.
- **Remove** the implication that scaling a single Gaussian constructs a new Brownian path. `scaled_marginal` compares measures at one time, including t = 0. Move the time-inversion exercise alongside its hint on p. 27.

### Page 27 · Time inversion

- **Add** the check s = 1/2, t = 2. The smaller reciprocal is 1/2 and the product st is 1, giving min(s,t) = 1/2. Ask why t = 0 requires a separate definition of the transformed process.
- **Change** the order of presentation to distinguish `inverted_marginal`, which transforms a Gaussian measure, from `time_inversion_covariance`, which simplifies a scalar kernel at two positive times. `scaling_covariance` allows nonzero real scale because only its square appears.
- **Remove** the split between the Brownian bridge example here and the formula on p. 28. Introduce the bridge βₜ = Bₜ − tB₁ at the start of that calculation.

### Page 28 · Recovering a covariance kernel

- **Add** the diagonal check Var(βₜ) = t(1−t) on [0,1]. It is zero at both endpoints and reaches 1/4 at t = 1/2. The Lean formula `bridge_covariance` simplifies an expression with only the upper bounds s,t ≤ 1. The probability model also needs nonnegative times.
- **Change** the time-change solution to display the cancellation in the ordered case. For 0 ≤ s ≤ t the transformed difference equals s/((s + 1)(t + 1)) before scaling. State that `bridge_to_motion_covariance` establishes this kernel identity.
- **Remove** the dense transition directly into `ou_covariance`. Move the lag-dependent example to the next page, where it can be interpreted without a page break after its code.

### Page 29 · An almost empty page

- **Add** a worked comparison of Bₜ and √t Z for one shared standard normal Z. Their laws at a fixed t coincide, but the covariances at times 1 and 4 are 1 and 2. Use this to show why the previous pages check more than the marginals.
- **Change** the layout to keep the last declaration, its closing command and a short synthesis together. For the exponential time change explain that exp(−s−t) a exp(2s) = a exp(−(t−s)) for s ≤ t. The diagonal is a.
- **Remove** the page break that leaves only `end` above a repeated scope note. Keep the closing command in the source and prevent it from generating a page by itself.

## 9. Ordering distributions by their tails

### Page 30 · Reading a strict tail

- **Add** a plot for X with P(X = 1) = 1/4 and Y with P(Y = 1) = 3/4, each otherwise zero. The tails both equal one below zero, have heights 1/4 and 3/4 on [0,1), and vanish at 1.
- **Change** the first definition to distinguish comparison of laws from an ordered realization. `StochLE` compares strict tail masses at every real t on a common measure space. `stochastic_of_coupling` uses the stronger almost-everywhere pointwise order.
- **Remove** the risk of reading the implication backwards. A fair bit and its complement have the same tails, yet neither dominates the other pointwise on the given space.

### Page 31 · Expectations and dependence

- **Add** a comparison of the two arguments. `increasing_test_of_coupling` uses a nondecreasing f and integrability of both compositions. `mean_le_of_stochastic` uses tail order, nonnegativity almost everywhere, a finite measure and integrability of both variables and their positive-axis tail functions.
- **Change** the proof to refer back to `mean_from_tail`. Explain that finite mass permits conversion to real tail values without sending an infinite extended mass to zero.
- **Remove** the ambiguity of “Can identical marginal laws force…” Ask whether matching the individual laws **always** determines the law of the sum. Place the two possible outcomes beside the proof on p. 32.

### Page 32 · Two bits and two thresholds

- **Add** a table with outcomes 0 and 1, columns (X₁, X₂) = (0, 1), (1, 0) and (Y₁, Y₂) = (0, 0), (1, 1), and sum columns 1, 1 and 0, 2. Divide counts by two for the probabilities. The tail comparisons reverse at 0 and 1.
- **Change** the formal commentary to say that `marginal_order_does_not_order_sums` establishes four finite count comparisons. Equal numbers of ones determine these marginals because the variables are binary and the outcomes equally likely.
- **Remove** the sudden introduction of hazards without a definition. Define a hazard as −S′(t)/S(t) where survival S is positive and differentiable. For independent lifetimes multiply their survivals for the minimum, then differentiate the logarithm. `sum_hazards_monotone` proves only monotonicity of the resulting finite sum.

### Page 33 · Coupling by common inputs

- **Add** the inputs 0.2, 0.8, 0.4. At threshold 0.4 the successive counts, including the empty prefix, are 0, 1, 1, 2. At 0.8 they are 0, 1, 2, 3. This tests the inclusive comparison at equality.
- **Change** the single lemma into a short synthesis. For p ≤ q and n ≤ m, apply `successes_mono_parameter` at fixed n, then `successes_mono_trials` at fixed q. Neither step needs a distributional assumption.
- **Remove** the repeated marginal-sums footer here. Explain how independent uniform inputs on [0,1] and a threshold in [0,1] turn this deterministic construction into independent Bernoulli trials.

## 10. How accurate is a rare-event approximation?

### Page 34 · The shift identity

- **Add** the displayed recurrence (n + 1) pₙ₊₁ = r pₙ and the equation E[N g(N)] = r E[g(N + 1)]. Require summability of the shifted weighted terms before interpreting these series as expectations.
- **Change** the example to g ≡ 1. Normalization supplies summability and the identity recovers E[N] = r. Point out that `poisson_size_bias_mass` never divides by r, so the recurrence still holds at r = 0.
- **Remove** the ambiguous phrase “expectation of g at the count plus one.” Place the increment visibly inside g and provide a direct link to the definition of `poissonPMFReal` on p. 7.

### Page 35 · Zero expectation and zero successes

- **Add** the random statistic H(N) = N g(N) − r g(N + 1). Use linearity of expectation and `poisson_size_bias` to get E[H(N)] = 0. The Lean conclusion in `poisson_stein_identity` is a difference of two sums.
- **Change** the workshop to derive P(no successes) = ∏ᵢ(1−pᵢ) from mutual independence of the finite family. Show that pairwise independence would be insufficient using fair bits U,V independently sampled and their parity as the third bit. All three are zero with probability 1/4, whereas the product gives 1/8.
- **Remove** the strict reading of “larger” by saying “at least as large.” Equality holds for the empty family and when all success probabilities vanish. For 0 ≤ p ≤ 1 integrate 0 ≤ 1 − exp(−u) ≤ u from 0 to p to justify the local p² estimate.

### Page 36 · The error bound in use

- **Add** a worked numerical check. For two independent trials with p = 0.1, the exact probability is 0.81. The Poisson approximation is exp(−0.2) ≈ 0.81873. The excess is about 0.00873, below the bound 0.02.
- **Change** the proof layout so readers can see the induction. With E the old exponential product and F the old failure product, the new difference is [exp(−p) − (1−p)]E + (1−p)(E−F). Explain the two nonnegative terms and the bounds E ≤ 1 and 1−p ≤ 1 before the Lean block.
- **Remove** the need to infer the target from a page of code. Restate that `zero_count_error` bounds one scalar product error for a finite set and unit-interval parameters. A probability interpretation uses p. 35. A guarantee for every event would need a further theorem.

## Verification and navigation

### Page 37 · Reproducing the checks

- **Add** the pinned toolchain Lean 4.36.0, a link to the manifest and the location of the generated report `.lake/build/year4-axioms.json`. Explain that `python tools/year4.py` builds and audits all five configured modules, so an unrelated failure can affect this command.
- **Change** the index header to label chapter, declaration kind, Lean identifier and PDF page. The 76 named proofs and 13 definitions agree with the reviewed source. The program checks names and transitive axiom dependencies. Comparing a theorem with the textbook still requires a mathematical reading.
- **Remove** any implication that the permitted list is the actual dependency list for each theorem. Link a concrete axiom report for a representative result such as `strong_law`.

### Page 38 · Finding the model behind a name

- **Add** short subject headings before renewals, transition matrices, generators, stopping and walks. Add English search terms such as “last completed epoch,” “stockout” and “bounded sampling.”
- **Change** the middle index to pair each long identifier with its hypothesis of interest. For instance, `renewal_rate_from_epoch_limit` requires a positive limiting duration and the bracket. `bounded_optional_sampling` requires a deterministic upper bound for the later stopping time.
- **Remove** the need to decode chapter numbers from memory. Repeat the column labels after the page break and supply a return link to the chapter opening for each group.

### Page 39 · Closing the book

- **Add** an alphabetical topic index with cross-links from “reflection” to `lindley_reflected_walk`, “Gaussian bridge” to `bridge_covariance`, “coupling” to `stochastic_of_coupling`, and “rare events” to `zero_count_error`.
- **Change** the final page to distinguish named results about laws, numerical identities and deterministic path comparisons. Readers looking for a theorem about a full process should see at a glance what its type establishes.
- **Remove** the abrupt finish after a raw identifier. Return to the cover question. An observed counting path fixes its past increments. A prediction of the next waiting time requires a model such as the independent-increment Poisson process of Chapter 2.
