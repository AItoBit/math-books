# F21 · Problems, solutions and Lean coverage

Follow a problem number to its statement, the answer to its written solution, and a declaration to its Lean type and proof. Each row names a useful entry point. Some solutions use several declarations or additional arguments in prose.

| Problem | Level | Written solution | Related Lean result | Scope and remaining steps |
|---|---:|---|---|---|
| [1.3](F21.lean#L234) | 2 | [Answer](F21.lean#L242) | [full_example](F21.lean#L250) | The budget sums for a full list and an early horizon. The prefix interpretation uses the given tree. |
| [1.4](F21.lean#L258) | 2 | [Answer](F21.lean#L269) | [unused_capacity](F21.lean#L279) | The unused capacity equation and a one-fork counterexample. Minimality follows from inspecting the two terminal constructors. |
| [2.3](F21.lean#L466) | 2 | [Answer](F21.lean#L474) | [retrospective](F21.lean#L493) | Every path can be hit with a forecast chosen from it. The computability restriction is an additional condition on tests. |
| [2.4](F21.lean#L498) | 2 | [Answer](F21.lean#L508) | [clashing_forecasts](F21.lean#L519) | The contradiction from a disputed coordinate before the deadline. The equality-at-deadline example is explained in words. |
| [3.2](F21.lean#L708) | 3 | [Answer](F21.lean#L716) | [sharp_eight](F21.lean#L742) | Fairness of the staking strategy and a sharp eight-unit example. The reading of integer counts as probabilities uses the fair law. |
| [3.3](F21.lean#L748) | 2 | [Answer](F21.lean#L759) | [unreachable_target](F21.lean#L771) | The vanishing crossing count under a strict bound. See also the equality example in 3.2. |
| [4.3](F21.lean#L923) | 4 | [Answer](F21.lean#L935) | [payoff](F21.lean#L983) | The buyer’s initial capital, fairness and pathwise payoff. Use all three lemmas together. |
| [4.4](F21.lean#L1015) | 2 | [Answer](F21.lean#L1026) | [add_payouts](F21.lean#L1033) | Additivity of the pathwise payouts. The contrasting pair of opposite bets is illustrative. |
| [5.4](F21.lean#L1233) | 2 | [Answer](F21.lean#L1241) | [delayed_decision](F21.lean#L1250) | The delayed all-accepting tree and its complement at horizon zero. |
| [5.5](F21.lean#L1262) | 2 | [Answer](F21.lean#L1272) | [meet_criterion](F21.lean#L1283) | The pointwise intersection identity. Detection times are discussed using the earlier delayed tree. |
| [6.4](F21.lean#L1490) | 3 | [Answer](F21.lean#L1500) | [arbitrarily_late](F21.lean#L1511) | Arbitrarily late first ones. The claim about the open union and its measure requires the infinite-space argument. |
| [6.5](F21.lean#L1518) | 2 | [Answer](F21.lean#L1528) | [common_time](F21.lean#L1537) | A common finite witness for two devices. The discussion of the countable extension is in prose. |
| [7.4](F21.lean#L1718) | 4 | [Answer](F21.lean#L1729) | [separated_digits](F21.lean#L1740) | The gap separating the two possible digit ranges. The reduction to an undecidable set is informal. |
| [7.5](F21.lean#L1746) | 3 | [Answer](F21.lean#L1757) | [horizon_price](F21.lean#L1765) | The cross-product identity for a fixed resolved tree. The warning about future enumeration concerns a changing tree. |
| [8.4](F21.lean#L1985) | 3 | [Answer](F21.lean#L1995) | [nested_capture](F21.lean#L2012) | Nesting and equivalence of capture. Closure of uniformly effective events under finite intersections is used separately. |
| [8.5](F21.lean#L2019) | 2 | [Answer](F21.lean#L2029) | [permanent_escape](F21.lean#L2037) | Monotone escape for a nested family. The ordinary test with one empty level is a written example. |
| [9.4](F21.lean#L2200) | 2 | [Answer](F21.lean#L2210) | [warnings_example](F21.lean#L2219) | Visit counts on the specified finite sample. |
| [9.5](F21.lean#L2224) | 2 | [Answer](F21.lean#L2233) | [small_crowd](F21.lean#L2241) | The contradiction with total expenditure for any list and natural threshold, including zero. |
| [10.4](F21.lean#L2410) | 2 | [Answer](F21.lean#L2419) | [alternating_fails](F21.lean#L2456) | The exact signed walk and capture by the matching predictor. Computability of that predictor follows by construction. |
| [10.5](F21.lean#L2461) | 2 | [Answer](F21.lean#L2472) | [fourth_ceiling](F21.lean#L2481) | The fourth-moment inequality with its equality criterion. The one-step value follows by specialization. |
| [11.3](F21.lean#L2652) | 3 | [Answer](F21.lean#L2661) | [repeat_caught](F21.lean#L2674) | Capture of the repeated coordinate and the finite price bound. Their interpretation as a uniform test uses computability. |
| [11.4](F21.lean#L2688) | 2 | [Answer](F21.lean#L2699) | [select_twice](F21.lean#L2708) | The selector identity and injectivity. The numerical example checks the order of composition. |
| [12.5](F21.lean#L2892) | 3 | [Answer](F21.lean#L2901) | [fleeting](F21.lean#L2909) | A family with one payment per account and no joint payment for two specified accounts. Persistence in the construction is explained separately. |
| [12.6](F21.lean#L2917) | 3 | [Answer](F21.lean#L2927) | [bounded_accounts](F21.lean#L2935) | Incompatibility of the global ceiling with permanence and the displayed credit hypothesis. |
| [13.4](F21.lean#L3122) | 3 | [Answer](F21.lean#L3131) | [wrong_choice](F21.lean#L3139) | The two bills and available lengths. Actual assignment of the three words is a worked trace. |
| [13.5](F21.lean#L3145) | 2 | [Answer](F21.lean#L3155) | [all_fine](F21.lean#L3163) | The all-occupied recurrence and exact shortfall at every finite depth. |
| [14.5](F21.lean#L3367) | 2 | [Answer](F21.lean#L3378) | [no_global_header](F21.lean#L3391) | The finite count and the impossibility of a uniform numerical allowance. The parameterized machines are constructed in prose. |
| [14.6](F21.lean#L3398) | 2 | [Answer](F21.lean#L3408) | [common_overhead](F21.lean#L3416) | One maximum of two overheads suffices in both directions for the two profiles. |
| [15.3](F21.lean#L3635) | 4 | [Answer](F21.lean#L3645) | [saving_margin](F21.lean#L3653) | The arithmetic of the saving, including the obstruction caused by truncated subtraction. |
| [15.4](F21.lean#L3661) | 3 | [Answer](F21.lean#L3672) | [translate_deficit](F21.lean#L3681) | Transfer with a strict witness. The equality-only profile illustrates why the comparison must be strict. |
| [16.4](F21.lean#L3857) | 3 | [Answer](F21.lean#L3867) | [eighth_example](F21.lean#L3876) | The first strict threshold, scaled finite charges and the next unit. The infinite geometric sum is calculated in the text. |
| [16.5](F21.lean#L3881) | 2 | [Answer](F21.lean#L3890) | [two_ladders](F21.lean#L3898) | The exact decomposition of a finite ladder into two scaled pieces. |
| [17.4](F21.lean#L4083) | 3 | [Answer](F21.lean#L4092) | [inclusive_endpoint](F21.lean#L4099) | The inclusive endpoint counterexample in integer units. |
| [17.5](F21.lean#L4103) | 3 | [Answer](F21.lean#L4115) | [two_unseen](F21.lean#L4123) | Exclusion of the sum of two large unseen items. Their disjointness is a premise of the mass calculation. |
| [18.4](F21.lean#L4315) | 3 | [Answer](F21.lean#L4324) | [unmatched_tails](F21.lean#L4332) | A counterexample to combining incompatible numerical bounds. The sufficient synchronization condition is in the earlier chain lemma. |
| [18.5](F21.lean#L4337) | 2 | [Answer](F21.lean#L4348) | [retime](F21.lean#L4357) | The same-clock substitution for arbitrary functions. A cofinal sequence is a separate requirement for convergence. |
| [19.4](F21.lean#L4519) | 4 | [Answer](F21.lean#L4529) | [empty_level](F21.lean#L4539) | An empty level precludes capture. Uniform price noncomputability requires the undecidability argument. |
| [19.5](F21.lean#L4544) | 3 | [Answer](F21.lean#L4555) | [shared_error](F21.lean#L4563) | Simultaneous upper bounds and incompatibility of both maximal positive errors. |
| [20.3](F21.lean#L4721) | 3 | [Answer](F21.lean#L4731) | [double_flip](F21.lean#L4745) | Masking twice restores the stream. Computability of a fixed finite modification and transport of tests use the text. |
| [20.4](F21.lean#L4751) | 2 | [Answer](F21.lean#L4761) | [cancel_mask](F21.lean#L4769) | Cancellation under the same mask. Different masks and computability are discussed after the algebraic argument. |
| [21.4](F21.lean#L4979) | 3 | [Answer](F21.lean#L4988) | [diagonal_catches](F21.lean#L4999) | Diagonal capture and the power-of-two count. A relative test and existence of a random marginal are additional inputs. |
| [21.5](F21.lean#L5008) | 2 | [Answer](F21.lean#L5017) | [weave_equal](F21.lean#L5029) | Equality of joins is equivalent to equality of coordinates. The uneven cylinder partition is a finite illustration. |
| [22.3](F21.lean#L5213) | 2 | [Answer](F21.lean#L5223) | [visits_late](F21.lean#L5229) | Extraction of a later visit and an explicit stream beginning with a failed visit. |
| [22.4](F21.lean#L5241) | 3 | [Answer](F21.lean#L5251) | [shorten_parse](F21.lean#L5259) | Removing the last witness under the recursive definition. No hypothesis on the lengths is used. |
| [23.3](F21.lean#L5425) | 3 | [Answer](F21.lean#L5434) | [right_inverse](F21.lean#L5453) | Reconstruction in both directions for a supplied seed. Measure preservation follows from the finite fiber count in the text. |
| [23.4](F21.lean#L5470) | 3 | [Answer](F21.lean#L5478) | [seed_criterion](F21.lean#L5488) | The equivalence under a common difference stream. The two distinct constant inputs give the converse warning. |
| [24.4](F21.lean#L5664) | 3 | [Answer](F21.lean#L5672) | [block_endpoint](F21.lean#L5683) | The endpoint proportion bound after multiplying out the denominator. Density and both limiting arguments remain informal. |
| [24.5](F21.lean#L5690) | 3 | [Answer](F21.lean#L5701) | [bounded_deletion](F21.lean#L5710) | Transfer of bounded deficiency through a decoding comparison and a uniform deletion bound. |
| [25.4](F21.lean#L5904) | 3 | [Answer](F21.lean#L5913) | [rescale_price](F21.lean#L5927) | Scaling the price allowance and escape at one small level. Extension to open sets and the mixture law are treated in prose. |
| [25.5](F21.lean#L5939) | 3 | [Answer](F21.lean#L5949) | [weight_rotate](F21.lean#L5966) | The product identity and invariance under exchanging blocks. The stopping-time distinction is illustrated using one bit. |
| [26.4](F21.lean#L6157) | 4 | [Answer](F21.lean#L6168) | [self_observation](F21.lean#L6184) | A relative observer capturing the target contradicts lowness. The actual oracle test is explained in the text and uses Chapter 20. |
| [26.5](F21.lean#L6192) | 3 | [Answer](F21.lean#L6203) | [recode_trivial](F21.lean#L6213) | Addition of the two uniform costs. The complement map is an example of a translator supplying the recoding premise. |
