# F9 · Working edition

## Baseline and scope

The initial catalogue at 58438f53 listed F9 under Graduate, Foundations, Step 1. Its prerequisites are F2 (Logic) and G1 (Topology). Only the topic card existed. The target is 510 print pages. This draft reaches Section 16.264. The transfer in Section 16.27 is conditional on both a source realization principle and a construction of names. Independent mathematical and editorial review is outstanding. The separate F8 study edition is unchanged.

## Original allocation

The following is a planning budget. It includes proofs, Lean listings, exercises and solutions. Rebalance it as the mathematics develops. The current book has no claim to full coverage.

| Part | Prerequisites | Outcome | Target pages |
| --- | --- | --- | ---: |
| Front matter | F2, G1 | Notation and reading routes | 12 |
| 1. Finite information | Front matter | Identify exactly which bits are decided | 9 |
| 2. Meeting countably many requests | 1 | Construct a branch and its filter | 10 |
| 3. Recovering a branch from a filter | 1–2 | Prove representation and dualize the order | 10 |
| 4. External enumerations | 3 | Separate the ambient count from the model's count | 13 |
| 5. Local density and dense embeddings | 3–4 | Transport filters and interpret bounded searches | 29 |
| 6. Names and well-founded recursion | 4–5 | Build the hierarchy and evaluate names | 28 |
| 7. Check names and the generic object | 6 | Recover check values and the tagged generic filter | 15 |
| 8. Atomic forcing | 5–7 | Prove atomic truth and the fixed-condition criteria | 42 |
| 9. Formulas and the forcing theorem | 8 | Relate truth and forcing with precise hypotheses | 46 |
| 10. Preservation of axioms | 9 | Verify the extension axiom by axiom | 116 |
| 11. Cohen forcing | 5, 9–10 | Connect strings, finite maps and new reals | 26 |
| 12. Chain conditions | 9–11 | Bound antichains and prove preservation | 30 |
| 13. Closed forcing | 8–9, 12 | Build lower bounds and control sequences | 24 |
| 14. Products and iterations | 4–6, 9, 13 | Factor product evaluation and construct a restricted two-step iteration | 30 |
| 15. Boolean completions | 5, 8–9, 13 | Compare Boolean values and conditions | 26 |
| 16. Relative consistency | 10–15 | State the metatheory and prove scoped applications | 34 |
| Appendices and indexes | All | Reading guides, indexes and references | 10 |
| **Total** | | | **510** |

## Actual print allocation

The first seven pages hold the guide and contents. Sections 16.257–16.264 occupy pages 500–505. The guides and indexes occupy pages 506–509 and notation and references are on page 510.

| Chapter | Printed pages | Sections | Exercises |
| --- | ---: | ---: | ---: |
| 1 | 8–13 | 9 | 2 |
| 2 | 14–19 | 10 | 3 |
| 3 | 20–25 | 10 | 2 |
| 4 | 26–35 | 13 | 3 |
| 5 | 36–54 | 29 | 6 |
| 6 | 55–71 | 28 | 5 |
| 7 | 72–81 | 15 | 4 |
| 8 | 82–107 | 42 | 13 |
| 9 | 108–136 | 46 | 14 |
| 10 | 137–212 | 116 | 38 |
| 11 | 213–229 | 26 | 8 |
| 12 | 230–249 | 30 | 12 |
| 13 | 250–265 | 24 | 9 |
| 14 | 266–285 | 30 | 11 |
| 15 | 286–302 | 26 | 9 |
| 16 | 303–505 | 291 | 66 |

## Current proof map

| Text | Argument and test | Main Lean declarations |
| --- | --- | --- |
| 1.1–1.3 | Empty record, two futures, reversed order laws | fits_empty, window_fits, third_switch, different_futures, extends_self, extends_trans, extends_antisymm |
| 1.4–1.6 | Restriction, completion and the atomic decision criterion in both directions | restrict_fit, strict_example, fill_fits, fill_outside, two_answers, bit_test |
| 1.7–1.9 | Persistence and splitting, common branches and the undecided case | persists, child, split, shared_prefix, comparable, cylinder_test, undecided, some_decision |
| 2.1–2.2 | Padding and disjoint dense sets with different hitting witnesses | room_spec, decisions_dense, ends_dense, disjoint_ends, hits_both |
| 2.3–2.6 | Choose extensions, compare arbitrary stages and read a unique limit for this play | padding_loses_hit, respond, step, later, limit_fits, meet_countably, unique_limit |
| 2.7–2.8 | Exclude a given branch, then exclude a sequence of branches | avoid_dense, avoid_persists, no_absolute_generic, escape, no_enumeration |
| 2.9–2.10 | Prefix filters, genericity for a sequence and incompatible children | branch_filter, generic_through, filter_cannot_split |
| 3.1–3.4 | Directed agreement, unbounded lengths and the two membership inclusions | overlap, long_dense, length_criterion, recover_fits, all_prefixes, recover_exact, positivePart, missing_empty |
| 3.5–3.7 | A bounded counterexample, uniqueness, transport of hits without density | stopped_filter, stopped_bounded, stopped_ambiguous, same_reading, representation, transport_hit, transport_generic |
| 3.8–3.10 | Dualize cofinality and the ideal laws, then apply the imported ideal construction | dual_dense, ideal_filter, rasiowa_sikorski |
| 4.1–4.5 | Screen a list, transport hits via coverage, reverse the implication via accuracy | shrink_family, screen_blank, screen_entry, screen_dense, from_slots, generic_from_cover, to_slots |
| 4.6–4.8 | Empty and repeated entries, encoded types, a second proof under density | empty_family, repeat_entry, empty_entry, roster_exact, generic_for_codes, direct_for_codes |
| 4.9–4.10 | An extra positive entry breaks the converse in the dual natural order | positive_dense, zero_generic, extra_slot |
| 4.11–4.13 | Diagonal obstruction, an external enumeration, escape from all named branches | diagonal_fresh, no_closed_listing, constant_closure, outside_exact, outside_only, fresh_over, generic_outside |
| 5.1–5.4 | Globalize local requirements by excluding incompatible conditions | escape_test, no_escape, local_rasiowa |
| 5.5–5.8 | Separate density and predensity and construct a filter meeting predense families | outside_fails, predense_test, predense_filter, predense_only |
| 5.9–5.13 | Lift a filter and transfer dense tests without assuming openness | recover_source, lift_filter, pull_dense, pull_hit, lift_through, doubling_dense, odd_test |
| 5.14–5.18 | Characterize internal refinement and recover a filter on an externally coded target | lift_trace, trace_filter, shift_dense, trace_empty, image_request, hits_inside, coded_trace |
| 5.19–5.24 | Distinguish exact membership tests from access to representatives | decoded_set, dense_out, representatives_closed, dense_iff_codes, accepting_too_much, generic_decoded |
| 5.25–5.29 | Transfer bounded density across a transitive collection, then use an outside encoding | represented_in, internal_to_dense, dense_absolute, lost_start, generic_over_structure |
| 6.1–6.4 | Present sets by indexed families and evaluate guarded trees | one_has_empty, repeat_empty, leaf_exists, read_guarded |
| 6.5–6.7 | Read a membership witness, test for an empty value and recover a guard | mem_read, read_empty, leaf_value, signal_test |
| 6.8–6.10 | Recover a predicate, realize a disjunction and prove induction on names | signal_separates, either_test, name_induction |
| 6.11–6.13 | Determine which guard tests control a value and how a rejected edge can hide disagreement | usesOnly, uses_node, uses_leaf, read_local, hidden_difference, single_agreement |
| 6.14–6.17 | Relabel a tree and transport a selector in the opposite direction | relabelName, relabel_node, read_relabel, relabel_comp, read_transport |
| 6.18–6.20 | Test the role of child stability when the selector grows | retain_members, retain_leaves, member_can_disappear |
| 6.21–6.25 | Pass to the quotient of displays and prove uniqueness of set evaluation | subname_wf, value_mem, valuation_unique, gate_mem, active_child_ne |
| 6.26–6.28 | Compare lifting with evaluation and test monotonicity on genuine filters | lift_evaluation, lost_member, increasing_filters |
| 7.1–7.5 | Recover checks or evaluate an alternative without a greatest guard | family_mem, constant_value, check_eval, check_failure, everywhere_value |
| 7.6–7.9 | Recover a tagged filter and test the injection hypothesis | selection_mem, read_generic, tag_collision, distinguish_filters, generic_realization |
| 7.10–7.15 | Encode conditions and decode branches from their on positions | numeral_injective, read_encoded, ones_test, bit_read, read_back, escape_sets, recover_ones |
| 8.1–8.4 | Induct on both orientations of a pair of names | descends_swap, acc_pair, ready_step, pair_wf, exchange_only_fails |
| 8.5–8.9 | Define both atomic predicates at once, prove symmetry and persistence | atomic, mem_clause, eq_clause, forced_symm, mem_persistent, eq_persistent |
| 8.10–8.15 | Prove closure, reflexivity, emptiness and cancellation for active gates | mem_dense_iff, eq_closure, forced_refl, forced_empty_iff, active_gates_iff |
| 8.16–8.19 | Exhibit a failure for an arbitrary filter and locate the dense test for a slot | gate_self_iff, insufficient_filter, match_dense, match_open, realize_match |
| 8.20–8.24 | Obtain a persistent obstruction and build the two families of tests | persistent_failure, counter_excludes, equality_test_dense, AtomicTests, selected_match |
| 8.25–8.31 | Prove both directions of membership and equality truth for a fixed generic filter | membership_sound, membership_truth, equality_sound, exclude_counter, equality_truth, truth_step, atomic_truth |
| 8.32–8.36 | Index the requests and characterize forcing at a fixed condition | roster_tests, encoded_filters, semantic_density, mem_semantics, eq_semantics |
| 8.37–8.39 | Apply the criteria to substitution and transitivity, and rule out short cycles | forced_trans, replace_member, replace_container, no_self_forcing, no_cycle |
| 8.40–8.42 | Locate the exact failed request for the filter at zero | two_closed, reach_semantics, missed_request |
| 9.1–9.5 | Evaluate formulas on a specified domain and pull back an existential witness | Formula, shadow, example_read, value_assign, exists_read |
| 9.6–9.9 | Define forcing for connectives and binders, record decision and witness requests | forcesFormula, formula_persistent, decide_dense, Prepared |
| 9.10–9.14 | Induct on the formula at an arbitrary admissible assignment | both_truth, neg_truth, existential_sound, existential_truth, formula_truth |
| 9.15–9.19 | Build a countable schedule for the additional hits at this assignment | visits_numbered, formulaRoster, binder_prepared, visits_prepare, supply_prepared |
| 9.20–9.22 | Prove closure under local density and the semantic criterion | local_compose, refutation_closed, formula_closure, formula_semantics |
| 9.23–9.28 | Identify the variables read in evaluation and forcing, then transport a truth equivalence | Free, agree_under, evaluation_agrees, forcing_agrees, truth_agrees, shadow_forcing, free_matters |
| 9.29–9.34 | Bound the free indices, approximate an assignment and encode syntax as finite instructions | free_lt, cover_prefix, represent_assignment, script_stack, parse_script, script_injective |
| 9.35–9.38 | Use finite representatives to put a single choice of filter before all formula and assignment quantifiers | all_prepared, uniform_of_visits, uniform_supply, uniform_semantics |
| 9.39–9.44 | Derive the clauses for classical connectives and universal forcing | either_read, arrow_read, every_read, force_double_neg, force_arrow, force_every, force_either |
| 9.45–9.46 | Separate a forced disjunction from forced disjuncts over the nonempty Boolean subsets | excluded_middle_forced, split_gate, point_apart, undecided_either |
| 10.1–10.6 | Transfer extensionality by transitivity and contrast a missing test object | domain_transitive, internal_ext, hidden_members, same_read, extensionality_read, forced_extensionality, forced_ext_encoded |
| 10.7–10.9 | Get a starting object from admissibility, distinguish an empty family from a named empty set | empty_in_transitive, no_names, empty_iff, forced_empty_set, empty_not_valid |
| 10.10–10.12 | Relate internal membership to ambient regularity and transfer foundation | internal_foundation, has_entry_read, minimal_read, foundation_read, forced_foundation |
| 10.13–10.17 | Test pairing on a leaf, then construct pairs under an active label | singleton_domain, only_leaf, pair_value, domain_pairs, diagonal_pair, pairing_read, forced_pairing, leaf_fails_pairing |
| 10.18–10.23 | Flatten two successive guards using all their common refinements | union_forward, union_reverse, union_value, domain_unions, union_read, forced_union, two_gates_union, missing_inner |
| 10.23a–10.23f | Recover directedness and weakening from nested gates, and test nonemptiness | awayFromOrigin, no_joint_label, flattened_gates, evaluated_gates, flat_counterexample, gate_filter_iff, union_filter_iff, rejected_gate_test |
| 10.24–10.28 | Prove separation for a fixed formula, assignment and variable under cut closure | CutSlot, cutTree, cut_forward, cut_reverse, cut_value, domain_separation |
| 10.29–10.36 | Lift parameters externally, avoid variable capture and force every fresh separation instance | lift_parameters, separation_scheme, fresh_pair, fresh_updates, cut_spec_read, separation_read, forced_separation, capture_changes_test |
| 10.37–10.43 | Identify internal subsets and collect their trimmed representatives | contained_iff, trim_value, trim_subset, power_forward, power_reverse, domain_powers, subset_read, power_spec_read, power_read, forced_power |
| 10.44–10.48 | Recover strict order on finite stages and rule out any inductive object in their range | finiteOrd_step, finiteOrd_mem, finiteOrd_injective, finiteOrd_order, finitePart_transitive, finitePart_values, contains_ordinals, finitePart_fails |
| 10.49–10.51 | Build the least inductive object under a selected guard and test rejection | collectOrd_mem, collectOrd_inductive, collectOrd_least, collectOrd_off, collectOrd_iff |
| 10.52–10.58 | Express infinity, refute it in the finite ordinal domain and force it under two supplies of names | next_iff, zero_iff, steps_iff, internal_inductive, zero_in_read, next_read, steps_read, infinity_read, infinity_iff, finitePart_refutes, forces_infinity, infinity_from_top |
| 10.59–10.61 | Test the image specification on empty input and the identity | Relates, SingleOn, IsImage, image_unique, image_empty, diagonal_read, diagonal_image |
| 10.62–10.66 | Choose an output at each eligible position and isolate the use of functionality | OutputSlot, pickOutput, picked, outputTree, selected_output, output_forward, output_slot, output_reverse |
| 10.67–10.69 | Transfer Replacement under output closure and test independence of presentation | output_image, OutputClosed, ReplacementScheme, replacement_scheme, output_identity |
| 10.70–10.75 | Collect representatives and test the gap between collection and image | Collects, image_collects, output_collects, collected_image, output_via_collection, allOutputs, all_relations, all_not_single, small_collection, no_all_image, collection_in_domain |
| 10.76–10.82 | Store one output while quantifying over another and read the functionality premise | swap_assign, ignore_fresh, Spare, spare_indices, relates_fresh, compareF, compare_read, saveF, save_read, atMostF, AtMost, at_most_read, singleF, single_at_read, single_read |
| 10.83–10.89 | Specify the image with two spare indices and force an instance of Replacement | reachesF, reaches_test, reaches_read, imageF, image_test_read, image_read, replaceF, replace_read, forced_replacement, forced_replacement_encoded |
| 10.90–10.93 | Separate two empty cases and obstruct a transversal by overlapping blocks | InhabitedBlocks, SeparateBlocks, Transversal, BlockChoice, empty_blocks, singleton_choice, overlapFamily, overlap_blocks, singleton_forced_in, overlap_obstruction |
| 10.94–10.96 | Obtain a transversal from the range of first hits without assuming injectivity | FirstIn, first_in_exists, first_in_unique, FirstRange, first_range_transversal, repeat_first, constant_range |
| 10.97–10.100 | Force a finite prefix test and recover the exact value of a search name | missBefore, miss_read, firstTest, searchEnv, search_on, first_test_read, SearchSlot, selectTree, select_forward, value_index, select_value |
| 10.101–10.103 | Distinguish domain admission from identifying a value | blocks_covered, select_transversal, SearchClosed, domain_choice, blank_select |
| 10.104–10.108 | Express the disjoint-family form of Choice using five registers | inhabitedF, inhabited_read, disjointF, disjoint_read, oneHitF, one_hit_read, transversalF, transversal_read, choiceF, choice_read |
| 10.109–10.110 | Transfer Choice under search closure and independently for the leaf domain | forced_choice, leaf_forces_choice |
| 11.1–11.5 | Recover refinement from cylinder inclusion and reflect the order on strings | PartialBits, BoundedBits, RefinesBits, ReadsBits, refines_trans, read_weaker, refines_order, resolveBits, resolve_reads, bits_test, bits_cylinder, asBits, as_bits_bounded, as_bits_read, as_bits_reflect |
| 11.6–11.11 | Compare compatibility via a common branch and via a partial merge | loneBit, lone_bound, gap_at_zero, initial_refinement, as_bits_dense, JointBits, joint_bits_iff, joint_initial, sameBits, preferLeft, merge_bits, merge_bound, joint_bit_test, opposite_lone, merge_least, merge_symmetric |
| 11.12–11.14 | Carry a requirement through the dense representation while preserving hits | BitsDense, BitsHit, toStems, to_stems_dense, to_stems_hit, bits_meet, freeZero, direct_pull_fails |
| 11.15–11.21 | Recover a branch from a total record filter and recover the filter from the branch | RecordFilter, bounded_weaker, recordsOf, records_filter, recordsDecide, records_decide_dense, TotalRecords, records_total, records_agree, realized_coordinate, records_realized, covers_initial, record_recovery, records_injective, records_representation |
| 11.22–11.26 | Compare the names by extensionality, preserve earlier hits and avoid a list of sets | lone_read, cohenName, cohen_mem, cohen_eq_ones, cohen_decode, excludesBranch, excludes_dense, excludes_hit, precededBy, preceded_dense, preceded_hit, cohen_escape |
| 12.1–12.7 | Characterize maximality, test the catalogue requirement and compare sizes | ApartFamily, MaximalApart, PredenseEverywhere, maximal_of_predense, insert_apart, maximal_iff_predense, predense_global, predense_local_iff, maximal_hit, one_maximal, maximal_missed, cells_maximal, whole_maximal, cells_distinct, maximal_not_largest |
| 12.8–12.12 | Extend an antichain inside a family by Zorn and treat the local case | Candidates, chain_candidate, extend_inside, maximal_in_dense, thin_dense, thin_local, local_unique_hit |
| 12.13–12.20 | Prove ccc transfer, count incompatible partial maps and exhibit an uncountable antichain | HasCCC, ccc_countable, ccc_thin, ccc_dense_range, map_joint_iff, map_apart, ccc_source, ccc_target, ccc_change, joint_separated, BranchCell, branchPoint, branch_points, branches_not_countable, branch_cells_fail_ccc, no_dense_list |
| 12.21–12.25 | Count consistent labels in two ways and compare forced check values with realizations | ConsistentLabels, Offers, count_offers, thin_offers, checkDecision, check_labels, offered_iff_value, CandidateValues, count_candidates |
| 12.26–12.30 | Pair codes to get a uniform cover and extract a common obstruction | count_dependent_pairs, AllCandidates, count_all_candidates, candidate_cover, no_cover_of_uncountable, NoSmallCofinal, uniform_cofinal_gap |
| 13.1–13.8 | Distinguish lower bounds, visits and intersections in both orders on the natural numbers and the two-point preorder | Falling, OmegaClosed, Downward, falling_later, bottom_closed, nat_order_contrast, tailRequest, tail_properties, tail_empty, filter_without_common, plateau, descendTo, descend_step, meet_below, meet_open, fixedAbove, principal_filter, principal_schedule, principal_impossible, reverse_ccc |
| 13.9–13.14 | Decide a sequence and identify its value under the atomic tests | StableTest, decision_down, simultaneous, bitQuery, Settled, settle_dense, bit_positive, bit_negative, answerBits, read_settled, uniform_bits_below, listed_decisions |
| 13.15–13.21 | Lift membership to atoms, split below any cone with no atoms and inject paths into an antichain of bounds | IsForcingAtom, atom_below, atom_mem, atom_settles, ConeBelow, SplitFrom, fork_exists, split_exists, splitPath, path_falls, fork_recovers, shared_path, path_antichain, split_breaks_ccc |
| 13.22–13.24 | Obtain a countable maximal antichain of atoms and realize one row uniformly over all names | atoms_dense, countable_atoms, atom_generic, countable_readings |
| 14.1–14.7 | Recover both factors and project genericity using dense cylinders | boxFilter, box_filter, leftTrace, rightTrace, left_filter, right_filter, box_recovery, box_traces, box_unique, leftCylinder, rightCylinder, left_dense, right_dense, generic_traces |
| 14.8–14.14 | Factor genericity for an enlarged catalogue and construct coordinated filters through a pair | afterFirst, box_section, trace_section, firstRequest, first_dense_iff, section_dense_iff, empty_section, firstFamily, secondFamily, prepared_section, two_stage, second_of_product, expandedFamily, factor_generic, staged_supply |
| 14.15–14.17 | Separate joint and individual genericity with the disagreement request | apartPairs, apart_dense_iff, diagonal_misses, diagonal_counterexample, stemPreorder, stems_diagonal |
| 14.18–14.20 | Evaluate product names in two stages and lift names along an accepted companion | freezeFirst, freeze_node, read_in_stages, value_in_stages, trace_lift_left |
| 14.21–14.26 | Bind filters on the variable live suborder, synchronize witnesses and turn local requests into global requests | OpensMore, StepOrder, Live, sync_live, bindStage, bind_inhabited, bind_weaken, bind_filter, priorRequest, prior_local, prior_global, liveSection, live_dense, live_hit, bind_cofinal |
| 14.27–14.30 | Prove existence through any legal pair under encodability and test variable availability on Boolean cells | prepare_live, staged_iteration, cellChoices, cell_opens, live_points, chosenPairs, chosen_dense, crossed_pair |
| 15.1–15.6 | Regularize by local density and compute double avoidance | hullOpen, RegularOpen, hull_open, inside_hull, hull_mono, hull_regular, regular_iff_fixed, least_hull, singleton_zero_hull, singleton_one_hull, avoidOpen, avoid_regular, avoid_one, avoid_twice, avoid_involution |
| 15.7–15.12 | Verify intersections, binary joins, bounds, complements, distributivity and arbitrary meets and joins | regular_inter, avoid_meet, regJoin, join_bounds, join_least, avoid_join, regular_extremes, inter_hull, join_distrib, regMeetAll, meet_all_regular, meet_all_bound, regJoinAll, join_all_bound, empty_bounds |
| 15.13–15.19 | Map conditions to cone values, test compatibility, prove the separative criterion and calculate two strict examples | coneValue, cone_test, cone_basic, cone_le_iff, cone_mono, cone_dense, cone_compatible, SeparativeOrder, cone_reflects, natural_collapse, natural_not_separative, regular_generated, join_all_regular, cell_cone, union_gap |
| 15.20–15.23 | Identify forcing with Boolean containment and compute the operations for connectives and quantifiers | truthOpen, truth_regular, boolean_test, truth_connectives, instanceFamily, truth_existential, truth_universal, empty_quantifiers |
| 15.24–15.26 | Read meets, complements and arbitrary joins via filter tests and compare the top value with uniform truth | hit_inter, hit_avoid, hit_join_all, boolean_semantics, boolean_validity |
| 16.1–16.9 | Define realizability and a deduction calculus, check the witness side conditions and prove soundness | HoldsAll, Realizes, HasReading, realized_smaller, crashF, SemEntails, crash_false, no_false_reading, ProofSystem, SoundRules, ConsistentFor, model_consistent, unsound_example, context_insert, discharge_denial, update_range, unused_register, witness_here, witness_cases, ReadingProof, reading_sound, proof_example, proof_contradiction, empty_consistent |
| 16.10–16.14 | Transfer a theory and its consequences across assignments and realize the three base axioms | values_in_range, read_all_iff, ForcesTheory, realized_at, theory_criterion, theory_consistent, consequence_transfer, encoded_consistency, CoreTheory, core_forced, core_realized |
| 16.15–16.19 | Interpret a closed sentence and construct readings with opposite answers from incompatible conditions | edgeF, edge_read, edge_closed, gate_range, edge_gate, gate_extension, gate_readings, separatedBits, two_readings |
| 16.20–16.23 | Prove independence, examine the effect of pairing and establish completeness for a finite fragment | blocks_proof, blocks_denial, core_independence, core_undecided, pairs_give_edge, edge_required, negative_obstruction, SmallFragment, finite_completeness |
| 16.24–16.26 | Read the fixed sentences and schemes in the same domain | FixedPart, FixedClosure, fixed_transfer, SchemaPart, schema_transfer, theory_union, combined_transfer |
| 16.26a–16.26f | Recover the full closure test from a countable table by restricting parameter assignments | agrees_write, cutFromTable, cut_tree_local, outputFromTable, output_tree_local, ClosureRow, rowHolds, closed_row, rows_closed, closureAt, countable_closure |
| 16.26g–16.26l | Locate the inputs of each slot and delay a block to defeat any universal prefix bound | power_child_local, miss_prefix, eligible, search_prefix, delayBlock, delayFamily, delayed, delayed_range, delayed_search, delayed_power |
| 16.26m–16.26r | Compare power values under reordering with the first hits chosen in a search | power_order_invariant, select_one, swapB, swapU, swapW, lateList, late_range, late_first, late_search_diff, branchesAt, hitsChoices, first_range_agrees |
| 16.26s–16.26x | Characterize stable prefixes for separate blocks and test necessity on an overlapping family | repeatAt, repeatAt_spec, reveal_member, stableAt, stable_iff_hits, finite_choices, stable_some_iff, overlap_first_range |
| 16.27 | Separate the source realization principle from the construction of the joint family | SuppliesConstruction, relative_transfer |
| 16.28–16.30 | Prove uniform supply using atoms and calculate the power and transversal properties of the whole domain | full_preparation, supply_of_atoms, ambient_domain, ambient_powers, ambient_choice |
| 16.31–16.32 | Force the fixed part and both schemes over all names and obtain a reading and a consistency statement in Lean | ambient_fixed, ambient_transfer, ambient_reading, reading_consistency |
| 16.33–16.34 | Separate the forcing conclusion from having a countable dense list and prove the obstruction to any small roster | branch_atoms, unlisted_forcing, misses_value, no_small_roster |

The 186 exercises in Sections 1.8, 1.9, 2.2, 2.8, 2.10, 3.5, 3.7, 4.5, 4.9, 4.12, 5.5, 5.8, 5.13, 5.16, 5.23, 5.28, 6.8, 6.9, 6.13, 6.20, 6.28, 7.4, 7.8, 7.14, 7.15, 8.4, 8.8, 8.10, 8.13, 8.15, 8.17, 8.22, 8.26, 8.29, 8.34, 8.36, 8.39, 8.42, 9.3, 9.5, 9.8, 9.11, 9.17, 9.20, 9.24, 9.28, 9.31, 9.34, 9.38, 9.40, 9.44, 9.46, 10.3, 10.9, 10.12, 10.15, 10.21, 10.23, 10.23a, 10.23d, 10.28, 10.31, 10.34, 10.36, 10.38, 10.41, 10.46, 10.48, 10.51, 10.54, 10.57, 10.60, 10.64, 10.66, 10.69, 10.72, 10.74, 10.77, 10.79, 10.84, 10.86, 10.89, 10.91, 10.93, 10.96, 10.98, 10.101, 10.103, 10.106, 10.110, 11.2, 11.5, 11.10, 11.11, 11.14, 11.19, 11.21, 11.23, 12.2, 12.5, 12.7, 12.10, 12.12, 12.16, 12.18, 12.20, 12.22, 12.24, 12.27, 12.29, 13.3, 13.8, 13.9, 13.12, 13.14, 13.18, 13.20, 13.22, 13.23, 14.3, 14.5, 14.7, 14.10, 14.14, 14.16, 14.20, 14.23, 14.25, 14.28, 14.30, 15.3, 15.6, 15.8, 15.11, 15.14, 15.16, 15.21, 15.23, 15.25, 16.3, 16.5, 16.9, 16.12, 16.15, 16.17, 16.20, 16.22, 16.25, 16.26c, 16.26e, 16.26j, 16.26l, 16.26o, 16.26s, 16.26x, 16.29, 16.33, 16.34, 16.40, 16.42, 16.46, 16.47, 16.50, 16.56, 16.61, 16.62, 16.67, 16.71, 16.79, 16.83, 16.90, 16.96, 16.103, 16.106, 16.114, 16.119, 16.125, 16.130, 16.135, 16.138, 16.144, 16.150, 16.155, 16.159, 16.161, and 16.164 have two hints, an English solution and a Lean solution. Section 4.10 finishes the proof for 4.9. The [obligation ledger](../../../library/05-graduate/foundations/F9/draft/obligations.tsv) names 1625 tasks in the current text. The 1370 declarations are a separate count. See [review notes](REVIEW.md) for limitations.

Chapter 5 uses explicit order arguments. Sections 5.1–5.8 only require a preorder. The counterexamples use the natural numbers with both order conventions. The existence result in 5.18 assumes an encoding for target conditions. It gives no enumeration of the power set of the preorder.

## Scope and next result

The value in 6.22 is the equivalence class of the display in 6.4. The trees have small slot types. The equations for these external sets leave the internal hierarchy of names open. Section 7.15 concerns an external list. Section 8.31 proves both directions of atomic truth in a fixed generic filter. Sections 8.35–8.38 use the additional hypothesis of enough filters through every condition. In 8.33 an externally indexed range of names and external encodings of the indices and conditions suffice. These hypotheses do not imply that the entire universe of names admits such an encoding.

Chapter 9 defines an external language with numbered variables and binding by reassignment. Its quantifiers range over the value domain of T. In 9.14 preparation is a hypothesis, established for one formula and assignment at a time by 9.19 when encodings are available. Section 9.22 needs filters through each condition. There is no assumption of a simultaneous enumeration of all functions assigning names to variables.

Sections 9.23–9.37 replace each assignment by finite data for each formula. The scheduling argument supplies a single filter through any given condition for all formulas, with a default index and external encodings of the index and condition types. Section 9.38 applies to this supply. Sections 9.39–9.46 derive the connective laws independently of this countability hypothesis.

Chapter 10 computes in the value domain of an externally specified family. The hypotheses on construction closure are visible in 10.15, 10.20 and 10.28. They have not been established for the hierarchy of a ground model. The fixed-parameter separation result uses forcing to define the tree, and consequently needs a separate definability argument in an internal application.

Sections 10.29–10.36 separate external choice of names and avoidance of variable capture. Sections 10.37–10.43 quantify only over subsets present in the domain. The proposed power name uses an external indexing type. Sections 10.44–10.58 need one set collecting the finite ordinals. Transitivity alone cannot supply such a set. No existence of a transitive model follows from any of these calculations.

Sections 10.59–10.69 use positions indexed by an input slot and a refining condition. The existential specifying an output stays in the eligibility proof. The external choice of representatives and admission of the output tree in T are distinct. Neither gives a ground model the required internal definitions or bounds.

Sections 10.70–10.75 separate a set containing some witness for every eligible input from the full image. The example uses the finite ordinals and a relation accepting every output. Sections 10.76–10.89 use two spare registers to prove a forcing criterion for the Replacement formula. The criterion requires output closure and an adequate supply of filters.

Sections 10.90–10.110 treat Choice in its disjoint-family form. An external enumeration permits finite formulas testing minimality of an index. Search closure gives admission of one tree containing all successful slots. We have no general internal enumeration or derivation of search closure for a ground model. The leaf example satisfies this form of Choice independently of the search construction while its domain fails pairing.

Section 11.7 gives density along a prescribed branch. Section 11.14 explains why a requirement that is lost on refinement cannot simply be restricted to the image of the dense representation. Section 11.20 recovers the full filter by finite directedness. Section 11.26 combines two external lists in a single schedule. It does not derive countability of any particular model.

Sections 12.1–12.12 use compatibility in a preorder, not just order comparability. Section 12.17 allows a dense map between preorders without assuming injectivity. Sections 12.21–12.30 count only possible values whose check names are admitted. The closure and filter supply assumptions in 12.23–12.30 are explicit. The sequence of names, uncountability and cofinality tests are external. They are insufficient for an unrestricted preservation theorem about internal cardinals.

Sections 13.1–13.14 separate openness of the requests from existence of bounds in the ambient order. Statements about digit sequences do not establish that a given ground model contains the sequence. Sections 13.15–13.24 use both closure and the chain condition to produce the family of readings without assuming T countable. For the converse direction the catalogue includes refinements of the chosen maximal antichain.

Sections 14.1–14.17 use coordinatewise comparison. The exact equivalence in 14.13 is for the catalogue enlarged by first cylinders. The reading theorem in 14.19 works even for arbitrary selectors. Sections 14.21–14.30 allow additional second points to become available under strengthening. They keep the comparison in the second order fixed throughout. The result is a restricted two-step construction and does not cover arbitrary names for preorders.

Sections 15.1–15.12 establish the laws on subsets under inclusion. They do not install a global algebra instance. Sections 15.13–15.19 separate density and compatibility from order reflection. Section 15.26 assumes uniform supply and an on-domain assignment. Boolean values are defined by the forcing predicates, with their connective and quantifier laws proved afterward.

Sections 16.1–16.9 prove soundness for the stated rules. The two opposite readings in Sections 16.15–16.21 concern extensionality, the empty set and foundation. The completeness statement in 16.23 applies only within the indicated five formulas. In Sections 16.24–16.27 the closure assumptions concern the very same enumeration. No construction of such an enumeration follows from the countability argument.

Sections 16.28–16.34 give a distinct application without a roster. The whole domain is a predicate on the type of sets in universe zero. The transversal uses external choice. The reading proves consistency for the explicit rules and formulas in this volume, within the ambient theory of Lean. The last exercise shows why this does not supply the small family required by Section 16.27. Its proof even works when the selection predicate rejects every label.

The closure test in 16.26f gives countably many rows for a fixed enumeration. A different enumeration can change the input of an operation already tested. Sections 16.26g–16.26l distinguish one slot from the full table. Section 16.26m proves invariance of the power value under its hypotheses, while 16.26q gives different search values at one filter. Check the hypotheses of each statement before passing from equality of trees to equality of values.

The next construction would have to provide a single family satisfying the joint closure premise in 16.27. A construction using a transitive ground model would also need internal definitions and a proof that the required outputs belong to the model. Audit the unnumbered prose and solve the exercises independently before release.

## First-hit continuation

Sections 16.35–16.38 develop the finite probe construction and its converse. Section 16.39 transfers the criterion from values to names through the same range and acceptance predicate. Sections 16.40–16.42 test the criterion with a singleton and with infinitely many overlapping pairs. These examples apply to first-hit values in an externally indexed range. They do not discharge the simultaneous closure premise in Section 16.27.

| Sections | Development | Principal Lean declarations |
| --- | --- | --- |
| 16.35–16.36 | Track a prefix contribution and splice in a finite probe list | HitBefore, SelectedBefore, selected_before_agrees, first_before, insertProbes, insert_probes_spec |
| 16.37–16.39 | Transfer finite avoidance to omission and recover a certificate from the first occurrence of the omitted value | CanAvoid, probes_omit, omission_certificate, search_omit_iff |
| 16.40–16.42 | Contrast singleton obstructions with infinitely many overlapping pairs | search_unavoidable_iff, singleton_unavoidable, companionPairs, companion_pairs_branch, companion_pairs_no_certificate, zero_first_hit_of_companions |

## Stability for overlapping blocks

Section 16.43 characterizes possible appearance. Section 16.44 combines it with the omission test to characterize equality of the whole search value. Sections 16.45–16.47 treat finite companion families. The arbitrary-list example in Section 16.47 clarifies why the presence of companions matters. The separate-block criterion in Section 16.26u keeps its stated separation hypothesis. The stability criterion concerns evaluated searches for a fixed acceptance predicate. The simultaneous syntactic closure premise in Section 16.27 is separate.

| Sections | Development | Principal Lean declarations |
| --- | --- | --- |
| 16.43–16.44 | Distinguish a possible first hit from an unavoidable hit and test stability with a finite certificate | UnhitMember, search_possible_iff, search_member_is_listed, stable_iff_no_avoidable_unhit |
| 16.45–16.47 | Classify certificates for finite companion pairs and test the missing-companion case | finiteCompanionPairs, finite_companions_avoid_iff, finite_companions_unstable, missing_companion_first_hit |

## Searching the complete family of distinct pairs

| Section | Argument | Principal Lean declarations |
| --- | --- | --- |
| 16.48 | Restrict a finite avoidance certificate along inclusion and transfer unavoidable occurrence from an infinite companion family | restrict_avoidance, infinite_companions_are_unavoidable |
| 16.49 | Recover the range of an injective sequence as the set of first hits on all its distinct pairs | distinctIndexPairs, distinct_pairs_first_range |
| 16.50 | Exhibit stability for every prefix alongside an infinite family of intersecting branching blocks | stable_distinct_pairs |

The first direction of Section 16.49 reads a selected member from its witnessing pair. The other direction uses the distinct later companions of each fixed entry. The exercise applies this characterization to both lists with the same range of names. Its failure of separation is witnessed by two distinct blocks sharing the first value.

## Constructing a roster closed under local requests

| Section | Argument | Principal Lean declarations |
| --- | --- | --- |
| 16.51–16.52 | Establish hereditary countability at leaves, pairs and unions | CountablyBranching, leaf_countably_branching, pair_countably_branching, union_countably_branching |
| 16.53–16.53a | Count the slots of ordinal presentations and identify their values | indexedOrdinal, indexedCollector, indexedOrdinal_value, indexedCollector_value |
| 16.54–16.55 | Decode requests, lift entries to later stages and combine all the stages | localOutput, localStage_at, localStage_lifts, mem_localRoster |
| 16.55a–16.56 | Prove local closure and force pairing, union and infinity, including from the leaf seed | localRoster_closed, localRoster_forces, leafRoster_forces |

Retention preserves the same tree as the index changes. The proof of pairing brings the two inputs to the larger of their stages. The ordinal witness uses equality of evaluated sets, so that conclusion does not identify the two collector trees or supply the same-roster conditions of Section 16.27.

## Extending the roster for requests over its initial range

| Sections | Argument | Principal Lean declarations |
| --- | --- | --- |
| 16.57–16.58 | Count the slots and prove hereditary countability for the four remaining tree constructions | cut_countably_branching, power_countably_branching, search_countably_branching, output_countably_branching |
| 16.59–16.60 | Encode requests over the initial roster and place the exact output trees in a locally closed enlargement | initialRosterOutput, initialRosterSeeds, initial_output_mem, initial_roster_extension |
| 16.61–16.62 | Test root countability, value equality and the dependence of a quantified cut on its domain | one_slot_can_hide_uncountable_branching, repeatedLeaf_value, cut_changes_on_domain_extension |

The initial roster is held fixed when computing each request. The conclusion places those trees in an enlarged range. The last exercise exhibits a cut which actually changes when computed over a larger domain. It fixes the input and assignment and verifies child closure of both domains.

## Domain dependence and exact quantifier-free closure

| Sections | Argument | Principal Lean declarations |
| --- | --- | --- |
| 16.63–16.66 | Transfer forcing under inclusion with the correct sign, identify quantifier-free cut tables and compare evaluated cut values | DomainSign, forcing_domain_sign, forces_without_quantifiers, cut_without_quantifiers, cut_value_domain_sign |
| 16.67 | Hold an atomic test fixed while enlarging its witness domain and compute both output values | output_can_change_for_atomic_test |
| 16.68–16.69 | Iterate the roster enlargement, encode a stage and entry, and move all parameters of finite support to a common round | rosterRounds, round_range_mono, mem_limit_roster, limit_finite_bound |
| 16.70–16.71 | Close that final roster under its own exact quantifier-free cuts and the local operations | limit_roster_quantifier_free_cut, limit_roster_local_closure |
| 16.72–16.74 | Characterize all-formula forcing agreement by dense witness reflection, compare exact cut tables, and test the hypothesis on the gated-domain example | DirectWitnessReflection, DenseWitnessReflection, dense_reflection_iff_forcing_agrees, cut_eq_of_dense_reflection, reflection_fails_for_gated_domain |
| 16.75–16.77 | Enumerate ambient witnesses and cuts at each round, retain earlier names, and place finitely many relevant parameters in one round | ambientRosterOutput, ambient_request_mem, reflected_round_mono, mem_reflected_roster, reflected_assignment_at |
| 16.78–16.80 | Derive reflection at the same condition, local closure, and closure under exact quantified cuts on the final range | reflected_roster_direct, reflected_roster_locally_closed, reflected_roster_cut_closed |
| 16.81–16.85 | Move output positions to the ambient domain and recover the exact value-domain image, deriving Replacement when ambient outputs are admitted | outputPositionInAmbient, selected_ambient_output, ambient_output_image, replacement_of_ambient_outputs |
| 16.86–16.90 | Add ambient output requests in outer rounds, reflect witnesses at a successor and prove closure under the resulting names and children | outputReflectedRound, output_assignment_at, output_reflected_direct, output_reflected_outputs, output_reflected_children |
| 16.91–16.93 | Keep exact quantified cuts and force Separation and Replacement on the same roster | output_reflected_replacement, output_reflected_cuts, output_reflected_forces_schemes |
| 16.94–16.96 | Transfer the first-hit test to an earlier list by quantifier-free invariance and read the earlier search value in both directions | eval_without_quantifiers, first_test_truth_in_earlier_list, earlier_search_value |
| 16.97–16.99 | Locate a closed earlier range and an admitted search tree, then derive disjoint-block Choice on the final roster | output_reflected_search_witness, output_reflected_choice, output_reflected_forces_choice |
| 16.100–16.103 | Preserve the local closures, force the combined fragment and obtain one transitive reading and its consistency consequence | output_reflected_local_names, output_reflected_forces_local, RosterFixedPart, output_reflected_forces_theory, output_reflected_reading, output_reflected_consistency |
| 16.104–16.106 | Read exactly the intersections enumerated by an earlier power name and exhibit a missed subset | earlier_trim_value, earlier_power_membership, earlier_power_criterion, finite_ordinal_trim_gap |
| 16.107–16.110 | Build finite collections and admit the ambient powerset of every finite admitted value | insertionName, insertion_name_value, domain_insertion, finite_collection_admitted, finite_ambient_powerset, output_reflected_finite_power |
| 16.111–16.119 | Characterize relative powersets, exclude the ambient powerset at the indexed collector, and bound witnesses by a successor round | relativePower, power_witness_eq_relative, ambient_power_outside_countable_domain, roster_power_witness_bounds_subsets, no_roster_power_witness_of_round_diagonals |
| 16.120–16.127 | Compare countable ordinal domains and show the actual roster admits a subset missed by the successor | internal_power_iff_admitted_successor, ordinal_domain_reads_power_and_infinity, stopped_ordinal_domain_reads, combined_roster_successor_misses_subset |
| 16.128–16.131 | Characterize internal and forced Power by uniform round coverage | output_round_admits_earlier_power, roster_power_at_iff_round_bound, roster_no_power_at_iff_round_gaps, forces_power_iff_roster_round_bounds |
| 16.132–16.135 | Build admitted approximations and identify the relative powerset with their ambient union | roster_power_approximations, relative_power_eq_sUnion_of_cover, power_witness_of_approximation_collection, arbitrarily_late_approximation_escapes |
| 16.136–16.139 | Compare uniformly definable covers and round bounds | replacement_collects_ordinal_sequence, roster_round_bound_iff_definable_cover |
| 16.140–16.144 | Add the next diagonal to a separate local roster and rule out the power witness | diagonal_presented_value, diagonal_extension_step, diagonal_extension_no_collector_power, countable_transitive_local_model_without_power |
| 16.145–16.150 | Compare the ambient branching domain with the original roster at an indexed collector | countably_branching_value_members, branching_ambient_no_collector_power, reflected_value_truth, output_reflected_no_collector_power, original_nat_roster_has_round_gaps |
| 16.151–16.155 | Select distinct live slots at an infinite input, then classify power witnesses and successor-round coverage | infinite_value_distinct_live_slots, slot_branch_injective, branching_ambient_no_power_at_infinite, reflected_roster_power_iff_finite, reflected_roster_infinite_round_gaps |
| 16.156–16.159 | Contrast the positive and negative readings of Power and derive independence for sound proof systems | original_nat_roster_fails_power, original_nat_roster_forces_denial_of_power, ambient_roster_with_power, nat_roster_with_denial_of_power, roster_power_independence, roster_subtheory_power_independence |
| 16.160–16.161 | Exclude the literal power tree after every reindexing and identify a failed row | reindexed_collector_power_tree_missing, reindexed_collector_fails_coded_row, reindexed_nat_roster_fails_combined_closure |
| 16.162–16.166 | Construct the collapse and transport formula truth to its transitive range | membershipCollapse, membership_collapse_mem, membership_collapse_injective, membership_collapse_reflects, membership_collapse_transitive, membership_collapse_reads, membership_collapse_realizes |
| 16.167–16.175 | Reflect witnesses into a hull, take the first-position membership relation and collapse it | source_hull_reflects, source_hull_countable_transitive_reading, countable_transitive_fixed_theory_reading |
| 16.176–16.183 | Construct the coded roster, compute its value domain and distinguish semantic theory forcing from literal closure | coded_membership_value, coded_nat_forces_iff, exists_coded_nat_forces_theory, coded_nat_fixed_theory_without_fixed_closure |
| 16.184–16.187 | Test literal pair closure and the source-from-consistency premise | coded_nat_roster_not_pair_closed, fixed_theory_forced_without_pair_or_power_closure, assumption_rules_sound, assumption_consistent_without_reading |
| 16.188–16.193 | Identify literal trim and power templates and evaluate them over the source range | nat_trim_presentation, nat_power_presentation, nat_semantic_trim_value, nat_semantic_power_inside |
| 16.194–16.198 | Reserve indices, prove exact values and close the roster under children, trims and Power | power_template_roster_exact, power_template_roster_children, power_template_roster_trim, book_theory_has_power_closed_roster |
| 16.199–16.201 | Transfer the Separation test to every literal cut on the same roster | nat_roster_forcing_read, nat_cut_closed_of_trim_and_separation, book_theory_has_power_and_cut_closed_roster |
| 16.202–16.206 | Read ambient pairs and unions, present the templates, and preserve the admitted values of all stage entries | ambient_pair_admitted, ambient_union_admitted, coded_membership_countably_branching, saturated_stage_admitted |
| 16.207–16.210 | Obtain exact literal child, Pair, Union, Power and Cut closure on one roster for the displayed theory | saturated_roster_has_stage, saturated_roster_local_closures, saturated_roster_trim_and_power, book_theory_has_local_saturated_roster |
| 16.211–16.213 | Determine which literal presentations a search can see | first_in_is_first_occurrence, nat_search_presentation, literal_search_first_occurrence_congr |
| 16.214–16.219 | Reserve first occurrences and identify exact search admission, including the finite case | reserved_first_is_even, reserved_literal_search, finite_first_range_admitted, search_closed_admits_first_ranges |
| 16.220–16.225 | Admit literal search on the same roster under first-range admission, and compare the two profiles | reserved_stage_admitted, search_roster_with_cuts, reserved_first_ranges_inside_iff |
| 16.226–16.229 | Separate unique output values from the choice of literal witness tree | nat_replacement_admits_output_value, nat_output_witness_values_congr, nat_identity_output_distinct_choices |
| 16.230–16.233 | Fix the transitive seed in the collapse and admit the actual ordinal collector value | collapse_fixes_transitive_seed, book_reading_contains_ordinals, nat_collect_ord_value |
| 16.234–16.239 | Interleave literal collector names with the original basis and obtain the exact closure clauses with explicit hypotheses | interleaved_stage_admitted, interleaved_literal_collectors_fixed_closure, literal_collectors_branching_iff_at_zero |
| 16.240–16.242 | Enumerate distinct children through countable support and test the converse with repeated slots | countably_branching_has_name_support, child_requests_from_countable_support, repeated_leaf_has_name_support |
| 16.243–16.248 | Restrict support to admitted values, close supported constructors and assemble a common collector support | name_support_restrict_to_domain, semantic_power_has_name_support, literal_collectors_common_admitted_support |
| 16.249–16.253 | Enumerate literal child requests by support and preserve the source at every stage | supported_child_sequence_spec, support_request_value_inside, support_stage_admitted |
| 16.254–16.256 | Retain exact seeds and derive fixed and cut closure on a single reserved sequence | support_roster_domain_and_children, support_roster_templates, literal_collectors_supported_fixed_closure |
| 16.257–16.258 | Transport countable support by relabelling and reduce the exact collector condition to one guard | relabel_has_name_support, literal_collector_support_at_zero_iff |
| 16.259–16.263 | Compare representations of the same finite ordinal and isolate the zero-ordinal boundary case | support_test_two_injective, finite_ordinal_same_value_different_support, check_zero_has_name_support |
| 16.264 | Give the exact fixed and cut closure criterion for the prescribed reserved sequence | fixed_closure_reserved_profile_iff |

The dependence of an output on the witness domain is distinct from the forcing test for a fixed choice of name. The limit proof uses free-register agreement to change the assignment and quantifier-free invariance to change the domain. Both equalities are needed to identify the exact requested cut.

## Sources

- Paul J. Cohen, [The Independence of the Continuum Hypothesis](https://doi.org/10.1073/pnas.50.6.1143), *Proceedings of the National Academy of Sciences*, 50(6), 1143–1148 (1963). This primary reference supplies the historical context for the finite-condition constructions of Chapter 11.
- Paul J. Cohen, [The Independence of the Continuum Hypothesis, II](https://doi.org/10.1073/pnas.51.1.105), *Proceedings of the National Academy of Sciences*, 51(1), 105–110 (1964). This continuation is further reading for the full independence problem. Compare its historical scope with the conditional result stated precisely in Section 16.27.


- [Mathlib, operations on ZFSet](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Basic.lean) supplies the membership equivalences for powersets, separation, union and small ranges in Sections 16.29, 16.30 and 16.34. The transversal is obtained by separation from the union. No definability requirement for an image operation is needed.

- [Mathlib, elementary set operations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Basic.lean) supplies the inclusion and set distributivity lemmas used in Chapter 15. The regularization argument, cone representation and forcing calculations are developed here.

- [Mathlib, orders](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Basic.lean) provides the preorder pulled back by a function. Section 13.4 applies it to the constant map on two points. The product and subtype comparisons in Chapter 14 also use this file. The filtering, splitting and decoding arguments use earlier results in the text.

- [Mathlib, Zorn’s lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Zorn.lean) supplies the inclusion version with a prescribed seed in Section 12.9. The union of a chain and the argument for extending an antichain are proved here.
- [Mathlib, countability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Countable/Defs.lean) gives countability by injection, the enumeration of an inhabited countable type and the transfer along injective and surjective functions. Section 12.26 constructs the paired code explicitly.

- [Mathlib, list encodings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/List.lean) supplies the list instance in Section 9.37. The stack decoder and finite-assignment argument are proved in Sections 9.29–9.35.

- [Mathlib, ZFSet](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Basic.lean) supplies the quotient, membership and singleton lemmas for 6.22–7.15.

- [Mathlib, W types](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/W/Basic.lean) supplies the dependent family of children and the recursion used in 6.4 and 6.10.
- [Mathlib, pre-sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/PSet.lean) defines equivalence of presentations, membership and extensionality, used in 6.1–6.9.
- [Mathlib, Order.Ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Ideal.lean) supplies the opposite order convention and cofinal ideal lemma in 3.10. The argument for strings in Chapter 2 explicitly constructs the branch.
- [Asaf Karagila, Lecture Notes on Forcing and Symmetric Extensions](https://karagila.org/files/Forcing-2023.pdf) provides context on names and on Cohen forcing in Sections 2 and 3.
- [Catalogue attribution](../../../library/ATTRIBUTION.md) covers the title, prerequisites and reading metadata. The exposition and exercises in this draft are original.
