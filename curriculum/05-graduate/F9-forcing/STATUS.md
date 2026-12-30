# F9 · Working edition

## Baseline and scope

The initial catalogue at 58438f53 listed F9 under Graduate, Foundations, Step 1. Its prerequisites are F2 (Logic) and G1 (Topology). Only the topic card existed. The target is 510 print pages. This draft reaches Section 8.42. Questions of relative consistency remain open in the manuscript. The separate F8 study edition is unchanged.

## Proposed allocation

The following is a planning budget. It includes proofs, Lean listings, exercises and solutions. Rebalance it as the mathematics develops. The current book has no claim to full coverage.

| Part | Prerequisites | Outcome | Target pages |
| --- | --- | --- | ---: |
| Front matter | F2, G1 | Notation and reading routes | 8 |
| 1. Finite information | Front matter | Identify exactly which bits are decided | 14 |
| 2. Meeting countably many requests | 1 | Construct a branch and its filter | 18 |
| 3. Recovering a branch from a filter | 1–2 | Prove representation and dualize the order | 19 |
| 4. External enumerations | 3 | Separate the ambient count from the model's count | 24 |
| 5. Local density and dense embeddings | 3–4 | Transport filters and interpret bounded searches | 29 |
| 6. Names and well-founded recursion | 4–5 | Build the hierarchy and evaluate names | 34 |
| 7. Check names and the generic object | 6 | Recover check values and the tagged generic filter | 24 |
| 8. Atomic forcing | 5–7 | Prove atomic truth and the fixed-condition criteria | 42 |
| 9. Formulas and the forcing theorem | 8 | Relate truth and forcing with precise hypotheses | 42 |
| 10. Preservation of axioms | 9 | Verify the extension axiom by axiom | 42 |
| 11. Cohen forcing | 5, 9–10 | Connect strings, finite maps and new reals | 28 |
| 12. Chain conditions | 9–11 | Bound antichains and prove preservation | 30 |
| 13. Closed forcing | 9–10 | Build lower bounds and control sequences | 26 |
| 14. Products and iterations | 9–13 | Factor a generic extension | 36 |
| 15. Boolean completions | 5, 8–9 | Compare Boolean values and conditions | 32 |
| 16. Relative consistency | 10–15 | State the metatheory and prove scoped applications | 30 |
| Appendices and indexes | All | Audit, references and dependency maps | 32 |
| **Total** | | | **510** |

## Actual print allocation

This draft has 163 rendered pages. Pages 1–6 give the opening guide and contents, pages 7–162 contain the following sections, and page 163 gives conventions and sources. Chapters 5 and 8 now need 29 and 42 pages, respectively. Their increased budgets come from Chapters 1–3. This leaves the overall target unchanged.

| Chapter | Printed pages | Sections | Exercises |
| --- | ---: | ---: | ---: |
| 1 | 7–15 | 9 | 2 |
| 2 | 16–25 | 10 | 3 |
| 3 | 26–35 | 10 | 2 |
| 4 | 36–48 | 13 | 3 |
| 5 | 49–77 | 29 | 6 |
| 6 | 78–105 | 28 | 5 |
| 7 | 106–120 | 15 | 4 |
| 8 | 121–162 | 42 | 13 |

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

The thirty-eight exercises in Sections 1.8, 1.9, 2.2, 2.8, 2.10, 3.5, 3.7, 4.5, 4.9, 4.12, 5.5, 5.8, 5.13, 5.16, 5.23, 5.28, 6.8, 6.9, 6.13, 6.20, 6.28, 7.4, 7.8, 7.14, 7.15, 8.4, 8.8, 8.10, 8.13, 8.15, 8.17, 8.22, 8.26, 8.29, 8.34, 8.36, 8.39 and 8.42 have two hints, an English solution and a Lean solution. Section 4.10 finishes the proof for 4.9. The [obligation ledger](../../../library/05-graduate/foundations/F9/draft/obligations.tsv) names 320 tasks in the current text. The 353 declarations are a separate count. See [review notes](REVIEW.md) for limitations.

Chapter 5 uses explicit order arguments. Sections 5.1–5.8 only require a preorder. The counterexamples use the natural numbers with both order conventions. The existence result in 5.18 assumes an encoding for target conditions. It gives no enumeration of the power set of the preorder.

## Scope and next result

The value in 6.22 is the equivalence class of the display in 6.4. The trees have small slot types. The equations for these external sets leave the internal hierarchy of names open. Section 7.15 concerns an external list. Section 8.31 proves both directions of atomic truth in a fixed generic filter. Sections 8.35–8.38 use the additional hypothesis of enough filters through every condition. In 8.33 an externally indexed range of names and external encodings of the indices and conditions suffice. These hypotheses do not imply that the entire universe of names admits such an encoding.

Next define formula syntax and semantics for a specified domain of names. Begin with conjunction and negation. Prove persistence and the dense decision lemma before attempting quantifiers. State all additional genericity requirements and keep the distinction between an external domain and a model of set theory.

## Sources

- [Mathlib, ZFSet](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Basic.lean) supplies the quotient, membership and singleton lemmas for 6.22–7.15.

- [Mathlib, W types](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/W/Basic.lean) supplies the dependent family of children and the recursion used in 6.4 and 6.10.
- [Mathlib, pre-sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/PSet.lean) defines equivalence of presentations, membership and extensionality, used in 6.1–6.9.
- [Mathlib, Order.Ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Ideal.lean) supplies the opposite order convention and cofinal ideal lemma in 3.10. The argument for strings in Chapter 2 explicitly constructs the branch.
- [Asaf Karagila, Lecture Notes on Forcing and Symmetric Extensions](https://karagila.org/files/Forcing-2023.pdf) provides context on names and on Cohen forcing in Sections 2 and 3.
- [Catalogue attribution](../../../library/ATTRIBUTION.md) covers the title, prerequisites and reading metadata. The exposition and exercises in this draft are original.
