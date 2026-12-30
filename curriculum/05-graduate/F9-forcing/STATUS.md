# F9 · Working edition

## Baseline and scope

The initial catalogue at 58438f53 listed F9 under Graduate, Foundations, Step 1. Its prerequisites are F2 (Logic) and G1 (Topology). Only the topic card existed. The target is 510 print pages. This is a draft with five opening chapters, not a result about the consistency of set theory. The separate F8 study edition is unchanged.

## Proposed allocation

The following is a planning budget. It includes proofs, Lean listings, exercises and solutions. Rebalance it as the mathematics develops. The current book has no claim to full coverage.

| Part | Prerequisites | Outcome | Target pages |
| --- | --- | --- | ---: |
| Front matter | F2, G1 | Notation and reading routes | 8 |
| 1. Finite information | Front matter | Identify exactly which bits are decided | 18 |
| 2. Meeting countably many requests | 1 | Construct a branch and its filter | 22 |
| 3. Recovering a branch from a filter | 1–2 | Prove representation and dualize the order | 22 |
| 4. External enumerations | 3 | Separate the ambient count from the model's count | 24 |
| 5. Local density and dense embeddings | 3–4 | Transport filters along dense maps | 26 |
| 6. Names and well-founded recursion | 4 | Build the hierarchy and evaluate names | 34 |
| 7. Check names and the generic object | 6 | Recover the old universe and the generic filter | 24 |
| 8. Atomic forcing | 5–7 | Organize the simultaneous induction | 34 |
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

The fourteen exercises in Sections 1.8, 1.9, 2.2, 2.8, 2.10, 3.5, 3.7, 4.5, 4.9, 4.12, 5.5, 5.8, 5.13 and 5.16 have two hints, an English solution and a Lean solution. Section 4.10 finishes the proof for 4.9. The [obligation ledger](../../../library/05-graduate/foundations/F9/draft/obligations.tsv) names 123 tasks in the current text. The 165 declarations are a separate count. See [review notes](REVIEW.md) for limitations.

The last chapter uses its own explicit order arguments. Sections 5.1–5.8 only require a preorder. The counterexamples use the natural numbers with both order conventions. The existence result in 5.18 assumes an encoding for target conditions. It gives no enumeration of the power set of the preorder.

## Sources

- [Mathlib, Order.Ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Ideal.lean) supplies the opposite order convention and cofinal ideal lemma in 3.10. The argument for strings in Chapter 2 explicitly constructs the branch.
- [Asaf Karagila, Lecture Notes on Forcing and Symmetric Extensions](https://karagila.org/files/Forcing-2023.pdf) provides context on names and on Cohen forcing in Sections 2 and 3.
- [Catalogue attribution](../../../library/ATTRIBUTION.md) covers the title, prerequisites and reading metadata. The exposition and exercises in this draft are original.
