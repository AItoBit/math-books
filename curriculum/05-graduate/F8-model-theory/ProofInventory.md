# Proof correspondence inventory

This inventory covers named theorems in the opening manuscript. The section column identifies the accompanying prose and the source link identifies the formal declaration. Each listed declaration was found in both preview exports. Lean 4.36.0 checked the manuscript with Verso enabled and warnings treated as errors.

## Scope of this check

Declaration presence and kernel checks do not establish that every written argument is represented or that every prose statement has exactly the same hypotheses. The homomorphism preservation theorem, its closed-sentence corollary and both new exercises were matched to their prose statements. Earlier checks also matched the embedding preservation examples, quantifier duality, and the isolated-vertex exercise. The earlier prose still needs a statement-by-statement coverage review, as do the separate study edition and its exercises. The opening manuscript and the study edition do not constitute a complete proof-by-proof edition of the volume.

| Prose section | Lean declaration | Standard axioms |
| --- | --- | --- |
| What does an embedding preserve? | [`identity_preserves_edges_without_reflecting`](../../../MathBooks/ModelTheory.lean#L61) | None |
| From atomic observations to formulas | [`quantifierFree_iff`](../../../MathBooks/ModelTheory.lean#L115) | None |
| The boundary at existential quantifiers | [`source_has_no_successor`](../../../MathBooks/ModelTheory.lean#L159) | None |
| The boundary at existential quantifiers | [`image_has_successor`](../../../MathBooks/ModelTheory.lean#L164) | propext |
| The boundary at existential quantifiers | [`exists_forward`](../../../MathBooks/ModelTheory.lean#L168) | None |
| The boundary at existential quantifiers | [`exists_iff_of_surjective`](../../../MathBooks/ModelTheory.lean#L175) | None |
| Binding and the semantics of first-order formulas | [`map_extend`](../../../MathBooks/ModelTheory.lean#L233) | Quot.sound |
| Isomorphism invariance | [`firstOrder_iff_of_surjective`](../../../MathBooks/ModelTheory.lean#L257) | Quot.sound |
| Elementary embeddings and a graph-theoretic test | [`Embedding.isElementary_of_surjective`](../../../MathBooks/ModelTheory.lean#L319) | Quot.sound |
| Elementary embeddings and a graph-theoretic test | [`isolatedIntoArrow_not_elementary`](../../../MathBooks/ModelTheory.lean#L326) | propext |
| Elementary embeddings and a graph-theoretic test | [`false_has_no_incoming_edge`](../../../MathBooks/ModelTheory.lean#L331) | None |
| Composing elementary embeddings | [`Embedding.isElementary_comp`](../../../MathBooks/ModelTheory.lean#L353) | None |
| Composing elementary embeddings | [`Embedding.isElementary_of_comp`](../../../MathBooks/ModelTheory.lean#L372) | None |
| The witness test for elementarity | [`Embedding.isElementary_iff_witnessClosed`](../../../MathBooks/ModelTheory.lean#L427) | Classical.choice, Quot.sound, propext |
| Worked exercise: apply the witness test directly | [`isolatedIntoArrow_not_witnessClosed`](../../../MathBooks/ModelTheory.lean#L493) | propext |
| A formula uses only finitely many parameters | [`extend_agree_below`](../../../MathBooks/ModelTheory.lean#L542) | Quot.sound, propext |
| A formula uses only finitely many parameters | [`FirstOrder.eval_iff_of_agree_below`](../../../MathBooks/ModelTheory.lean#L550) | Quot.sound, propext |
| A formula uses only finitely many parameters | [`exists_edge_ignores_assignment`](../../../MathBooks/ModelTheory.lean#L594) | Quot.sound, propext |
| Naming all the vertices | [`FirstOrder.eval_avoids_iff`](../../../MathBooks/ModelTheory.lean#L642) | Quot.sound, propext |
| Why a finite graph has no proper elementary extension | [`Embedding.surjective_of_finite_source`](../../../MathBooks/ModelTheory.lean#L684) | Classical.choice, Quot.sound, propext |
| Why a finite graph has no proper elementary extension | [`Embedding.elementary_iff_surjective_of_finite_source`](../../../MathBooks/ModelTheory.lean#L722) | Classical.choice, Quot.sound, propext |
| Why a finite graph has no proper elementary extension | [`arrowIntoLarger_not_elementary`](../../../MathBooks/ModelTheory.lean#L749) | Classical.choice, Quot.sound, propext |
| Back and forth | [`atomicAgreement_of_backAndForth`](../../../MathBooks/ModelTheory.lean#L805) | None |
| Back and forth | [`FirstOrder.eval_iff_of_backAndForth`](../../../MathBooks/ModelTheory.lean#L829) | propext |
| Back and forth | [`isolated_arrow_round_zero`](../../../MathBooks/ModelTheory.lean#L880) | None |
| Back and forth | [`isolated_arrow_not_round_one`](../../../MathBooks/ModelTheory.lean#L887) | propext |
| Back and forth | [`BackAndForth.weaken`](../../../MathBooks/ModelTheory.lean#L906) | None |
| Transporting the value of a term | [`Term.eval_map`](../../../MathBooks/ModelTheory.lean#L996) | Quot.sound |
| Atomic truth and injectivity | [`Atomic.eval_iff`](../../../MathBooks/ModelTheory.lean#L1036) | Quot.sound |
| Atomic truth and injectivity | [`collapse_changes_atomic_truth`](../../../MathBooks/ModelTheory.lean#L1083) | None |
| Truth transported by an isomorphism | [`LanguageFormula.eval_iff_of_isomorphism`](../../../MathBooks/ModelTheory.lean#L1163) | Quot.sound |
| Worked exercise: a sentence that counts to two | [`hasTwoElements_bool`](../../../MathBooks/ModelTheory.lean#L1225) | None |
| Worked exercise: a sentence that counts to two | [`not_hasTwoElements_unit`](../../../MathBooks/ModelTheory.lean#L1232) | None |
| Worked exercise: a sentence that counts to two | [`hasTwoElements_eval_iff`](../../../MathBooks/ModelTheory.lean#L1240) | None |
| Two sentences that test the semantics | [`vertexSentence_holds_iff`](../../../MathBooks/ModelTheory.lean#L1305) | propext |
| Two sentences that test the semantics | [`loopSentence_holds_iff`](../../../MathBooks/ModelTheory.lean#L1309) | propext |
| Models and semantic consequence | [`loop_entails_vertex`](../../../MathBooks/ModelTheory.lean#L1338) | propext |
| Models and semantic consequence | [`vertex_does_not_entail_loop`](../../../MathBooks/ModelTheory.lean#L1344) | propext |
| Adding assumptions and discharging them | [`graphEntails_mono`](../../../MathBooks/ModelTheory.lean#L1370) | propext |
| Adding assumptions and discharging them | [`graphEntails_cut`](../../../MathBooks/ModelTheory.lean#L1376) | propext |
| The semantic deduction theorem | [`graphConditional_holds_iff`](../../../MathBooks/ModelTheory.lean#L1401) | Classical.choice, Quot.sound, propext |
| The semantic deduction theorem | [`graphEntails_deduction`](../../../MathBooks/ModelTheory.lean#L1407) | Classical.choice, Quot.sound, propext |
| The semantic deduction theorem | [`loop_conditional_valid`](../../../MathBooks/ModelTheory.lean#L1433) | Classical.choice, Quot.sound, propext |
| Finding countermodels by adding a negation | [`graphEntails_iff_unsatisfiable_negation`](../../../MathBooks/ModelTheory.lean#L1470) | Classical.choice, Quot.sound, propext |
| Finding countermodels by adding a negation | [`vertex_and_no_loop_satisfiable`](../../../MathBooks/ModelTheory.lean#L1502) | propext |
| Finding countermodels by adding a negation | [`isolated_refutes_every_vertex_has_loop`](../../../MathBooks/ModelTheory.lean#L1512) | propext |
| Transporting theories along graph isomorphisms | [`map_scoped_extend`](../../../MathBooks/ModelTheory.lean#L1549) | Quot.sound, propext |
| Transporting theories along graph isomorphisms | [`ScopedGraphFormula.eval_iff_of_surjective`](../../../MathBooks/ModelTheory.lean#L1557) | Quot.sound, propext |
| Transporting theories along graph isomorphisms | [`graphSentence_holds_iff_of_surjective`](../../../MathBooks/ModelTheory.lean#L1589) | Quot.sound, propext |
| Transporting theories along graph isomorphisms | [`graphModels_iff_of_surjective`](../../../MathBooks/ModelTheory.lean#L1600) | Quot.sound, propext |
| Transporting theories along graph isomorphisms | [`graphEntails_refuted_at_isomorphic_copy`](../../../MathBooks/ModelTheory.lean#L1622) | Quot.sound, propext |
| Which sentences survive an embedding? | [`ScopedGraphFormula.QuantifierFree.eval_iff_embedding`](../../../MathBooks/ModelTheory.lean#L1667) | propext |
| Existential truth moves to the larger graph | [`ScopedGraphFormula.Existential.eval_of_embedding`](../../../MathBooks/ModelTheory.lean#L1700) | Quot.sound, propext |
| Universal truth moves to the smaller graph | [`ScopedGraphFormula.eval_all_iff`](../../../MathBooks/ModelTheory.lean#L1734) | Classical.choice, Quot.sound, propext |
| Universal truth moves to the smaller graph | [`ScopedGraphFormula.Universal.eval_of_embedding`](../../../MathBooks/ModelTheory.lean#L1748) | Classical.choice, Quot.sound, propext |
| Universal truth moves to the smaller graph | [`graphModels_of_embedding_of_universal`](../../../MathBooks/ModelTheory.lean#L1771) | Classical.choice, Quot.sound, propext |
| Exercises and solutions | [`someEdge_exists_only_in_arrow`](../../../MathBooks/ModelTheory.lean#L1813) | propext |
| Exercises and solutions | [`noEdges_holds_only_in_isolated`](../../../MathBooks/ModelTheory.lean#L1820) | Classical.choice, Quot.sound, propext |
| Negating a quantifier prefix | [`ScopedGraphFormula.Existential.negation_universal`](../../../MathBooks/ModelTheory.lean#L1863) | Classical.choice, Quot.sound, propext |
| Negating a quantifier prefix | [`ScopedGraphFormula.Universal.negation_existential`](../../../MathBooks/ModelTheory.lean#L1897) | Classical.choice, Quot.sound, propext |
| Negating a quantifier prefix | [`noEdges_holds_iff_not_someEdge`](../../../MathBooks/ModelTheory.lean#L1932) | Classical.choice, Quot.sound, propext |
| When quantifiers alternate | [`everyVertexHasSuccessor_holds_iff`](../../../MathBooks/ModelTheory.lean#L1963) | Classical.choice, Quot.sound, propext |
| Truth can fail when the graph grows | [`successor_truth_can_fail_in_extension`](../../../MathBooks/ModelTheory.lean#L1992) | Classical.choice, Quot.sound, propext |
| Exercise: truth can fail when the graph shrinks | [`successor_truth_can_fail_in_subgraph`](../../../MathBooks/ModelTheory.lean#L2029) | Classical.choice, Quot.sound, propext |
| Positive existential formulas | [`ScopedGraphFormula.PositiveExistential.eval_of_hom`](../../../MathBooks/ModelTheory.lean#L2099) | Quot.sound, propext |
| Positive existential formulas | [`GraphSentence.holds_of_hom_of_positiveExistential`](../../../MathBooks/ModelTheory.lean#L2124) | Quot.sound, propext |
| Exercises and solutions | [`twoEdgeWalk_holds_of_hom`](../../../MathBooks/ModelTheory.lean#L2154) | Quot.sound, propext |
| Exercises and solutions | [`loop_truth_need_not_reflect_along_hom`](../../../MathBooks/ModelTheory.lean#L2176) | propext |
