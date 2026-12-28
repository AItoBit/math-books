# Proof correspondence inventory

This inventory covers named theorems in the opening manuscript. The section column identifies the accompanying prose and the source link identifies the formal declaration. Each listed declaration was found in both preview exports. Lean 4.36.0 checked the manuscript with Verso enabled and warnings treated as errors.

## Scope of this check

Declaration presence and kernel checks do not establish that every written argument is represented or that every prose statement has exactly the same hypotheses. The four declarations added here were checked directly against their accompanying text, including the second part of the isolated-vertex exercise. The earlier prose still needs a statement-by-statement coverage review, as do the separate study edition and its exercises. The opening manuscript and the study edition do not constitute a complete proof-by-proof edition of the volume.

| Prose section | Lean declaration | Standard axioms |
| --- | --- | --- |
| From atomic observations to formulas | [`quantifierFree_iff`](../../../MathBooks/ModelTheory.lean#L91) | None |
| The boundary at existential quantifiers | [`source_has_no_successor`](../../../MathBooks/ModelTheory.lean#L139) | None |
| The boundary at existential quantifiers | [`image_has_successor`](../../../MathBooks/ModelTheory.lean#L144) | propext |
| The boundary at existential quantifiers | [`exists_forward`](../../../MathBooks/ModelTheory.lean#L148) | None |
| The boundary at existential quantifiers | [`exists_iff_of_surjective`](../../../MathBooks/ModelTheory.lean#L155) | None |
| Binding and the semantics of first-order formulas | [`map_extend`](../../../MathBooks/ModelTheory.lean#L213) | Quot.sound |
| Isomorphism invariance | [`firstOrder_iff_of_surjective`](../../../MathBooks/ModelTheory.lean#L237) | Quot.sound |
| Elementary embeddings and a graph-theoretic test | [`Embedding.isElementary_of_surjective`](../../../MathBooks/ModelTheory.lean#L299) | Quot.sound |
| Elementary embeddings and a graph-theoretic test | [`isolatedIntoArrow_not_elementary`](../../../MathBooks/ModelTheory.lean#L306) | propext |
| Elementary embeddings and a graph-theoretic test | [`false_has_no_incoming_edge`](../../../MathBooks/ModelTheory.lean#L311) | None |
| Composing elementary embeddings | [`Embedding.isElementary_comp`](../../../MathBooks/ModelTheory.lean#L333) | None |
| Composing elementary embeddings | [`Embedding.isElementary_of_comp`](../../../MathBooks/ModelTheory.lean#L352) | None |
| The witness test for elementarity | [`Embedding.isElementary_iff_witnessClosed`](../../../MathBooks/ModelTheory.lean#L407) | Classical.choice, Quot.sound, propext |
| Worked exercise: apply the witness test directly | [`isolatedIntoArrow_not_witnessClosed`](../../../MathBooks/ModelTheory.lean#L473) | propext |
| A formula uses only finitely many parameters | [`extend_agree_below`](../../../MathBooks/ModelTheory.lean#L522) | Quot.sound, propext |
| A formula uses only finitely many parameters | [`FirstOrder.eval_iff_of_agree_below`](../../../MathBooks/ModelTheory.lean#L530) | Quot.sound, propext |
| A formula uses only finitely many parameters | [`exists_edge_ignores_assignment`](../../../MathBooks/ModelTheory.lean#L574) | Quot.sound, propext |
| Naming all the vertices | [`FirstOrder.eval_avoids_iff`](../../../MathBooks/ModelTheory.lean#L622) | Quot.sound, propext |
| Why a finite graph has no proper elementary extension | [`Embedding.surjective_of_finite_source`](../../../MathBooks/ModelTheory.lean#L664) | Classical.choice, Quot.sound, propext |
| Why a finite graph has no proper elementary extension | [`Embedding.elementary_iff_surjective_of_finite_source`](../../../MathBooks/ModelTheory.lean#L702) | Classical.choice, Quot.sound, propext |
| Why a finite graph has no proper elementary extension | [`arrowIntoLarger_not_elementary`](../../../MathBooks/ModelTheory.lean#L729) | Classical.choice, Quot.sound, propext |
| Back and forth | [`atomicAgreement_of_backAndForth`](../../../MathBooks/ModelTheory.lean#L785) | None |
| Back and forth | [`FirstOrder.eval_iff_of_backAndForth`](../../../MathBooks/ModelTheory.lean#L809) | propext |
| Back and forth | [`isolated_arrow_round_zero`](../../../MathBooks/ModelTheory.lean#L860) | None |
| Back and forth | [`isolated_arrow_not_round_one`](../../../MathBooks/ModelTheory.lean#L867) | propext |
| Back and forth | [`BackAndForth.weaken`](../../../MathBooks/ModelTheory.lean#L886) | None |
| Transporting the value of a term | [`Term.eval_map`](../../../MathBooks/ModelTheory.lean#L976) | Quot.sound |
| Atomic truth and injectivity | [`Atomic.eval_iff`](../../../MathBooks/ModelTheory.lean#L1016) | Quot.sound |
| Atomic truth and injectivity | [`collapse_changes_atomic_truth`](../../../MathBooks/ModelTheory.lean#L1063) | None |
| Truth transported by an isomorphism | [`LanguageFormula.eval_iff_of_isomorphism`](../../../MathBooks/ModelTheory.lean#L1143) | Quot.sound |
| Worked exercise: a sentence that counts to two | [`hasTwoElements_bool`](../../../MathBooks/ModelTheory.lean#L1205) | None |
| Worked exercise: a sentence that counts to two | [`not_hasTwoElements_unit`](../../../MathBooks/ModelTheory.lean#L1212) | None |
| Worked exercise: a sentence that counts to two | [`hasTwoElements_eval_iff`](../../../MathBooks/ModelTheory.lean#L1220) | None |
| Two sentences that test the semantics | [`vertexSentence_holds_iff`](../../../MathBooks/ModelTheory.lean#L1285) | propext |
| Two sentences that test the semantics | [`loopSentence_holds_iff`](../../../MathBooks/ModelTheory.lean#L1289) | propext |
| Models and semantic consequence | [`loop_entails_vertex`](../../../MathBooks/ModelTheory.lean#L1318) | propext |
| Models and semantic consequence | [`vertex_does_not_entail_loop`](../../../MathBooks/ModelTheory.lean#L1324) | propext |
| Adding assumptions and discharging them | [`graphEntails_mono`](../../../MathBooks/ModelTheory.lean#L1350) | propext |
| Adding assumptions and discharging them | [`graphEntails_cut`](../../../MathBooks/ModelTheory.lean#L1356) | propext |
| The semantic deduction theorem | [`graphConditional_holds_iff`](../../../MathBooks/ModelTheory.lean#L1381) | Classical.choice, Quot.sound, propext |
| The semantic deduction theorem | [`graphEntails_deduction`](../../../MathBooks/ModelTheory.lean#L1387) | Classical.choice, Quot.sound, propext |
| The semantic deduction theorem | [`loop_conditional_valid`](../../../MathBooks/ModelTheory.lean#L1413) | Classical.choice, Quot.sound, propext |
| Finding countermodels by adding a negation | [`graphEntails_iff_unsatisfiable_negation`](../../../MathBooks/ModelTheory.lean#L1450) | Classical.choice, Quot.sound, propext |
| Finding countermodels by adding a negation | [`vertex_and_no_loop_satisfiable`](../../../MathBooks/ModelTheory.lean#L1482) | propext |
| Finding countermodels by adding a negation | [`isolated_refutes_every_vertex_has_loop`](../../../MathBooks/ModelTheory.lean#L1492) | propext |
| Transporting theories along graph isomorphisms | [`map_scoped_extend`](../../../MathBooks/ModelTheory.lean#L1529) | Quot.sound, propext |
| Transporting theories along graph isomorphisms | [`ScopedGraphFormula.eval_iff_of_surjective`](../../../MathBooks/ModelTheory.lean#L1537) | Quot.sound, propext |
| Transporting theories along graph isomorphisms | [`graphSentence_holds_iff_of_surjective`](../../../MathBooks/ModelTheory.lean#L1569) | Quot.sound, propext |
| Transporting theories along graph isomorphisms | [`graphModels_iff_of_surjective`](../../../MathBooks/ModelTheory.lean#L1580) | Quot.sound, propext |
| Transporting theories along graph isomorphisms | [`graphEntails_refuted_at_isomorphic_copy`](../../../MathBooks/ModelTheory.lean#L1602) | Quot.sound, propext |
| Which sentences survive an embedding? | [`ScopedGraphFormula.QuantifierFree.eval_iff_embedding`](../../../MathBooks/ModelTheory.lean#L1647) | propext |
| Existential truth moves to the larger graph | [`ScopedGraphFormula.Existential.eval_of_embedding`](../../../MathBooks/ModelTheory.lean#L1680) | Quot.sound, propext |
| Universal truth moves to the smaller graph | [`ScopedGraphFormula.eval_all_iff`](../../../MathBooks/ModelTheory.lean#L1714) | Classical.choice, Quot.sound, propext |
| Universal truth moves to the smaller graph | [`ScopedGraphFormula.Universal.eval_of_embedding`](../../../MathBooks/ModelTheory.lean#L1728) | Classical.choice, Quot.sound, propext |
| Universal truth moves to the smaller graph | [`graphModels_of_embedding_of_universal`](../../../MathBooks/ModelTheory.lean#L1751) | Classical.choice, Quot.sound, propext |
| Exercises and solutions | [`someEdge_exists_only_in_arrow`](../../../MathBooks/ModelTheory.lean#L1793) | propext |
| Exercises and solutions | [`noEdges_holds_only_in_isolated`](../../../MathBooks/ModelTheory.lean#L1800) | Classical.choice, Quot.sound, propext |
| Negating a quantifier prefix | [`ScopedGraphFormula.Existential.negation_universal`](../../../MathBooks/ModelTheory.lean#L1843) | Classical.choice, Quot.sound, propext |
| Negating a quantifier prefix | [`ScopedGraphFormula.Universal.negation_existential`](../../../MathBooks/ModelTheory.lean#L1877) | Classical.choice, Quot.sound, propext |
| Negating a quantifier prefix | [`noEdges_holds_iff_not_someEdge`](../../../MathBooks/ModelTheory.lean#L1912) | Classical.choice, Quot.sound, propext |
