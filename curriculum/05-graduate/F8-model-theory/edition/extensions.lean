/-!
# Three arguments to keep at hand

## Where compactness enters a proof

Suppose the observations on a class of structures force a conclusion. How much of that evidence does a proof actually need? In the elementary example of transitivity, two edges and the transitivity law already force the third edge. An infinite theory offers no such obvious stopping point.

Call a family of requirements finitely satisfiable if every finite list of requirements has a common model. Here a requirement is represented by its truth predicate on a type of models. This suppresses syntax, so the compactness assumption below is essential. For arbitrary predicates compactness can fail. On the natural numbers require the chosen number to exceed each given bound. Every finite list has a solution. The whole family has none.

The following finite consequence lemma assumes compactness for failures of the proposed conclusion. In a first-order setting the failure is expressed by the negation of a sentence. Apply compactness to the theory together with that negation. The full first-order compactness theorem appears in the accompanying Satisfiability development.

**Proof.** Suppose that no finite list suffices. For any proposed list there must be a model satisfying the list and falsifying the conclusion, since otherwise that list would suffice. Compactness yields a single countermodel meeting all requirements. This contradicts the stated consequence.
-/

namespace ModelTheoryWorkshop

theorem finiteEvidence {M I : Type} (req : I → M → Prop) (goal : M → Prop)
    (compact :
      (∀ s : List I, ∃ m, (∀ i ∈ s, req i m) ∧ ¬ goal m) →
      ∃ m, (∀ i, req i m) ∧ ¬ goal m)
    (forced : ∀ m, (∀ i, req i m) → goal m) :
    ∃ s : List I, ∀ m, (∀ i ∈ s, req i m) → goal m := by
  apply Classical.byContradiction
  intro fail
  have localFailure : ∀ s : List I, ∃ m, (∀ i ∈ s, req i m) ∧ ¬ goal m := by
    intro s
    apply Classical.byContradiction
    intro none
    apply fail
    refine ⟨s, ?_⟩
    intro m hm
    exact Classical.byContradiction (fun bad => none ⟨m, hm, bad⟩)
  obtain ⟨m, hm, bad⟩ := compact localFailure
  exact bad (forced m hm)

/-!
## Eliminating a point between bounds

Consider a dense strict linear order without endpoints. Density means that whenever a is below b, some point lies strictly between them. A strict order is transitive and irreflexive. Linearity makes distinct elements comparable. The endpoint condition means there is a point on either side of each element.

For example, a point above both 2 and 5 but below 6 exists in the rational order. The midpoint of 5 and 6 works. The integers show why the density assumption is important. They satisfy both required comparisons with 6 yet leave no room for the new point.

**Elimination step.** A witness above a and b and below c exists exactly when both a and b are below c. Transitivity gives necessity. Conversely compare a and b. Choose a point between the larger lower bound and c, then use transitivity for the smaller bound. If the bounds coincide, use density once. This proof only uses the displayed properties.
-/

theorem eliminateInterval {A : Type} (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (a b c : A) :
    (∃ z, r a z ∧ r b z ∧ r z c) ↔ r a c ∧ r b c := by
  constructor
  · rintro ⟨z, ha, hb, hc⟩
    exact ⟨step a z c ha hc, step b z c hb hc⟩
  · rintro ⟨ha, hb⟩
    rcases linear a b with h | e | h
    · obtain ⟨z, hz, hc⟩ := dense b c hb
      exact ⟨z, step a b z h hz, hz, hc⟩
    · subst b
      obtain ⟨z, hz, hc⟩ := dense a c ha
      exact ⟨z, hz, hz, hc⟩
    · obtain ⟨z, hz, hc⟩ := dense a c ha
      exact ⟨z, hz, step b a z h hz, hc⟩

/-!
**Exercise.** Eliminate one existential quantifier in an arbitrary formula of the pure strict order language, assuming the inner formula has no quantifiers.

**Hint.** Put the Boolean combination in disjunctive normal form and distribute the quantifier across its finite disjunction.

**Solution.** Expand a failed strict comparison into equality or the reverse comparison. Similarly replace a disequality by the two possible strict comparisons. Remove reflexive comparisons according to their truth value. Each remaining conjunction either specifies the new point by an equality, in which case substitute that value throughout, or gives finitely many strict upper and lower bounds. Conditions that omit the new variable can be kept unchanged.

When both lists are nonempty require every lower bound to be below every upper bound. These finitely many comparisons suffice by taking a greatest lower entry and a least upper entry and using density. A single nonempty list is handled by the absence of endpoints. With both lists empty use nonemptiness. The resulting disjunction is quantifier-free. Negation converts universal quantification to the existential case. Induction from the innermost binder eliminates all quantifiers. The code above proves the two-lower-bound step of this written argument.

## Types, saturation and counting

A complete one-type records the formulas in one variable, with parameters from a fixed set, true of a possible element in an elementary extension. Two elements have the same type if every such test agrees. A type is realized in a given structure if one of its elements passes exactly the recorded tests. In a saturated structure, types over small parameter sets have realizations already inside it. More precisely, for an infinite cardinal κ, one calls a structure κ-saturated when it realizes every complete one-type over subsets of size less than κ.

In the rationals the infinitely many conditions saying that the new element exceeds each integer are finitely satisfiable. No rational realizes them. By compactness with the elementary diagram there is an elementary extension containing such an element. The set of integer parameters is countable. This example obstructs saturation over countable parameter sets, while saying nothing against saturation over finite sets.

**Counting principle.** Suppose every profile in a family has a witness. If two profiles receive the same witness, then they agree at each test, since a test has one truth value at that witness. Extensionality makes the profiles equal. The lemma below concerns a chosen realization map. Asking whether such a map exists is a separate mathematical problem.
-/

theorem distinctProfiles {M I P : Type} (truth : I → M → Prop)
    (profile : P → I → Prop) (choose : P → M)
    (realizes : ∀ p i, truth i (choose p) ↔ profile p i)
    (separates : ∀ p q, (∀ i, profile p i ↔ profile q i) → p = q) :
    Function.Injective choose := by
  intro p q e
  apply separates
  intro i
  rw [← realizes, ← realizes, e]

/-!
**Exercise.** How many complete one-types are there over a countably infinite subset A in the pure equality theory of infinite sets? How does this compare with the rational order over all rational parameters?

**Hint.** Compare a new point with every named element. In an order, think about a cut.

**Solution.** In pure equality, eliminating a bound variable means either substituting a forced value or avoiding finitely many forbidden values. An infinite domain always permits the second choice. Thus a point is described completely by being one of the named elements or by being different from all of them. The last possibility is consistent by compactness. There are countably many types.

For the rational order, each irrational real defines a different cut of the rationals. Every finite set of its strict comparisons holds at some rational. Compactness of the elementary diagram supplies a realization in an elementary extension. Distinct cuts differ on a rational comparison. This gives at least continuum many types. There are only countably many formulas with rational parameters, so their sets number at most continuum many. This contrast is the starting point of stability theory. A complete theory in a countable language is called omega-stable if over each countable parameter set it has at most countably many complete one-types. The preceding calculations separate the two examples.
-/

end ModelTheoryWorkshop
