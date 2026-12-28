namespace F20

/-!
## 7. What exists in a weak theory?

### A set hiding in a proof

Suppose a clerk receives one natural number each morning. She can answer a question about yesterday by consulting the ledger. Can she prepare a directory that, for every number, says whether it will ever arrive? The complete sequence of deliveries may be available as an oracle. She may ask for the entry on any particular day. There is still no last day on which to check for an absent number.

To see how the directory enters a proof, let R be the record of deliveries. Write R(i,s) when item i appears on day s. A proposed directory D is correct if for every i, D(i) holds exactly when some s satisfies R(i,s). Each right side is a proposition. Collecting all its answers into an available set is the extra step we will measure.

### Two sorts and three kinds of question

A number variable ranges over the arithmetic domain. A set variable ranges over a specified family of sets of numbers. Membership connects the sorts. Equality of sets abbreviates agreement on every input. A formula is arithmetical if its bound variables are all number variables. Set parameters are allowed. In particular one can ask whether a program halts relative to an already given oracle.

A bounded number quantifier searches only below a supplied term that does not contain the variable being bound. A bounded formula uses only such quantifiers and no set quantifiers. A Σ₁⁰ formula starts with a finite block of existential number quantifiers over a bounded matrix. A Π₁⁰ formula uses a universal block. Number tuples can be packed into one number. We allow primitive recursive notation with the usual provably total coding operations of the base.

In RCA₀ the arithmetic axioms include the successor, addition, multiplication and order laws. Induction is available for Σ₁⁰ formulas with parameters. The Δ₁⁰ comprehension scheme gives a set for a Σ₁⁰ condition when it agrees everywhere with a Π₁⁰ condition. More precisely, given the universal assertion that the two conditions agree, we may infer the existence of their common extension. The new set cannot occur as a parameter in the conditions. These are classical theories. A proof by contradiction alone is no indication that one has used a stronger system.

### A race with a guaranteed winner

Imagine a second record S listing cancellations. Suppose each item occurs on exactly one of the two lists, with repeated entries on that side allowed. Then existence of an R entry is equivalent to the assertion that no S entry occurs. The latter has universal form. For bounded records relative to the given data, Δ₁⁰ comprehension therefore supplies the directory.

Lemma 7.1. For each item, the two descriptions agree under exhaustiveness and incompatibility. Conversely, agreement of the descriptions gives those two conditions in classical logic.

Proof. An R witness excludes all S witnesses by incompatibility. If there is no S witness, exhaustiveness leaves an R witness. Conversely, decide by cases whether an S witness exists. In its absence agreement supplies an R witness. In its presence exhaustiveness already holds and agreement excludes an R witness. □
-/

abbrev Ledger := Nat → Nat → Prop

def Seen (R : Ledger) (i : Nat) : Prop := ∃ s, R i s

def Exclusive (R S : Ledger) : Prop :=
  ∀ i, Seen R i → Seen S i → False

def TotalRace (R S : Ledger) : Prop :=
  ∀ i, Seen R i ∨ Seen S i

theorem race_criterion (R S : Ledger) :
    (TotalRace R S ∧ Exclusive R S) ↔
    ∀ i, Seen R i ↔ ∀ s, ¬ S i s := by
  constructor
  · rintro ⟨total, disj⟩ i
    constructor
    · exact fun h s hs => disj i h ⟨s, hs⟩
    · intro h
      rcases total i with hr | ⟨s, hs⟩
      · exact hr
      · exact (h s hs).elim
  · intro e
    constructor
    · intro i
      by_cases hs : Seen S i
      · exact .inr hs
      · exact .inl ((e i).mpr (fun s h => hs ⟨s, h⟩))
    · rintro i hr ⟨s, hs⟩
      exact (e i).mp hr s hs

/-!
The declaration proves the equivalence of the descriptions for arbitrary predicates. To apply the scheme in RCA₀ we separately check the complexity of the records. The distinction is visible in the type Ledger. There is no field in it asking for a program or even a number code.

Exercise 7.2. Give two records with no conflict for which the universal description includes a spurious item. Can the failure already occur when the records have no entries?

Hint. Evaluate both descriptions at zero before attempting a general construction.

Solution. Use the empty record twice. No positive witness exists for item zero, and every stage fails to register a cancellation. Thus the universal side holds, the existential side fails and the two records are incompatible in the required sense. This is why a race that may run forever will lead to separation in Chapter 9. □
-/

def blank : Ledger := fun _ _ => False

theorem missing_item :
    Exclusive blank blank ∧ ¬ Seen blank 0 ∧ (∀ s, ¬ blank 0 s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨_, h⟩
    exact h.elim
  · rintro ⟨_, h⟩
    exact h
  · exact fun _ h => h

end F20
