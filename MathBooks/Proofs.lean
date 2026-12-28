import Std

set_option doc.verso.suggestions false
set_option warningAsError true

namespace MathBooks.Proofs

/-!
# Proofs

## 1. What follows from what?

An implication describes what evidence is sufficient for a conclusion.
Suppose a library lets anyone with a valid card borrow a book. If Mira has
a valid card, the rule gives her permission to borrow. If all we know is
that Mira can borrow, the rule alone gives no evidence that she has a card.
A separate rule might give staff permission to borrow.

We will make this distinction exact. The letters `P`, `Q`, and `R`
stand for arbitrary propositions. A hypothesis such as `hp : P`
stands for a proof of `P`. A hypothesis of type `P → Q` can turn
any proof of `P` into a proof of `Q`.
-/

/-!
### Following a chain

Assume `P → Q` and `Q → R`. To prove `P → R`, begin by assuming
`P`. The first implication yields `Q`, and the second yields `R`.
The proof of `R` uses only the two fixed implications and the temporary
assumption of `P`. Discharging that temporary assumption establishes
`P → R`.

In Lean, `intro` names the temporary evidence. The expression
`hpq hp` applies the first implication, and `hqr hq` applies the second.
Use `exact` when an expression already has the type of the goal.
-/

theorem implication_chain {P Q R : Prop} (hpq : P → Q) (hqr : Q → R) :
    P → R := by
  intro hp
  have hq : Q := hpq hp
  exact hqr hq

/-!
### Testing the converse

To disprove the general inference from `P → Q` to `Q → P`,
choose `P` to be false and `Q` to be true. A proof of `False → True`
returns the canonical proof of `True` for every input. But the proposed
reverse implication would turn that canonical proof into a proof of
`False`. Hence there can be no rule that reverses every implication.

Counterexamples to rules about propositions are often easiest to find by
first making the desired conclusion fail, then checking the hypotheses.
Here a failed converse requires `Q` to hold and `P` to fail.
-/

theorem not_every_implication_reverses :
    ¬ (∀ P Q : Prop, (P → Q) → (Q → P)) := by
  intro reverse
  have forward : False → True := fun _ => True.intro
  exact reverse False True forward True.intro

/-!
### Contraposition

Suppose that every valid card grants borrowing permission and that Mira does
not have permission to borrow. If she had a card, the rule would give the
very permission that is ruled out. Therefore she has no valid card.

Lean reads `¬ Q` as `Q → False`. The proof below is a second
application of implication chaining, where `R` is `False`.
-/

theorem contrapositive {P Q : Prop} (hpq : P → Q) (hnq : ¬ Q) : ¬ P :=
  implication_chain hpq hnq

/-!
### Building a conjunction

Mira needs both permission to borrow and a confirmed reservation to collect
a book. A valid card gives permission, and a reservation email confirms the
reservation. Assume that she has a card and a reservation email. Extract
the two pieces of evidence from that conjunction and apply the appropriate
rule to each. Pair the resulting proofs to obtain both collection requirements.

The projections `.1` and `.2` select the two components of `And`.
The constructor `And.intro` takes one proof for each required component.
-/

theorem conjunction_map {P Q R S : Prop} (hpr : P → R) (hqs : Q → S) :
    P ∧ Q → R ∧ S := by
  intro h
  exact And.intro (hpr h.1) (hqs h.2)

/-!
### Arguing by cases

Suppose a book may be collected by showing either a confirmation code or
an ID. The confirmation route requires a database lookup, and the ID route
requires an identity check. Both routes end at the same conclusion:
the request can be verified.

A proof of `P ∨ Q` comes from one of two constructors. With
`cases`, Lean asks for a proof of the goal for each constructor.
If we are in the left case, we apply the implication from `P`.
If we are in the right case, we apply the implication from `Q`.
-/

theorem disjunction_elim {P Q R : Prop} (hp : P → R) (hq : Q → R) :
    P ∨ Q → R := by
  intro h
  cases h with
  | inl hp' => exact hp hp'
  | inr hq' => exact hq hq'

/-!
### Exercises and solutions

**Exercise 1.** Assume `P → Q` and `P → R`. Prove that
`P → Q ∧ R`. Which evidence can be used twice?

**Solution.** Assume `P`, use its proof in both implications, and pair
the proofs of `Q` and `R`. The same evidence of `P` is available
throughout the proof.
-/

theorem exercise_common_hypothesis {P Q R : Prop} (hpq : P → Q) (hpr : P → R) :
    P → Q ∧ R := by
  intro hp
  exact And.intro (hpq hp) (hpr hp)

/-!
**Exercise 2.** Assume `P → R` and `Q → R`. Show that if `R` is
false, both `P` and `Q` are false.

**Solution.** Apply contraposition separately to each implication using
the same proof of `¬ R`. Join the two resulting negations.
-/

theorem exercise_two_impossible_routes {P Q R : Prop}
    (hpr : P → R) (hqr : Q → R) (hnr : ¬ R) : ¬ P ∧ ¬ Q :=
  And.intro (contrapositive hpr hnr) (contrapositive hqr hnr)

/-!
**Exercise 3.** Prove `P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R)`.

**Solution.** Keep the proof of `P` in both cases. If `Q` holds,
pair it with `P` and select the left disjunct. If `R` holds, pair
it with `P` and select the right disjunct.
-/

theorem exercise_distribute_conjunction {P Q R : Prop} :
    P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) := by
  intro h
  cases h.2 with
  | inl hq => exact Or.inl (And.intro h.1 hq)
  | inr hr => exact Or.inr (And.intro h.1 hr)

end MathBooks.Proofs
