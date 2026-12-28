import Std

/-!
# Discrete Mathematics with Lean 4

Year 1 · Semester 1 · Fourth edition · [Open book](books/Discrete.pdf#page=1)

[Complete Lean project](verification/Discrete/Discrete.zip) · [Proof index](verification/Discrete/) · [Exercises and hints](read/discrete/)

Reading guide

A first proof. Imagine a rule that needs a ticket and an identity card. You can give it a pair of documents or hand them over one at a time. The first proof converts between those procedures. Before looking at Lean, explain how you would do each conversion.

Tests and evidence. The proposition (2 : Nat) = 2 asks for a proof. The Boolean test (2 : Nat) == 2 computes to true. The term rfl proves ((2 : Nat) == 2) = true. This last equality is again a proposition. A test on one input cannot establish a universal claim.

What to supply. A pair proves P ∧ Q. A choice of side and evidence for that side prove P ∨ Q. A function taking evidence for P to evidence for Q proves P → Q. To prove P ↔ Q give one function each way. A proof of ¬P turns any evidence for P into a contradiction.

Quantifiers. For ∀ x, P x, accept an arbitrary x and prove P x. For ∃ x, P x, choose a witness and prove its property. For instance 13 works for 3n + 1 = 40. The witness alone leaves an arithmetic check. Pay attention to what is known at the moment of choice.

Data. Nat starts at zero. A member x of Fin n stores x.val and a proof x.isLt that this value is below n. Fin 0 has no elements. A function A → B assigns one output to each input. Composition runs the rightmost function first. The empty list is \[\]. Write x :: xs to put x first and ++ to concatenate. Lists retain order and repetition. Sets record membership.

Reading Lean. The sign := introduces a definition or proof. Use intro to receive an input, constructor to split a pair of goals, exact to supply the requested term and rw to replace equals. The tactic simp normalizes expressions. Use rfl when both sides compute to the same term and decide for a closed decidable claim. The tactics omega and grind handle linear arithmetic and combinations of reasoning steps. The kernel checks the resulting terms.

Try the first proof. On paper start with the two goals left by constructor. The first is ((P ∧ Q) → R) → (P → Q → R). The second is (P → Q → R) → ((P ∧ Q) → R). The first bullet accepts f, p and q and hands f the pair ⟨p,q⟩. The second accepts g and h and feeds g the components h.1 and h.2. Both end at R.

A useful mistake. Swap h.1 and h.2. The first argument now has type Q where P is required. The proof has to work for arbitrary P and Q, even when the letters denote different propositions. Restore the two projections in order.

First course. Start at 1.1. Continue through Chapters 1–5, then counting, probability and recurrences. Study relations before graphs and trees. Finish with circuits, machines and E.6. A letter R marks a cumulative problem.

Computing route. After 1 through 3, read 4.2, 4.5, 5.4 and 5.R. Continue through 6.2, 9.4, 10.6, 11.2, 12.R, 13.3 and 13.R. Use C and E.5 for bit order, then E.4 and E.6 for the finite-state bound.

Proof route. Begin with 1.4, 1.5, 1.7 and 2.3. Use 2.4 for first induction, 2.5 for diagonalization, 5.2 for descent and 5.3 for structural arguments. Build a bijection in 6.5, prove an enumeration exact in 8.1 and compare components in 9.R.

Working independently. Try the problem before reading its hint. Cover the solution with a sheet of paper or reveal it in the reader. Underline the hypotheses of the formal statement. Check which of them are needed in your own proof.

Workshop · Six starting points

Two choices per step. Before opening §6.4, predict the sum of row six. What does an extra element do to each subset? It gives a version with the element and one without it. Starting at one, six doublings give 64.

Counting memory. In §13.R, what suffix distinguishes 00 from 000? Try two ones. Follow the collision argument to §E.4 and the length bound to §E.6.

Order of evidence. In §1.1, what changes if the rule is handed the second projection first? Check the types in pack before running any tactic.

Testing a comparison. In §12.1, which Boolean rows must be checked to show equality of two functions of two bits? Make your own table before opening the example.

Choosing a witness. In §1.4, when can the witness depend on the input? Compare the order of choices with §1.5.

Checking a result. In §E.6, is the mistaken input fixed before the machine is given? Read the type of shortError and find the first existential quantifier.
-/

/-!
## 1. Logic and proofs

[Read in the PDF](books/Discrete.pdf#page=6)

Prerequisites. Start with the notation guide. No programming experience is assumed.

What would make a promise false? Starting with that question, we learn to assemble a proof from the evidence available, and to challenge it by changing the order of the quantifiers.

The rule on the gate says, “If a ticket is scanned, the gate opens.” At noon a visitor scans and finds the gate closed. A minute later nobody scans and the gate opens. Which observation settles whether the rule has been broken? Cover the noon entry. Could the second entry by itself establish that every scan succeeds?

Scope. Truth tables give a classical test. In the sensor example the safety guarantee already follows from the exposure rule alone.
-/

/-!
### 1.1 · What makes a conditional true?

[Lesson in print](books/Discrete.pdf#page=7)

Scope. A conditional excludes precisely the row with a true premise and a false conclusion.
-/

namespace MathBooks.Discrete.S1_1

/-!
A proposition is a claim for which truth or falsity makes sense. Lean gives such claims the type Prop. A proof of P ∧ Q carries evidence for both claims. A proof of P ∨ Q offers a choice of side together with its evidence, and both sides may hold. Read P → Q as a task. Whenever someone supplies evidence of P, you must return evidence of Q. A negation ¬P is the special case P → False.

Take P to mean “a ticket is scanned” and Q to mean “the gate opens.” In the failed observation, evidence p for P is available but Q is false. An alleged function f from proofs of P to proofs of Q would produce f p, impossible in that row. The later opening provides no p to test f. It neither breaks the rule nor establishes it for all future scans.
-/

/-!
Figure 1.1. Only a true premise and a false conclusion break the promise.
-/

/-!
Theorem · Two assumptions, two interfaces

For propositions P, Q and R, the statements ((P ∧ Q) → R) and (P → (Q → R)) are equivalent.

Proof. Given a rule f that expects a pair, define g by accepting p first and q second and returning f ⟨p,q⟩. Thus g p q is the very same result as f ⟨p,q⟩. Conversely, given g and a pair h, pass its components h.1 and h.2 to g, in that order. Each construction turns evidence for one statement into evidence for the other.
-/

theorem pack (P Q R : Prop) :
    ((P ∧ Q) → R) ↔ (P → Q → R) := by
  constructor
  · intro f p q
    exact f ⟨p, q⟩
  · intro g h
    exact g h.1 h.2

/-!
Example · An empty premise

Does the conditional “if 8 < 3 then 5 = 0” hold in the natural numbers?

Solution. Yes. First, 8 < 3 contradicts the numerical comparison 3 ≤ 8. Second, a proof of False lets us conclude any proposition by False.elim. The tactic omega can do both steps at once. We write them separately to expose the assumption. Would the same reasoning give 5 = 0 without it?
-/

theorem emptyPremise : 8 < 3 → 5 = 0 := by
  intro h
  have contradiction : False := by omega
  exact False.elim contradiction

/-!
Exercise 1.1.1 · A shared conclusion

From a proof of P and a rule P → Q, construct P ∧ Q. Identify where P is used twice.

Hint. Use the same proof of P as a component and as an argument.
-/

/-!
Solution 1.1.1. Keep the given proof p for the left component. Apply the rule to p to get the right component. Ordinary logical assumptions remain available after use.
-/

theorem keepInput {P Q : Prop} (p : P) (f : P → Q) :
    P ∧ Q := by
  exact ⟨p, f p⟩

/-!
Pause. In the last proof, mark each place where p was used. Now test both arrows with a single assignment before reading on.
-/

/-!
Figure 1.1a. The same assignment tests both directions.
-/

/-!
Exercise 1.1.2 · Can an implication be reversed?

Disprove the claim that for every P and Q, a rule P → Q supplies a rule Q → P.

Hint. Which row makes the reverse implication false? Test the forward one there.
-/

/-!
Solution 1.1.2. Fix P false and Q true. Forward, false → true holds because there is no input. Reverse, true → false fails because the input True.intro would produce False. Thus a reversal rule valid for every P and Q is impossible.
-/

theorem noConverse :
    ¬ (∀ P Q : Prop, (P → Q) → (Q → P)) := by
  intro h
  exact h False True (fun _ => True.intro) True.intro

/-!
Takeaway. An opening without a scan refutes the converse. Next, distinguish the checks necessary for a sensor to operate from those sufficient to trigger it.
-/

end MathBooks.Discrete.S1_1

/-!
### 1.2 · Turning a specification into rules

[Lesson in print](books/Discrete.pdf#page=9)

Scope. A sufficient trigger for a response need not be the only way to obtain that response.
-/

namespace MathBooks.Discrete.S1_2

/-!
A telescope may expose a sensor only if its shutter is open and its tracking motor is stable. In the phrase “E only if S”, S is necessary, so the arrow points from E to S. In “E if S”, S is sufficient and the arrow points the other way. For the full policy, also require exposure whenever both checks pass. A specification is satisfiable when some assignment meets all its rules. A consequence must hold on every assignment that meets them.

Label the necessary clause N and the trigger clause T₂. For clarity E means exposure, S shutter open and T stable tracking. N reads E → S ∧ T and T₂ reads S ∧ T → E.
-/

def Policy (expose shutter stable : Prop) : Prop :=
  (expose → shutter ∧ stable) ∧ (shutter ∧ stable → expose)

/-!
Figure 1.2. Only N is used. Cover the trigger clause and try each fault again.
-/

/-!
Theorem · A fault prevents an exposure

Under Policy, if the shutter is closed or the motor is unstable, exposure is impossible.

Proof. Assume an exposure e. The first clause h.1 supplies good, the pair of proofs S and T. A closed shutter contradicts good.1, while motor drift contradicts good.2. Either way we have reached False from e. The implication is still valid if the trigger clause is deleted.
-/

theorem interlock {E S T : Prop} (h : Policy E S T)
    (fault : ¬S ∨ ¬T) : ¬E := by
  intro e
  have good := h.1 e  -- N alone
  cases fault with
  | inl shut => exact shut good.1
  | inr drift => exact drift good.2

/-!
Lemma · Safety without the trigger

Suppose only the necessary condition holds. Can a fault coexist with exposure?

Proof. No. An exposure gives both checks by necessity. Either reported fault contradicts the corresponding check.
-/

theorem necessarySuffices {E S T : Prop} (need : E → S ∧ T)
    (fault : ¬S ∨ ¬T) : ¬E := by
  intro e
  exact fault.elim (fun shut => shut (need e).1)
    (fun drift => drift (need e).2)

/-!
Example · A feasible idle state

Could a safety rule hold simply because no state is permitted? Check that a closed shutter and a stable motor permit an idle sensor under both clauses.

Solution. Set exposure and shutter to False and stability to True. An exposure would contradict the first value. The trigger in the second clause already contains a contradiction in its shutter component.
-/

theorem idle : Policy False False True := by
  constructor
  · intro h
    exact False.elim h
  · intro h
    exact h.1

/-!
Exercise 1.2.1 · Recover a missing fact

Under Policy, the shutter is open and the sensor is idle. What follows about stability?

Hint. Try the missing motor condition and use the clause that triggers an exposure.
-/

/-!
Solution 1.2.1. Suppose the motor were stable. The open shutter and stable motor would activate the sufficient condition. Its conclusion contradicts the sensor reading, so the motor is unstable.
-/

theorem diagnose {E S T : Prop} (h : Policy E S T)
    (s : S) (idleSensor : ¬E) : ¬T := by
  intro t
  exact idleSensor (h.2 ⟨s, t⟩)

/-!
Exercise 1.2.2 · A weaker contract

Give a state satisfying the necessary condition alone where both checks succeed yet the exposure fails. Refute the universal inference from the first clause to the second.

Hint. Keep both checks true. Which value for exposure distinguishes the clauses?
-/

/-!
Solution 1.2.2. Compare the idle states in the order (E,S,T). The earlier (false,false,true) satisfies both clauses. Now try (false,true,true). This still satisfies N because the sensor is idle. It violates T₂ because both checks hold and the sensor fails to expose. A rule deriving T₂ from N for all assignments would therefore yield False on the second state.
-/

theorem weakContract :
    ¬ (∀ E S T : Prop, (E → S ∧ T) → (S ∧ T → E)) := by
  intro h
  exact h False True True (fun e => e.elim) ⟨trivial, trivial⟩

/-!
Takeaway. Are you looking for one satisfying assignment or proving that two formulas agree on every assignment? A single state can demonstrate feasibility, or refute equivalence, but cannot in general certify equivalence.
-/

end MathBooks.Discrete.S1_2

/-!
### 1.3 · Equivalent formulas and valid rewrites

[Lesson in print](books/Discrete.pdf#page=12)

Scope. A rewrite under a connective needs the right direction of implication at that position.
-/

namespace MathBooks.Discrete.S1_3

/-!
Two formulas are logically equivalent if they agree for every assignment of their variables. An implication establishes only one direction. For k propositional variables under classical semantics, the truth table has 2^k rows. A proof by transforming evidence can cover every row in one argument. This often reveals whether a rewrite needs the classical principle that P ∨ ¬P holds for each proposition P.
-/

/-!
Figure 1.3. The tags inl and inr record the selected alternative.
-/

/-!
Theorem · Distributing a common condition

For arbitrary P, Q and R, P ∧ (Q ∨ R) is equivalent to (P ∧ Q) ∨ (P ∧ R).

Proof. The two rows above give the forward construction. To reverse it, first recover p as the first component of whichever pair arrived. A left tag gives q as the second component, and a right tag gives r. Reattach that tag to q or r, then pair the result with p. Neither direction needs a test of P.
-/

theorem distribute (P Q R : Prop) :
    P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  constructor
  · rintro ⟨p, q | r⟩
    · exact Or.inl ⟨p, q⟩
    · exact Or.inr ⟨p, r⟩
  · rintro (⟨p, q⟩ | ⟨p, r⟩)
    · exact ⟨p, Or.inl q⟩
    · exact ⟨p, Or.inr r⟩

/-!
Example · A redundant alternative

Simplify P ∨ (P ∧ Q) to a single proposition.

Solution. Either branch yields P. Conversely a proof of P immediately selects the left branch. The extra condition Q never changes the answer.
-/

theorem absorb (P Q : Prop) : P ∨ (P ∧ Q) ↔ P := by
  exact ⟨fun h => h.elim id And.left, Or.inl⟩

/-!
Exercise 1.3.1 · Neither event

Prove the De Morgan law ¬(P ∨ Q) ↔ (¬P ∧ ¬Q).

Hint. Test each alternative by injecting it into the disjunction.
-/

/-!
Solution 1.3.1. If the disjunction is impossible, either input alone would create it and hence is impossible. In reverse, inspect a proposed disjunction. Each branch has a matching refutation.
-/

theorem neither (P Q : Prop) :
    ¬(P ∨ Q) ↔ (¬P ∧ ¬Q) := by
  constructor
  · intro h
    exact ⟨fun p => h (.inl p), fun q => h (.inr q)⟩
  · intro h choice
    exact choice.elim h.1 h.2

/-!
Exercise 1.3.2 · An implication as a clause

Use classical reasoning to prove (P → Q) ↔ (¬P ∨ Q). Locate the exact case split.

Hint. Ask whether P holds. Notice which branch needs the original implication.
-/

/-!
Solution 1.3.2. Given the implication, ask whether P holds. A positive answer gives Q by application. A negative answer gives ¬P directly. In reverse, an input P either contradicts ¬P or can be ignored because Q is already available.
-/

theorem clause (P Q : Prop) : (P → Q) ↔ (¬P ∨ Q) := by
  constructor
  · intro f
    cases Classical.em P with  -- excluded middle
    | inl p => exact Or.inr (f p)
    | inr np => exact Or.inl np
  · intro h p
    exact h.elim (fun np => (np p).elim) id

/-!
Finding the classical step. Set Q equal to P in the clause translation. The identity rule proves P → P, so the forward direction yields ¬P ∨ P for an arbitrary proposition. This explains the appeal to excluded middle. The reverse direction simply consumes an offered alternative.

Takeaway. Excluded middle gives the two cases p and np in clause. For the next lesson hold the expression x < 3 fixed while x changes from 2 to 3. At what point does a specific truth value become determined?
-/

end MathBooks.Discrete.S1_3

/-!
### 1.4 · Predicates, domains and witnesses

[Lesson in print](books/Discrete.pdf#page=14)

Scope. A universal claim on an empty domain supplies no witness of existence.
-/

namespace MathBooks.Discrete.S1_4

/-!
A predicate on a type A is a function P from A to Prop. The expression ∀ x, P x promises evidence at any argument. The expression ∃ x, P x promises at least one witness with supporting evidence. The domain is part of the assertion. For example, “there is a least element” depends on which ordered set supplies the candidates. We use Nat for the natural numbers beginning at zero.

The expression x < 3 leaves x open. Binding x over the natural numbers makes the universal statement false. Binding it over the three values 0, 1 and 2 makes it true. Domain information belongs to the assertion.
-/

/-!
Theorem · Refuting existence pointwise

For any domain A and predicate P, there is no witness to P exactly when every element fails P.

Proof. Let h deny existence. For arbitrary x, hypothetical evidence px for P x completes a witness ⟨x,px⟩. The application h ⟨x,px⟩ consumes this pair and yields False. In reverse, take an alleged pair ⟨x,px⟩ and apply the pointwise denial at x to px. The argument requires no advance choice of an inhabitant of A.
-/

theorem noWitness {A : Type} (P : A → Prop) :
    (¬ ∃ x, P x) ↔ ∀ x, ¬P x := by
  constructor
  · intro h x px
    exact h ⟨x, px⟩
  · intro h ex
    obtain ⟨x, px⟩ := ex
    exact h x px

/-!
Example · An empty truth column

Consider a predicate on Bool that returns False for both inputs. Can either input be a witness?

Solution. Neither input can supply the second component of the pair. Apply the reverse direction of noWitness to the pointwise refutation.
-/

theorem blankColumn : ¬ ∃ x : Bool, (fun _ : Bool => False) x := by
  apply (noWitness (fun _ : Bool => False)).mpr
  intro x px
  exact px

/-!
Example · A witness inside a band

Find a natural n lying strictly between 10 and 15 with 3n + 1 = 40. Both inequalities must concern the same number.

Solution. Subtract one from 40 and divide 39 by three. The witness is the natural number 13. Its evidence consists of 10 < 13, 13 < 15 and 3·13 + 1 = 40. All three checks refer to that same witness.
-/

theorem inBand :
    ∃ n : Nat, 10 < n ∧ n < 15 ∧ 3*n + 1 = 40 := by
  exact ⟨13, by decide⟩

/-!
Exercise 1.4.1 · The empty domain

Show that every element of Empty satisfies any given predicate P, while no witness exists for it.

Hint. What constructor could have produced an element of Empty?
-/

/-!
Figure 1.4. On Empty no input can be supplied.
-/

/-!
Solution 1.4.1. A universal proof may start by taking an arbitrary element of Empty. The type has no constructors, so there are no cases to settle. An existential proof would have to provide such an element, which is impossible.
-/

theorem vacuity (P : Empty → Prop) :
    (∀ x, P x) ∧ (¬ ∃ x, P x) := by
  constructor
  · intro x
    cases x
  · rintro ⟨x, _⟩
    cases x

/-!
Exercise 1.4.2 · Preserving a witness

Suppose some element satisfies P and every element satisfying P also satisfies Q. Prove that one element satisfies both predicates at once.

Hint. Keep the first witness fixed and use its certificate as the input to the universal rule.
-/

/-!
Solution 1.4.2. Name the original witness x. The rule applied at x gives Q x while its input still gives P x. Reuse x with their conjunction. This avoids having to compare two separately chosen elements.
-/

theorem sameObject {A : Type} {P Q : A → Prop}
    (ex : ∃ x, P x) (h : ∀ x, P x → Q x) :
    ∃ x, P x ∧ Q x := by
  obtain ⟨x, px⟩ := ex
  exact ⟨x, px, h x px⟩

/-!
Example · Two witnesses that cannot be combined

On Bool let P x mean x = false and Q x mean x = true. Show that each predicate has a witness but the conjunction has none.

Solution. Choose false and true respectively. A shared witness would identify the two distinct Boolean values. This explains why sameObject needs the rule taking P x to Q x for the same x.
-/

theorem separateWitnesses :
    (∃ x : Bool, x = false) ∧ (∃ x : Bool, x = true) ∧
    ¬ (∃ x : Bool, x = false ∧ x = true) := by
  refine ⟨⟨false, rfl⟩, ⟨true, rfl⟩, ?_⟩
  rintro ⟨x, a, b⟩
  exact Bool.false_ne_true (a.symm.trans b)

/-!
Takeaway. For a universal claim, try an arbitrary input. For an existential claim, write the witness in the margin and list every condition it must satisfy before beginning the proof.
-/

end MathBooks.Discrete.S1_4

/-!
### 1.5 · Who gets to choose first?

[Lesson in print](books/Discrete.pdf#page=17)

Scope. The position of the existential quantifier determines which inputs a witness may use.
-/

namespace MathBooks.Discrete.S1_5

/-!
Imagine a table with rows indexed by A and columns by B. A mark at (x, y) means R x y. The sentence ∀ x, ∃ y, R x y allows a fresh column after each row is chosen. The sentence ∃ y, ∀ x, R x y demands a single column filled from top to bottom. This difference reappears when choosing constants in a growth bound or a strategy in a game.

Local choice, ∀ x, ∃ y, R x y. Follow an arrow from each row to a successful column. Uniform choice, ∃ y, ∀ x, R x y. Is there one column that every row can reach?
-/

/-!
Figure 1.5. A diagonal offers every row a witness but no single column serves both rows.
-/

/-!
Theorem · A uniform witness works locally

For every relation R from A to B, if some y serves every x then each x has a suitable y.

Proof. Open the existential once, naming the selected column y and the guarantee allRows. Next accept an arbitrary row x. Return the original y and specialize allRows at x. Since the choice preceded x, it succeeds unchanged for every row, including a row chosen after the argument is written.
-/

theorem uniform {A B : Type} {R : A → B → Prop}
    (h : ∃ y, ∀ x, R x y) : ∀ x, ∃ y, R x y := by
  obtain ⟨y, allRows⟩ := h
  intro x
  exact ⟨y, allRows x⟩

/-!
Example · The diagonal table

Use equality on Bool to show that local witnesses can exist without a uniform one.

Solution. Local choice succeeds with false → false and true → true. Uniform choice fails. A column y serving both rows would give false = y and true = y, forcing false = true by transitivity and symmetry.
-/

theorem diagonal :
    (∀ x : Bool, ∃ y, x = y) ∧ (¬ ∃ y, ∀ x : Bool, x = y) := by
  constructor
  · intro x
    exact ⟨x, rfl⟩
  · rintro ⟨y, h⟩
    exact Bool.false_ne_true ((h false).trans (h true).symm)

/-!
Exercise 1.5.1 · A response above every request?

Show that each natural request n can be exceeded by a natural response m, but no fixed response exceeds all requests.

Hint. When is the reply chosen in each game?
-/

/-!
Solution 1.5.1. Choose m = n + 1 in the first game. In the second game, wait until m is announced and request n = m. The resulting strict inequality m < m is impossible.
-/

theorem unbounded :
    (∀ n : Nat, ∃ m, n < m) ∧ (¬ ∃ m : Nat, ∀ n, n < m) := by
  constructor
  · intro n
    exact ⟨n+1, Nat.lt_succ_self n⟩
  · rintro ⟨m, h⟩
    exact Nat.lt_irrefl m (h m)

/-!
Exercise 1.5.2 · A failed row

If a particular row has no marks anywhere, prove that the local witness condition fails.

Hint. Apply the claimed local rule to the blank row and unpack its answer.
-/

/-!
Solution 1.5.2. Name the empty row x. The local condition would produce a column y marked in that row. Apply the guarantee of emptiness to y and use it to refute the mark.
-/

theorem missingRow {A B : Type} {R : A → B → Prop}
    (h : ∃ x, ∀ y, ¬R x y) : ¬ (∀ x, ∃ y, R x y) := by
  obtain ⟨x, emptyRow⟩ := h
  intro localRule
  obtain ⟨y, mark⟩ := localRule x
  exact emptyRow y mark

/-!
Takeaway. An empty row rules out even local witnesses. The diagonal example and the unbounded requests have no empty row. They fail only the stronger demand for a single answer that survives every challenge.
-/

end MathBooks.Discrete.S1_5

/-!
### 1.6 · Reasoning by cases and resolution

[Lesson in print](books/Discrete.pdf#page=19)

Scope. Resolution eliminates the pivot when the two clauses contain opposite literals.
-/

namespace MathBooks.Discrete.S1_6

/-!
An inference is valid when every situation satisfying its premises also satisfies its conclusion. Modus ponens applies a rule to evidence for its premise. Modus tollens refutes the premise by refuting the resulting conclusion. Resolution eliminates an intermediate proposition from two disjunctions containing opposite signs of it. These rules can be combined into short derivations whose intermediate claims have names and can be reused.

Proof tactic. Write the complementary literals P and ¬P side by side. A literal is a proposition variable or its negation.
-/

/-!
Figure 1.6. The second premise is needed only when the first supplies P.
-/

/-!
Lemma · Resolution on one proposition

From P ∨ Q and ¬P ∨ R infer Q ∨ R.

Proof. Split the first premise. Receiving Q immediately proves the left alternative of the goal. Receiving P prompts a second split. The alternative ¬P contradicts the retained P and closes that case. The remaining alternative gives R, which proves the right side of the goal. Every possible pair of premises is covered.
-/

theorem resolve {P Q R : Prop} (a : P ∨ Q) (b : ¬P ∨ R) :
    Q ∨ R := by
  cases a with
  | inl p =>
    cases b with
    | inl np => exact (np p).elim
    | inr r => exact Or.inr r
  | inr q => exact Or.inl q

/-!
Example · Why the signs must differ

What if the second premise were P ∨ R instead?

Solution. Set P true and both Q and R false. The positive P satisfies both premises while neither alternative in the conclusion holds.
-/

theorem equalSignsFail :
    ¬ (∀ P Q R : Prop, (P ∨ Q) → (P ∨ R) → Q ∨ R) := by
  intro rule
  have bad := rule True False False (.inl trivial) (.inl trivial)
  exact bad.elim id id

/-!
Example · Two missing links

A job runs locally or remotely. Local execution is ruled out or a log exists. Remote execution is ruled out or a log exists. Prove that a log exists.

Solution. Resolve first on local execution to get remote execution or a log. Resolve again on remote execution. The resulting disjunction offers the same conclusion on both sides, so either branch gives the log.
-/

theorem logging {L R G : Prop}
    (a : L ∨ R) (b : ¬L ∨ G) (c : ¬R ∨ G) : G := by
  have two : G ∨ G := resolve (resolve a b) c
  exact two.elim id id

/-!
Exercise 1.6.1 · Following a failure upstream

Suppose P implies Q and Q implies R. Given ¬R, derive ¬P.

Hint. Work backward from the denial of R, passing through Q.
-/

/-!
Solution 1.6.1. Following a failure upstream. Temporarily suppose P. Applying the first rule supplies Q, then the second supplies R. That contradicts the observed failure. Discharging the temporary assumption gives ¬P.
-/

theorem upstream {P Q R : Prop}
    (f : P → Q) (g : Q → R) (nr : ¬R) : ¬P := by
  intro p
  exact nr (g (f p))

/-!
Exercise 1.6.2 · Eliminate a hidden individual

Suppose every item satisfying P also satisfies Q or R. Some item satisfies P and fails Q. Prove that some item satisfies R.

Hint. Unpack the existential once. Keep its witness when eliminating the Q branch.
-/

/-!
Solution 1.6.2. Unpacking the witness puts x : A, px : P x and nq : ¬Q x in scope. The application rule x px supplies Q x ∨ R x. In the first branch nq eliminates Q x. In the second branch the offered evidence of R x supplies the second component of the output pair with x.
-/

theorem item {A : Type} {P Q R : A → Prop}
    (rule : ∀ x, P x → Q x ∨ R x)
    (ex : ∃ x, P x ∧ ¬Q x) : ∃ x, R x := by
  obtain ⟨x, px, nq⟩ := ex
  exact ⟨x, (rule x px).elim (fun q => (nq q).elim) id⟩

/-!
Takeaway. Keep the witness and its evidence in view while eliminating alternatives. If the next witness certifies that a number is odd, what data should accompany it?
-/

end MathBooks.Discrete.S1_6

/-!
### 1.7 · Direct proofs with parity witnesses

[Lesson in print](books/Discrete.pdf#page=21)

Scope. A parity witness is a natural number. Check its defining equation before using it.
-/

namespace MathBooks.Discrete.S1_7

/-!
Call a natural number even when it equals twice a natural number, and odd when it is one more than twice a natural number. These definitions tell us how to start a direct proof. From evenness, extract a multiplier. To prove evenness, construct a multiplier and verify an equality. The tactic omega checks linear arithmetic on natural numbers and integers. It can verify the arithmetic once the proof has supplied the right witnesses.

Try 5 and 7. Their oddness witnesses are 2 and 3. Together the two extra units make one more pair, giving the half-sum 2 + 3 + 1 = 6. Doubling 6 recovers 12.
-/

def EvenN (n : Nat) : Prop := ∃ k, n = 2*k
def OddN (n : Nat) : Prop := ∃ k, n = 2*k + 1

/-!
Lemma · Two odd inputs give an even sum

For all natural m and n, if m and n are odd then m + n is even.

Proof. Construction. Extract a and b from the oddness proofs and choose the new multiplier a + b + 1. Verification. Substitution gives m + n = (2a + 1) + (2b + 1) = 2(a + b + 1). The last 1 in the witness accounts for the two unpaired units.
-/

theorem oddPair {m n : Nat} (hm : OddN m) (hn : OddN n) :
    EvenN (m+n) := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  exact ⟨a+b+1, by omega⟩

/-!
Example · Tracing a proof on actual inputs

Use the previous theorem to certify that 17 + 25 is even. Which multiplier does the construction produce?

Solution. The witnesses for 17 and 25 are 8 and 12. The proof combines them into 8 + 12 + 1 = 21. Doubling 21 gives 42, as required. Lean checks the parity conclusion by applying the theorem directly.
-/

theorem pairExample : EvenN (17+25) ∧ 17+25 = 2*21 := by
  exact ⟨oddPair (m := 17) (n := 25) ⟨8, rfl⟩ ⟨12, rfl⟩, rfl⟩

/-!
Exercise 1.7.1 · Incompatible descriptions

Prove that no natural number is both even and odd.

Hint. Compare the two proposed witnesses after doubling them.
-/

/-!
Solution 1.7.1. Assume the two descriptions share a value n. Their multipliers satisfy 2a = 2b + 1. If a ≤ b the left side is too small. Otherwise a ≥ b + 1 and the left side is too large.
-/

theorem incompatible (n : Nat) : ¬(EvenN n ∧ OddN n) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  omega

/-!
Exercise 1.7.2 · Extract parity in reverse

Suppose m and m + n are both even. Prove n is even, taking care with subtraction on Nat.

Hint. First show that the half of m is at most the half of the sum.
-/

/-!
Solution 1.7.2. With m = 2a and m + n = 2b we have 2a = m ≤ m + n = 2b. Cancelling the positive factor two gives a ≤ b. Thus n = 2b − 2a = 2(b − a) without truncation, including n = 0 when the halves coincide. After we expose a and b, omega verifies first the inequality and then the displayed equality for our chosen witness.
-/

theorem cancelEven {m n : Nat}
    (hm : EvenN m) (hs : EvenN (m+n)) : EvenN n := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hs
  have order : a ≤ b := by omega
  exact ⟨b-a, by omega⟩

/-!
Takeaway. Writing “the result is clearly even” hides the construction. When the property is an existential statement, the most informative line is often the formula for the new witness.
-/

end MathBooks.Discrete.S1_7

/-!
### 1.8 · Choosing a proof strategy

[Lesson in print](books/Discrete.pdf#page=23)

Scope. A counterexample must satisfy every premise as well as falsify the conclusion.
-/

namespace MathBooks.Discrete.S1_8

/-!
For a problem asking for exactly one answer, separate existence from uniqueness. Try to construct the candidate explicitly. Then compare two putative answers without assuming either equals your candidate. We study partitions of a natural number into two nearly equal pieces. The lower piece k should satisfy 2k ≤ n < 2(k + 1). The half-open interval assigns each boundary point to exactly one candidate.

The solid marker at 6 belongs to the fourth interval, whose open right marker at 8 excludes 8. At zero no earlier interval can compete. Its index would be −1, outside the natural numbers.
-/

/-!
Figure 1.8. Each even boundary belongs to the interval on its right.
-/

def Fits (n k : Nat) : Prop := 2*k ≤ n ∧ n < 2*(k+1)

/-!
Theorem · A unique lower half

Every natural n has a witness k for Fits n k, and every other witness equals k.

Proof. Existence. Divide n by two with remainder zero or one. Its quotient k satisfies 2k ≤ n < 2(k + 1). Uniqueness. If k < j both fit, then the later lower bound gives 2(k + 1) ≤ 2j ≤ n, whereas the earlier upper bound says n < 2(k + 1). Reversing the indices excludes j < k. Thus j = k.
-/

theorem splitUnique (n : Nat) :
    ∃ k, Fits n k ∧ ∀ j, Fits n j → j = k := by
  refine ⟨n/2, ?_, ?_⟩
  · unfold Fits
    omega
  · intro j hj
    unfold Fits at hj
    omega

/-!
Example · Locating the interval

Which witness fits 37? Show that every possible answer equals 18.

Solution. Choose k = 18. The two checks are 36 ≤ 37 < 38. If j ≥ 19 the lower bound would be at least 38. If j ≤ 17 the upper endpoint would be at most 36. Both alternatives fail.
-/

theorem atThirtySeven :
    Fits 37 18 ∧ ∀ j, Fits 37 j → j = 18 := by
  constructor
  · exact ⟨by decide, by decide⟩
  · intro j hj
    unfold Fits at hj
    omega

/-!
Exercise 1.8.1 · What breaks at the boundary?

Allow equality at both endpoints. Find a number with two distinct witnesses. Returning to the half-open rule, why must every competing index fail?

Hint. Draw two neighbouring intervals under each rule.
-/

/-!
Solution 1.8.1. Take n = 2. Closed intervals starting at 0 and 2 both permit it, with labels 0 and 1. Restoring the strict upper bound removes label 0. Any label larger than 1 starts at 4 or later. For arbitrary n the uniqueness clause of splitUnique excludes every competitor by the same comparison.
-/

theorem overlap :
    ∃ n a b : Nat, a ≠ b ∧ (2*a ≤ n ∧ n ≤ 2*(a+1)) ∧
      (2*b ≤ n ∧ n ≤ 2*(b+1)) := by
  exact ⟨2, 0, 1, by decide⟩

/-!
Exercise 1.8.2 · A comparison without division

If n ≤ m and i and j fit n and m respectively, prove i ≤ j.

Hint. Assume the indices are reversed. Compare the upper endpoint for m with the lower endpoint for n.
-/

/-!
Solution 1.8.2. Argue by contradiction. If j < i then 2(j + 1) ≤ 2i. Chaining the bounds gives m < 2(j + 1) ≤ 2i ≤ n ≤ m. This would imply m < m.
-/

theorem ordered {n m i j : Nat} (h : n ≤ m)
    (a : Fits n i) (b : Fits m j) : i ≤ j := by
  unfold Fits at a b
  omega

/-!
Takeaway. A useful test of a uniqueness proof is to change one strict inequality into a weak one. A new counterexample often pinpoints the precise step enforcing uniqueness.
-/

end MathBooks.Discrete.S1_8

/-!
### 1.R · Matching a single report

[Lesson in print](books/Discrete.pdf#page=25)

Scope. Existence supplies a candidate. Uniqueness compares every other candidate with it.
-/

/-!
A detector accepts exactly one true report. On input (true,true), inclusive disjunction succeeds. Should the detector fire?

Figure 1.R. One excludes the final row, where both signals fire.
-/

namespace MathBooks.Discrete.S1_R

/-!
Imagine three signals A, B and C with detectors on the two adjacent pairs. What do two positive reports tell us about A and C? The bit triples are 0·1·0 and 1·0·1. Circle the matching ends in each. The endpoint theorem compares A with C. The reconstruction problem will ask us to supply a possible B.

Legend. One P Q requires P ∨ Q and excludes P ∧ Q.
-/

def One (P Q : Prop) : Prop := (P ∨ Q) ∧ ¬(P ∧ Q)

/-!
Theorem · Two consecutive reports

If One A B and One B C, then A and C are equivalent.

Proof. Direction A → C. Given A, the first report excludes B. The second must then supply C. Direction C → A. Given C, the second report excludes B. The first must therefore supply A. No choice of a new middle proposition was needed.
-/

theorem endpoints {A B C : Prop} (h : One A B) (k : One B C) :
    A ↔ C := by
  constructor
  · intro a
    exact k.1.elim (fun b => (h.2 ⟨a, b⟩).elim) id
  · intro c
    exact h.1.elim id (fun b => (k.2 ⟨b, c⟩).elim)

/-!
Example · A consistent chain

Construct a state in which both adjacent reports are true and both endpoints are silent.

Solution. Let only the middle signal be present. Each pair then has a witness to presence. In each pair the silent endpoint excludes the possibility of simultaneous signals.
-/

theorem middleOnly : One False True ∧ One True False := by
  exact ⟨⟨.inr trivial, And.left⟩, ⟨.inl trivial, And.right⟩⟩

/-!
Exercise 1.R.1 · Closing the triangle

Prove that all three pairs cannot simultaneously satisfy One.

Hint. Follow one truth value around the three reports.
-/

/-!
Solution 1.R.1. Starting at A = 1 forces B = 0, then C = 1. The final edge would require A = 0. In general, the first two reports give A ↔ C. The third guarantees at least one endpoint. Transport that evidence along the equivalence to obtain the other endpoint, contradicting the exclusion clause of the third report.
-/

theorem triangle (A B C : Prop) :
    ¬ (One A B ∧ One B C ∧ One C A) := by
  rintro ⟨ab, bc, ca⟩
  have eqv := endpoints ab bc
  cases ca.1 with
  | inl c => exact ca.2 ⟨c, eqv.mpr c⟩
  | inr a => exact ca.2 ⟨eqv.mp a, a⟩

/-!
Exercise 1.R.2 · Reconstructing a chain

Given A ↔ C, find a proposition B making both adjacent reports true. Explain the classical step.

Hint. Try the negation of the first signal as the middle signal. Mark the case split.
-/

/-!
Solution 1.R.2. Choose B to be ¬A. If A holds, C follows and the endpoints account for both reports. If A fails, the middle signal accounts for both, and C would force A. Excluded middle supplies these exhaustive cases.
-/

theorem reconstruct {A C : Prop} (h : A ↔ C) :
    ∃ B : Prop, One A B ∧ One B C := by
  refine ⟨¬A, ?_⟩
  cases Classical.em A with
  | inl a =>
    exact ⟨⟨.inl a, fun t => t.2 a⟩, ⟨.inr (h.mp a), fun t => t.1 a⟩⟩
  | inr na =>
    exact ⟨⟨.inr na, fun t => na t.1⟩,
           ⟨.inl na, fun t => na (h.mpr t.2)⟩⟩

/-!
Example · One more edge

Can four detectors arranged around a square all report exactly one signal?

Solution. Yes. Walk around the square with states 0, 1, 0, 1. The final change returns to 0. The two edge checks are exactly those of middleOnly, each used twice.
-/

theorem square :
    One False True ∧ One True False ∧ One False True ∧ One True False :=
  ⟨middleOnly.1, middleOnly.2, middleOnly⟩

/-!
Takeaway. We may propose B = ¬A immediately. It is the split Classical.em A that certifies this choice supplies at least one true input at each edge. Would two distinct choices of the starting bit change the verdict on a four-cycle?
-/

end MathBooks.Discrete.S1_R

/-!
## 2. Sets, functions and matrices

[Read in the PDF](books/Discrete.pdf#page=28)

Prerequisites. Use predicates, equalities and witnesses from Chapter 1.

Two instruments take one reading each second. Save them alternately, beginning with the first. Write the recording position as n = 2q + r, with r either 0 or 1. The original position is q. Which instrument supplied position 5 if numbering begins at zero? We shall return to this challenge in Section 2.R.

For now fix the universe of possible readings. A membership question asks, for one given reading, whether it belongs to a chosen set. A function can transport such a question from its outputs back to its inputs.

Scope. Sets are predicates. The matrix calculation uses two coordinates with natural entries. The diagonal argument works on arbitrary types.
-/

/-!
### 2.1 · Sets as membership tests

[Lesson in print](books/Discrete.pdf#page=29)

Scope. Equality of membership predicates requires agreement at every possible element.
-/

namespace MathBooks.Discrete.S2_1

/-!
A set of elements of type A can be represented by its membership predicate S, with S x meaning x belongs to S. This allows membership to be a mathematical proposition even when there is no algorithm to decide it. We write Sub S T for inclusion, meaning that every member of S belongs to T. The power set of T consists of all predicates S satisfying this inclusion. In particular the empty set and T itself qualify.

On a universe containing just 0 and 1, the singleton containing 1 has two subsets, the empty set and itself. The number 1 is an element of the singleton. The singleton is an element of its power set. Keeping those levels distinct prevents a type error.
-/

/-!
Compare n = 1 with 0 < n on this two-element universe. The matching columns first establish pointwise logical equivalence. How does that give an equality of functions?
-/

/-!
Figure 2.1. Agreement of the two tests depends on the specified universe.
-/

def Sub {A : Type} (S T : A → Prop) : Prop :=
  ∀ x, S x → T x
def power {A : Type} (T : A → Prop) : (A → Prop) → Prop :=
  fun S => Sub S T

/-!
Theorem · Equality from mutual inclusion

For any two sets S and T over the same domain, if each is a subset of the other then S = T.

Proof. Fix an arbitrary x. The forward inclusion converts evidence of S x to evidence of T x. Reverse inclusion supplies the converse. Propositional extensionality, propext, turns the logical equivalence into equality of the two membership propositions. Function extensionality, funext, then gives equality of the predicates because their values agree at every x.
-/

theorem extensional {A : Type} {S T : A → Prop}
    (st : Sub S T) (ts : Sub T S) : S = T := by
  funext x  -- equality of functions reduces to equality at x
  exact propext ⟨st x, ts x⟩  -- equivalence gives equality in Prop

/-!
Example · The universe matters

Do the two predicates in Figure 2.1 coincide on Fin 2, and can we extend their equality to Nat?

Solution. On Fin 2 each value is zero or one. The table verifies both implications for each input. On Nat, the input two passes the positivity test but differs from one.
-/

theorem twoPointTests :
    (fun n : Fin 2 => n = 1) = (fun n => 0 < n) ∧
    (fun n : Nat => n = 1) ≠ (fun n => 0 < n) := by
  constructor
  · funext n
    apply propext
    omega
  · intro same
    have bad : (2 : Nat) = 1 := Eq.mpr (congrFun same 2) (by decide)
    omega

/-!
Example · Two descriptions of a set

Show that the naturals satisfying 2n < 11 form exactly the set of naturals at most five.

Solution. Twice a natural at most five is at most ten. In the other direction, a natural above five would be at least six and its double at least twelve. Both inclusions follow from discrete order.
-/

theorem twoDescriptions :
    (fun n : Nat => 2*n < 11) = (fun n => n ≤ 5) := by
  apply extensional
  · intro n h
    change 2*n < 11 at h
    change n ≤ 5
    omega
  · intro n h
    change n ≤ 5 at h
    change 2*n < 11
    omega

/-!
Exercise 2.1.1 · An element that separates sets

Suppose S contains x while T omits x. Prove that S and T are different.

Hint. Apply the alleged equality at the distinguishing element.
-/

/-!
Solution 2.1.1. If they were equal, replace T by S in the omission. The resulting denial of S x contradicts the supplied membership. A single witness settles inequality of entire sets.
-/

theorem separate {A : Type} {S T : A → Prop} {x : A}
    (sx : S x) (tx : ¬T x) : S ≠ T := by
  intro eq
  rw [← eq] at tx
  exact tx sx

/-!
Exercise 2.1.2 · Recover a set from its subsets

Prove that the power set of S is included in the power set of T exactly when S is included in T.

Hint. Going forward, try S itself as a subset of S. Going back, take U ⊆ S and compose inclusions with S ⊆ T.
-/

/-!
Solution 2.1.2. Forward. S ⊆ S because we can return each membership proof unchanged. Thus S is an element of the power set of S. Applying the given inclusion at this element gives S ⊆ T. Reverse. Given U ⊆ S, send a member of U first into S and then into T. This proves U ⊆ T for every such U.
-/

theorem powerOrder {A : Type} (S T : A → Prop) :
    Sub (power S) (power T) ↔ Sub S T := by
  constructor
  · intro h
    exact h S (fun _ hx => hx)
  · intro st U us x ux
    exact st x (us x ux)

/-!
Example · The empty set as a test

With S empty and T arbitrary, check both sides of the power-set criterion. Could the power set of S itself be empty?

Solution. The empty set is included in T because a membership assumption yields False. Apply the reverse direction of powerOrder to get inclusion of the power sets. The forward direction can still test S itself, since even the empty set is one of its own subsets.
-/

theorem emptyTest {A : Type} (T : A → Prop) :
    let E := fun _ : A => False
    Sub E T ∧ Sub (power E) (power T) ∧ power E E := by
  have h : Sub (fun _ => False) T := fun _ hx => hx.elim
  exact ⟨h, (powerOrder _ _).mpr h, fun _ hx => hx⟩

/-!
Takeaway. Notice the levels. An element x belongs to S, while the set S belongs to its own power set. Lean assigns these two kinds of objects different types.
-/

end MathBooks.Discrete.S2_1

/-!
### 2.2 · Combining sets through a map

[Lesson in print](books/Discrete.pdf#page=32)

Scope. The two images can have different witnesses. Injectivity forces them to agree.
-/

namespace MathBooks.Discrete.S2_2

/-!
Intersection requires membership in both sets, union in either set, and difference in the first while excluding the second. For a function f from A to B, the preimage of a subset U of B consists of those x whose output f x lies in U. The image of a subset S of A consists of outputs with at least one source in S. The number of possible sources determines which familiar identities survive.

For a preimage both questions concern one x. For two image memberships at y, two inputs can supply unrelated witnesses. In the picture, follow either arrow to the same output.
-/

/-!
Figure 2.2. The two singletons are complementary on Bool.
-/

def meet {A : Type} (S T : A → Prop) := fun x => S x ∧ T x
def pre {A B : Type} (f : A → B) (U : B → Prop) :=
  fun x => U (f x)
def img {A B : Type} (f : A → B) (S : A → Prop) :=
  fun y => ∃ x, S x ∧ f x = y

/-!
Lemma · Preimages preserve intersection

For any f and any sets U and V in its target, the preimage of U ∩ V equals the intersection of their preimages.

Proof. Fix an input x. Membership on the left asks whether f x belongs to U and V. Membership on the right makes both checks separately on the same f x. The formulas obtained by expanding the definitions are identical. In Lean this is definitional equality, so reflexivity proves the whole identity.
-/

theorem preMeet {A B : Type} (f : A → B) (U V : B → Prop) :
    pre f (meet U V) = meet (pre f U) (pre f V) := by
  rfl

/-!
Example · A collision destroys equality

Let f send both Booleans to zero. Use the singletons containing true and false to find an output in both images that is absent from the image of the intersection.

Solution. Zero comes from true in the first set and false in the second. To belong to the image of the intersection it would need one source equal to both distinct Booleans. Such a source is impossible.
-/

theorem collision :
    let f := fun _ : Bool => (0 : Nat)
    let S := fun b => b = true
    let T := fun b => b = false
    meet (img f S) (img f T) 0 ∧ ¬img f (meet S T) 0 := by
  refine ⟨⟨⟨true, rfl, rfl⟩, ⟨false, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨b, ⟨bt, bf⟩, _⟩
  exact Bool.false_ne_true (bf.symm.trans bt)

/-!
Exercise 2.2.1 · The surviving inclusion

Prove that the image of an intersection is always contained in the intersection of the images.

Hint. Extract one input that lies in both sets. Reuse it for each image.
-/

/-!
Solution 2.2.1. Take an output y arising from x in both S and T. Reuse x separately with its S evidence and its T evidence. Each copy of the same output equation certifies one image membership.
-/

theorem intoBoth {A B : Type} (f : A → B) (S T : A → Prop)
    (y : B) (h : img f (meet S T) y) :
    meet (img f S) (img f T) y := by
  obtain ⟨x, ⟨sx, tx⟩, eq⟩ := h
  exact ⟨⟨x, sx, eq⟩, ⟨x, tx, eq⟩⟩

/-!
Exercise 2.2.2 · Repair the converse

Assume equal outputs under f force equal inputs. Prove the reverse inclusion.

Hint. What extra information have you been given about the function?
-/

/-!
Solution 2.2.2. Obtain x in S with f(x) = y and z in T with f(z) = y. Transitivity gives f(x) = f(z). Only now use injectivity to infer x = z. Substituting x for z makes x a witness in S ∩ T that maps to y.
-/

theorem fromBoth {A B : Type} (f : A → B) (S T : A → Prop)
    (inj : ∀ a b, f a = f b → a = b) (y : B)
    (h : meet (img f S) (img f T) y) :
    img f (meet S T) y := by
  obtain ⟨⟨x, sx, ex⟩, ⟨z, tz, ez⟩⟩ := h
  have eq := inj x z (ex.trans ez.symm)
  subst z
  exact ⟨x, ⟨sx, tz⟩, ex⟩

/-!
Theorem · Detecting injectivity by singletons

Suppose the reverse inclusion holds for every pair of predicates. Prove that f is injective.

Proof. Given f(x) = f(z), choose the two singleton predicates at x and z. Their images share f(x). The assumed inclusion yields a single input w equal to x and to z. These equalities give x = z. Together with fromBoth this characterizes injectivity.
-/

theorem injectiveOfMeet {A B : Type} (f : A → B)
    (reverse : ∀ (S T : A → Prop) (y : B),
      meet (img f S) (img f T) y → img f (meet S T) y)
    (x z : A) (h : f x = f z) : x = z := by
  obtain ⟨w, ⟨hx, hz⟩, _⟩ :=
    reverse (fun u => u = x) (fun u => u = z) (f x)
      ⟨⟨x, rfl, rfl⟩, ⟨z, rfl, h.symm⟩⟩
  exact hx.symm.trans hz

/-!
Takeaway. The logical issue is whether two existential witnesses can be merged. Preimages fix the input before either test. Computing images introduces a new witness for each test.
-/

end MathBooks.Discrete.S2_2

/-!
### 2.3 · Functions that can be undone

[Lesson in print](books/Discrete.pdf#page=35)

Scope. A left inverse recovers inputs. A right inverse supplies a preimage for each output.
-/

namespace MathBooks.Discrete.S2_3

/-!
A function assigns exactly one output to each input. Injectivity means equal outputs imply equal inputs. Surjectivity means every element of the target has a preimage. A bijection satisfies both conditions. A left inverse g of f recovers each input after applying f, so g(f(x)) = x. A right inverse r supplies a preimage of each output by satisfying f(r(y)) = y. The order of evaluation decides which guarantee is available.

Recovery. A → B by f, then B → A by g, gives the identity on A. This permits cancellation of f on inputs. Coverage. B → A by r, then A → B by f, gives the identity on B. This supplies a preimage for each output. For successor and natural subtraction by one, what happens if the second journey starts at zero?
-/

/-!
Figure 2.3. Successor followed by truncated subtraction recovers the input.
-/

/-!
Theorem · A left inverse prevents collisions

If g is a left inverse of f then f is injective.

Proof. Take x and y with f x = f y. Applying g to both sides preserves equality. The left inverse law converts the left side to x and the right side to y. Lean writes the middle step as congrArg g h. In a chain of equalities, reverse the first inverse equation so that the calculation starts at x.
-/

theorem recover {A B : Type} (f : A → B) (g : B → A)
    (left : ∀ x, g (f x) = x) (x y : A)
    (h : f x = f y) : x = y := by
  calc
    x = g (f x) := (left x).symm
    _ = g (f y) := congrArg g h
    _ = y := left y

/-!
Example · Reversing the order at zero

For successor and truncated subtraction by one, check the two orders.

Solution. The journey out from x reaches x + 1, so removing one returns x. Starting at zero in the other order gives zero after subtraction, then one after addition.
-/

theorem recoverSuccessor :
    (∀ x : Nat, (x+1)-1 = x) ∧ (0 : Nat)-1+1 ≠ 0 := by
  exact ⟨fun _ => rfl, by decide⟩

/-!
Example · A reversible shift with a missing value

For the natural-number map f(x) = x + 3, give a left inverse and show that zero has no preimage.

Solution. Take g(y) = y − 3. The subtraction acts on x + 3 and so never truncates. The missed targets are exactly 0, 1 and 2. Every larger y is the image of y − 3. If we change g(0) to 99, does the recovery composite notice?
-/

theorem shift :
    (∀ x : Nat, (x+3)-3 = x) ∧ (¬ ∃ x : Nat, x+3 = 0) := by
  constructor
  · intro x
    omega
  · rintro ⟨x, h⟩
    omega

/-!
Example · Where the inverse is free

Determine the exact image of the shift by three. Verify the proposed alteration to g.

Solution. A target y is reachable precisely when 3 ≤ y. Hence no call to recovery starts at zero, so the altered function still recovers x from x + 3.
-/

theorem shiftRange :
    (∀ y : Nat, (∃ x : Nat, x+3 = y) ↔ 3 ≤ y) ∧
    (∀ x : Nat, (fun y => if y = 0 then 99 else y-3) (x+3) = x) := by
  constructor
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      omega
    · intro h
      exact ⟨y-3, by omega⟩
  · intro x
    dsimp
    omega

/-!
Exercise 2.3.1 · Building a preimage

Prove that if f has a right inverse r, then f is surjective.

Hint. Given a target y, try applying the proposed right inverse to it.
-/

/-!
Solution 2.3.1. Choose an arbitrary output y. Its preimage must be an element of the domain. The function r returns precisely such an element, and its defining law verifies that applying f brings us back to y.
-/

theorem onto {A B : Type} (f : A → B) (r : B → A)
    (right : ∀ y, f (r y) = y) : ∀ y, ∃ x, f x = y := by
  intro y
  exact ⟨r y, right y⟩

/-!
Exercise 2.3.2 · When two inverse functions coincide

Suppose g is a left inverse and r a right inverse of the same f. Prove g = r.

Hint. Begin with g(y) and insert f(r(y)) in place of y.
-/

/-!
Solution 2.3.2. For each target y calculate g(y) = g(f(r(y))) = r(y). The first equality inserts the right inverse law at y. The second applies the left inverse law at r(y). Function extensionality gives g = r.
-/

theorem coincide {A B : Type} (f : A → B) (g r : B → A)
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (r y) = y) :
    g = r := by
  funext y
  calc
    g y = g (f (r y)) := congrArg g (right y).symm
    _ = r y := left (r y)

/-!
Takeaway. A left inverse recovers each input. A right inverse chooses an input for every output. Surjectivity supplies existence separately for each output. Obtaining a single function of choices is a further step.
-/

end MathBooks.Discrete.S2_3

/-!
### 2.4 · Sequences and finite sums

[Lesson in print](books/Discrete.pdf#page=37)

Scope. A prefix of length n starts at index zero and stops before n.
-/

namespace MathBooks.Discrete.S2_4

/-!
A sequence of natural numbers is a function a from Nat to Nat. We define total a n to add precisely the entries with indices 0 through n − 1. At length zero the sum is empty and equals zero. Appending entry n gives the recursive step. To prove identities for every length, establish the zero case and then derive length n + 1 from the identity at length n. Chapter 5 develops this induction principle further.

For m = 2 and n = 3, group the terms as (a(0) + a(1)) + (a(2) + a(3) + a(4)). The second group begins at the original index m, which is local index zero in the shifted sequence. What remains of the second group when n = 0?
-/

def total (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total a n + a n

/-!
Lemma · Splitting a sum at a chosen index

For any sequence a and lengths m and n, the sum of the first m + n terms equals the first m terms plus n terms from the shifted sequence i ↦ a(m + i).

Proof. Induct on the suffix length n. At zero both sides are the first m terms because an empty suffix contributes zero. For the step write b(i) = a(m + i). Assume total a (m + n) = total a m + total b n. Append the extra term a(m + n) to this identity. On the right regroup it with the suffix. Since this term is precisely b(n), the suffix becomes total b (n + 1).
-/

theorem splitSum (a : Nat → Nat) (m n : Nat) :
    total a (m+n) = total a m + total (fun i => a (m+i)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total a (m+n) + a (m+n) =
      total a m + (total (fun i => a (m+i)) n + a (m+n))
    rw [ih, Nat.add_assoc]

/-!
Example · A short arithmetic sequence

Compute the sum of the first five entries of a(i) = 4i + 2.

Solution. At the split after two terms we obtain (2 + 6) + (10 + 14 + 18) = 8 + 42 = 50. As a check, the two outside pairs each sum to twenty and the middle term is ten.
-/

theorem arithmetic : total (fun i => 4*i + 2) 5 = 50 := by
  rfl

/-!
Exercise 2.4.1 · A constant sequence

Prove that summing n copies of c gives n times c, even at n = 0.

Hint. Keep c fixed and induct on the number of copies.
-/

/-!
Solution 2.4.1. The empty sum equals zero times c. In the next step use the earlier result and append one more c. The resulting n times c plus c is the rule for multiplying by the successor of n.
-/

theorem constantSum (c n : Nat) :
    total (fun _ => c) n = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

/-!
Figure 2.4. The five new cells form an L around the original four.
-/

/-!
Exercise 2.4.2 · Odd numbers build squares

Prove that summing the first n positive odd integers gives n².

Hint. Identify the extra summand when the upper length changes from n to n + 1.
-/

/-!
Solution 2.4.2. The empty square has area zero. Extending a square of side n by one row and one column adds n cells twice and a corner. The next term 2n + 1 accounts exactly for these cells. Expand both successor factors to turn this picture into arithmetic.
-/

theorem oddSquares (n : Nat) :
    total (fun i => 2*i+1) n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih, Nat.succ_mul n (n+1), Nat.mul_succ n n]
    omega

/-!
Takeaway. Induction accounts for every length of a finite list. Now consider a list that claims to contain every subset of its own set of indices. How could you test its claim without inspecting the entire list?
-/

end MathBooks.Discrete.S2_4

/-!
### 2.5 · Cardinality and the diagonal argument

[Lesson in print](books/Discrete.pdf#page=40)

Scope. The diagonal construction changes the entry at its own index for each proposed row.
-/

namespace MathBooks.Discrete.S2_5

/-!
Two sets have equal cardinality when a bijection pairs their elements. This definition works for infinite sets, where a proper subset can have the same size as its parent. A set is countably infinite if it can be paired bijectively with Nat. An attempted enumeration of subsets of A by elements of A is a function F with a row F x for each index x. Each row is itself a membership predicate.

Imagine a proposed list of all subsets indexed by the elements of A. At position i, choose the opposite membership decision from that of the proposed subset at i. A putative index for this new subset would force its own entry to disagree with itself.
-/

def diagonal {A : Type} (F : A → A → Prop) : A → Prop :=
  fun x => ¬F x x

/-!
Theorem · Cantor’s diagonal obstruction

For every type A, no map F from A to its power set is surjective.

Proof. Assume every subset occurs as a row. Form D : A → Prop by including x precisely when row x omits x. Choose d : A satisfying F d = D, an equality of predicates. Evaluating both sides at d gives P ↔ ¬P for P meaning F d d. The forward direction refutes P, since a proof of P would refute itself. The reverse direction then supplies P, a contradiction.
-/

theorem cantor {A : Type} (F : A → A → Prop) :
    ¬ (∀ S : A → Prop, ∃ d, F d = S) := by
  intro onto
  obtain ⟨d, row⟩ := onto (diagonal F)
  have paradox : F d d ↔ ¬F d d := by
    exact Iff.of_eq (congrFun row d)
  have neg : ¬F d d := fun p => paradox.mp p p
  exact neg (paradox.mpr neg)

/-!
Figure 2.5. Complement only the marked diagonal entries. The row n tests k < n.
-/

/-!
Example · Computing the missing set

Let row n be the set of naturals strictly below n. Compute the diagonal subset.

Solution. At its own index each row asks whether n < n. This fails by irreflexivity. Flipping every answer therefore puts every natural into the diagonal subset.
-/

theorem initialSegments :
    diagonal (fun n k : Nat => k < n) = (fun _ => True) := by
  funext n
  exact propext ⟨fun _ => trivial, fun _ => Nat.lt_irrefl n⟩

/-!
Exercise 2.5.1 · An injection into the power set

Prove that distinct elements have distinct singleton sets. Formulate the proof as cancellation of singleton equality.

Hint. Test membership of the first element in both singleton predicates.
-/

/-!
Solution 2.5.1. Suppose the singletons of a and b agree. The element a belongs to the first because a = a. Transport its membership to the second, obtaining a = b. Thus the singleton assignment embeds A into its power set even though no map from A can cover that power set.
-/

theorem singletonInj {A : Type} (a b : A)
    (h : (fun x => x = a) = (fun x => x = b)) : a = b := by
  exact Eq.mp (congrFun h a) rfl

/-!
Exercise 2.5.2 · Infinite even numbers

Show that n ↦ 2n pairs the naturals bijectively with the even naturals. Express the target by the condition m % 2 = 0.

Hint. Use division by two to recover a preimage. Check both the evenness condition and uniqueness.
-/

/-!
Solution 2.5.2. In evens the first conjunct places every double in the target. The second supplies a preimage m / 2 for each even m, using its zero remainder. The third proves uniqueness by cancelling the positive factor two. Explicitly, halving after doubling gives (2n)/2 = n for every natural n, whereas doubling after halving gives 2(m/2) = m only for even m.
-/

theorem evens :
    (∀ n : Nat, (2*n) % 2 = 0) ∧
    (∀ m : Nat, m % 2 = 0 → ∃ n, 2*n = m) ∧
    (∀ n k : Nat, 2*n = 2*k → n = k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    omega
  · intro m even
    exact ⟨m/2, by omega⟩
  · intro n k eq
    omega

/-!
Lemma · Both journeys for even numbers

Verify the two inverse laws and determine which inputs the second one permits.

Proof. Division of 2n by two has quotient n. For m = 2q + r with r equal to zero or one, doubling the quotient returns 2q. This equals m exactly when r is zero.
-/

theorem evenComposites :
    (∀ n : Nat, (2*n)/2 = n) ∧
    (∀ m : Nat, 2*(m/2) = m ↔ m % 2 = 0) := by
  constructor <;> intro n <;> omega

/-!
Takeaway. Diagonalization constructs the missing subset from the attempted enumeration itself. There is no need to identify a single subset omitted by every possible enumeration.
-/

end MathBooks.Discrete.S2_5

/-!
### 2.6 · Composing two-by-two transformations

[Lesson in print](books/Discrete.pdf#page=42)

Scope. Matrix multiplication follows composition. The rightmost transformation acts first.
-/

namespace MathBooks.Discrete.S2_6

/-!
In a three-row, five-column grid, (1,3) selects the second row and fourth column when numbering starts at zero. A matrix returns a number at that address. A relation returns a proposition. We now use two rows and two columns with entries in Nat. Addition and multiplication count ways to move between states. Ordinary subtraction need not stay in Nat.

Write M with rows (a,b) and (c,d), N with rows (e,f) and (g,h). In time order a column v first becomes Nv and then M(Nv). In the product MN the first map N stands on the right. For v = (x,y), the first coordinate is a(ex + fy) + b(gx + hy) = (ae + bg)x + (af + bh)y. A row of M has met each column of N. Predict the second coordinate before checking prod.
-/

structure Mat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq

def act (m : Mat) (v : Nat × Nat) :=
  (m.a*v.1 + m.b*v.2, m.c*v.1 + m.d*v.2)
def prod (m n : Mat) : Mat :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩

/-!
Theorem · Composition gives multiplication

For every pair of matrices M and N and every column v, acting by MN gives the same column as acting first by N and then by M.

Proof. The expansion above gives agreement of the first coordinates. For the second expand c(ex + fy) + d(gx + hy) = (ce + dg)x + (cf + dh)y. Both rows now agree with the action of MN. Each expansion uses distributivity and rearrangement of sums, valid for natural entries.
-/

theorem compose (m n : Mat) (v : Nat × Nat) :
    act (prod m n) v = act m (act n v) := by
  simp [act, prod, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
        Nat.add_assoc, Nat.add_left_comm]

/-!
Example · A two-step update

The rule (x, y) ↦ (x + y, x) starts at (3, 2). One step gives (5, 3). Pause and predict the next pair before applying the square of the matrix.

Solution. The matrix has rows (1, 1) and (1, 0). Its square has rows (2, 1) and (1, 1), sending (3, 2) to (8, 5). Direct iteration visits (5, 3) on the way.
-/

theorem twoSteps :
    let m : Mat := ⟨1, 1, 1, 0⟩
    act (prod m m) (3, 2) = (8, 5) := by
  rfl

/-!
Exercise 2.6.1 · The order of two operations

Let S swap the coordinates and P keep only the first coordinate, replacing the second by zero. Show SP and PS differ.

Hint. Try the column with a one in the first position and a zero in the second.
-/

/-!
Figure 2.6. Read each row in time order from left to right.
-/

/-!
Solution 2.6.1. For SP the journey is (1,0) → (1,0) → (0,1). For PS it is (1,0) → (0,1) → (0,0). The first time step is the rightmost factor in each product. Unequal outputs certify distinct products.
-/

theorem orderMatters :
    let s : Mat := ⟨0, 1, 1, 0⟩
    let p : Mat := ⟨1, 0, 0, 0⟩
    prod s p ≠ prod p s := by
  decide

/-!
Exercise 2.6.2 · Determine a matrix by two tests

If M and N agree on the columns (1, 0) and (0, 1), prove M = N.

Hint. Read off one column of each matrix at a time.
-/

/-!
Solution 2.6.2. Acting on (1,0) returns (a,c), so h identifies the two first-column entries. Acting on (0,1) returns (b,d), so k identifies both remaining entries. Substitute all four equalities. The two matrices now have identical fields.
-/

theorem twoTests (m n : Mat)
    (h : act m (1,0) = act n (1,0))
    (k : act m (0,1) = act n (0,1)) : m = n := by
  cases m
  cases n
  simp [act] at h k
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := k
  rfl

/-!
Takeaway. Two columns determine a matrix. In a single recording assembled from two streams, which two families of positions determine the entire recording?
-/

end MathBooks.Discrete.S2_6

/-!
### 2.R · Interleaving two sequences

[Lesson in print](books/Discrete.pdf#page=45)

Scope. Each output index selects one stream by its remainder and one entry by its quotient.
-/

namespace MathBooks.Discrete.S2_R

/-!
Two instruments produce readings in a common type A. A recorder alternates their outputs, beginning with the first instrument. Can the original streams be recovered without losing any observations? Represent a stream by a function on Nat. The quotient n / 2 identifies the source index and the remainder n % 2 selects the source. We will prove that the interleaving map is a bijection between pairs of streams and single streams.

Trace the chapter challenge. Both 4 = 2·2 + 0 and 5 = 2·2 + 1 have local index 2. Position 4 selects the left reading and position 5 selects the right one.
-/

/-!
Figure 2.R. The quotient locates a reading and the remainder selects the source.
-/

abbrev StreamOf (A : Type) := Nat → A
def weave {A : Type} (p : StreamOf A × StreamOf A) : StreamOf A :=
  fun n => if n % 2 = 0 then p.1 (n/2) else p.2 (n/2)
def separate {A : Type} (s : StreamOf A) :=
  (fun i => s (2*i), fun i => s (2*i+1))

/-!
Theorem · Recovery of each source

For every pair p, separating the interleaved stream returns p.

Proof. The result is a pair of functions, so prove equality one coordinate at a time and at an arbitrary index i. The even position 2i selects the first source, while 2i + 1 selects the second. Both positions have integer quotient i on division by two. This yields equality of both entire streams.
-/

theorem recover {A : Type} (p : StreamOf A × StreamOf A) :
    separate (weave p) = p := by
  apply Prod.ext  -- equality of pairs becomes two stream equalities
  · funext i  -- equality of streams becomes equality at an index
    change weave p (2*i) = p.1 i
    unfold weave
    rw [ite_eq_left (by omega), show 2*i/2 = i by omega]
  · funext i
    change weave p (2*i+1) = p.2 i
    unfold weave
    rw [ite_eq_right (by omega), show (2*i+1)/2 = i by omega]

/-!
Example · Decoding two consecutive readings

The first stream at index i gives 10i and the second gives 10i + 7. Find the readings at positions 18 and 19 of the interleaving.

Solution. Both positions have quotient nine on division by two. Index 18 is even and selects 90. Index 19 is odd and selects 97.
-/

theorem readings :
    let p := (fun i : Nat => 10*i, fun i : Nat => 10*i+7)
    (weave p 18, weave p 19) = (90, 97) := by
  rfl

/-!
Exercise 2.R.1 · No collision of stream pairs

Prove that two pairs producing identical interleavings must be equal.

Hint. Apply the separating function to both recordings.
-/

/-!
Solution 2.R.1. Apply the separating function to the equality of recordings. Both sides simplify by the recovery theorem. No assumptions on equality tests for the individual readings are needed.
-/

theorem injective {A : Type} (p q : StreamOf A × StreamOf A)
    (h : weave p = weave q) : p = q := by
  have eq := congrArg separate h
  rw [recover, recover] at eq
  exact eq

/-!
Exercise 2.R.2 · Every recording can occur

For any stream s, prove that weaving its separated streams returns s. Identify the preimage this supplies.

Hint. For a general index divide by two and split on its remainder.
-/

/-!
Solution 2.R.2. Choose the pair separate s. At position n the algorithm reads s at twice the quotient, plus one exactly in the odd case. The division identity shows this is n in both cases. Every coordinate therefore agrees with s.
-/

theorem replay {A : Type} (s : StreamOf A) :
    weave (separate s) = s := by
  funext n
  unfold weave separate
  split
  · change s (2*(n/2)) = s n
    exact congrArg s (by omega)
  · change s (2*(n/2)+1) = s n
    exact congrArg s (by omega)

/-!
Figure 2.Ra. The domain of each identity fixes what it guarantees.
-/

/-!
Takeaway. Recovery alone proves injectivity of weave. Replay supplies surjectivity. In the example the first four outputs are 0, 7, 10 and 17. Erase position 1. The first reading of the second instrument is now unknown. If two different values are possible, changing only this reading leaves every retained output unchanged.
-/

/-!
Example · Losing one position

Show that different recordings can agree at every position except the first odd position, yet decode to different stream pairs.

Solution. Use a silent Boolean recording and another that is true only at position 1. They agree everywhere else. At index zero the second decoded streams disagree, so the two pairs cannot coincide.
-/

theorem lostPosition :
    ∃ s t : StreamOf Bool, (∀ i, i ≠ 1 → s i = t i) ∧
      separate s ≠ separate t := by
  refine ⟨fun _ => false, fun i => decide (i = 1), ?_, ?_⟩
  · intro i hi
    simp [hi]
  · intro same
    have bad : false = true := congrArg (fun p => p.2 0) same
    exact Bool.false_ne_true bad

end MathBooks.Discrete.S2_R

/-!
## 3. Algorithms and growth

[Read in the PDF](books/Discrete.pdf#page=48)

Prerequisites. Recall induction on lengths from Section 2.4. We introduce list notation here. Appendix B relates powers of two to the binary search budget.

Each shaded cell in the opening picture is still a possible first failing position. A probe is an actual test at one specified position. Starting with 8 through 15 as candidates, predict which cells a successful probe at 11 eliminates. Keep your prediction for Section 3.R.

For a list that contains the key twice, three contracts give different kinds of answer. A membership test says yes, a search for the first occurrence returns a position, and a count returns two. We first prove the membership test correct. Then we count the comparisons it uses.

Scope. Cost counts comparisons. Binary search assumes a monotone test with a specified cut and counts available rounds.
-/

/-!
### 3.1 · A search with a precise contract

[Lesson in print](books/Discrete.pdf#page=48)

Scope. An unsuccessful search must exclude the target throughout the original input.
-/

namespace MathBooks.Discrete.S3_1

/-!
An algorithm describes how to turn allowed inputs into a result using finitely many steps. Our first input is a natural key k and a finite list of natural numbers. The requested output is true exactly when the key occurs. The pattern \[\] denotes the empty list and x :: xs denotes a first element x followed by a list xs. Each recursive call removes this first element. The strict decrease in length guarantees termination.

Induction follows the two list constructors. On a nonempty list the test is a short-circuit alternative. Either the key equals the head or the scan succeeds on the tail. These are exactly the two ways to prove membership in x :: xs.
-/

def scan (k : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if k = x then true else scan k xs

/-!
Theorem · Correctness of linear search

For every key k and every list xs, scan k xs returns true if and only if k belongs to xs.

Proof. Induct on the list. An empty list offers no occurrence and returns false. For x :: xs, separate the case k = x. The first element certifies membership and the algorithm stops. Otherwise membership reduces to occurrence in the tail. The algorithm also passes to that tail, where the induction hypothesis identifies the two conditions.
-/

theorem scanSpec (k : Nat) (xs : List Nat) :
    scan k xs = true ↔ k ∈ xs := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    by_cases h : k = x
    · simp [scan, h]
    · simp [scan, h, ih]

/-!
Figure 3.1. On the list 8, 3, 5, 3 a successful head test ends the run.
-/

/-!
Example · Tracing a repeated key

Search \[8, 3, 5, 3\] for 3 and for 4. Which Boolean pair results?

Solution. The comparison with 8 fails in both searches. The next head 3 settles the first search, even though 3 occurs again. For 4 neither remaining head matches, so the empty list supplies false.
-/

theorem tracePair :
    (scan 3 [8,3,5,3], scan 4 [8,3,5,3]) = (true, false) := by
  rfl

/-!
Exercise 3.1.1 · An unsuccessful search

Prove that scan returns false exactly when the key is absent.

Hint. Relate failure to the negation of success using the two possible Boolean values.
-/

/-!
Solution 3.1.1. Assume scan returned false. If the key belonged to the list, the reverse implication of scanSpec, called mpr, would force true. Conversely, given absence, split on the returned Boolean. A false result finishes the proof. A true result gives membership by the forward implication mp, contradicting absence.
-/

theorem miss (k : Nat) (xs : List Nat) :
    scan k xs = false ↔ k ∉ xs := by
  constructor
  · intro h mem
    have hit := (scanSpec k xs).mpr mem
    rw [h] at hit
    contradiction
  · intro absent
    cases e : scan k xs with
    | false => rfl
    | true => exact (absent ((scanSpec k xs).mp e)).elim

/-!
Exercise 3.1.2 · Two independent chunks

Write ++ for concatenation. Prove that scanning xs ++ ys succeeds exactly when at least one of the separate scans succeeds.

Hint. Translate the scan statement into membership before splitting the concatenation.
-/

/-!
Solution 3.1.2. Replace each success condition by its corresponding membership claim. Membership in a concatenation is the disjunction of membership in its two pieces. This equivalence also covers empty pieces and keys present in both.
-/

theorem chunks (k : Nat) (xs ys : List Nat) :
    scan k (xs ++ ys) = true ↔
      scan k xs = true ∨ scan k ys = true := by
  rw [scanSpec, scanSpec, scanSpec, List.mem_append]

/-!
Takeaway. Search the concatenation of \[8,3\] and \[5,3\] for 3. The first chunk succeeds, so a sequential scan never inspects the second, even though it too contains 3. The theorem specifies the Boolean answer. Section 3.3 supplies a separate model of work.
-/

end MathBooks.Discrete.S3_1

/-!
### 3.2 · Growth bounds with explicit witnesses

[Lesson in print](books/Discrete.pdf#page=51)

Scope. A growth bound uses fixed constants beyond a threshold independent of the input size.
-/

namespace MathBooks.Discrete.S3_2

/-!
For natural-valued functions f and g, write f = O(g) when fixed natural numbers c > 0 and N exist such that f(n) ≤ c g(n) for every n ≥ N. We model this statement by Bound f g. The constant absorbs a fixed factor and the threshold discards a finite initial segment. A reverse bound as well gives the two-sided growth class Θ(g). The order of the quantifiers prevents c from growing with n.

In the two estimates below, which threshold lets us use both at once? Which multiplier remains after we substitute the second estimate into the first?
-/

/-!
Figure 3.2. Choose both witnesses before an input n is announced.
-/

def Bound (f g : Nat → Nat) : Prop :=
  ∃ c N : Nat, 0 < c ∧ ∀ n, N ≤ n → f n ≤ c * g n

/-!
Witnesses. Choose c = 6 and N = 9. Both numbers are fixed before n is known.

Eventual inequality. At any n ≥ 9 we have f(n) ≤ 2g(n) ≤ 2·3h(n) = 6h(n). A factor chosen after n was revealed could hide the actual growth.
-/

/-!
Theorem · Composing two growth bounds

If f = O(g) and g = O(h), then f = O(h).

Proof. Extract constants a and b and thresholds M and N. Use the larger threshold so both estimates apply simultaneously. The chain f(n) ≤ a g(n) ≤ a(b h(n)) holds because multiplication by a preserves order. Regroup the last expression as (ab) h(n). The product ab is positive and independent of n, as required.
-/

theorem transitive {f g h : Nat → Nat}
    (fg : Bound f g) (gh : Bound g h) : Bound f h := by
  obtain ⟨a, M, ha, u⟩ := fg
  obtain ⟨b, N, hb, v⟩ := gh
  refine ⟨a*b, max M N, Nat.mul_pos ha hb, ?_⟩
  intro n hn
  have i : M ≤ n := by omega
  have j : N ≤ n := by omega
  rw [Nat.mul_assoc]
  exact Nat.le_trans (u n i) (Nat.mul_le_mul_left a (v n j))

/-!
Example · Absorbing a fixed startup cost

Find a bound for 7n + 24 relative to n using constant eight. How late must the estimate begin?

Solution. The inequality 7n + 24 ≤ 8n reduces to 24 ≤ n. At n = 23 the comparison is 185 ≤ 184, which fails. At n = 24 it is 192 ≤ 192, now true. The reduction proves the bound persists for all larger n, so 24 is the earliest threshold with constant eight.
-/

theorem startup :
    Bound (fun n => 7*n+24) (fun n => n) ∧
    ∀ n : Nat, 7*n+24 ≤ 8*n ↔ 24 ≤ n := by
  refine ⟨⟨8, 24, by decide, ?_⟩, ?_⟩
  · intro n hn
    change 7*n+24 ≤ 8*n
    omega
  · intro n
    omega

/-!
Exercise 3.2.1 · Adding two phases

If f and g each belong to O(h), prove that their pointwise sum also belongs to O(h).

Hint. Add the multipliers and take the later of the two thresholds.
-/

/-!
Solution 3.2.1. Use the later threshold and add f(n) ≤ ah(n) to g(n) ≤ bh(n). Factoring h(n) gives multiplier a + b. The distinction is in the operation. Adding independent phases adds multipliers, whereas substituting one estimate into another multiplies them.
-/

theorem phases {f g h : Nat → Nat}
    (fh : Bound f h) (gh : Bound g h) :
    Bound (fun n => f n + g n) h := by
  obtain ⟨a, M, ha, u⟩ := fh
  obtain ⟨b, N, hb, v⟩ := gh
  refine ⟨a+b, max M N, by omega, ?_⟩
  intro n hn
  rw [Nat.add_mul]
  exact Nat.add_le_add (u n (by omega)) (v n (by omega))

/-!
Exercise 3.2.2 · A quadratic cannot fit a linear bound

Disprove the claim that n² = O(n).

Hint. Once c and N have been fixed, choose n larger than both.
-/

/-!
Solution 3.2.2. Fix proposed witnesses c and N and choose n = c + N + 1. Cutoff test. Since n ≥ N, the estimate must hold here. Growth test. Since n > c and n > 0, multiplication by n gives cn < n². This contradicts the estimate n² ≤ cn at exactly the chosen input.
-/

theorem quadratic :
    ¬ Bound (fun n => n*n) (fun n => n) := by
  rintro ⟨c, N, _, h⟩
  let n := c+N+1
  have bad : c*n < n*n :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact (Nat.not_lt_of_ge (h n (by omega))) bad

/-!
Example · The opposite comparison

Does linear growth admit a quadratic upper bound?

Solution. Choose multiplier one and threshold one. Multiplying 1 ≤ n by n gives n ≤ n² for each n above or at the threshold.
-/

theorem linearUnderSquare :
    Bound (fun n => n) (fun n => n*n) := by
  refine ⟨1, 1, by decide, ?_⟩
  intro n h
  simpa using Nat.mul_le_mul_right n h

/-!
Takeaway. The equals sign in f = O(g) is conventional. A bound has a direction. The quadratic example explains why reading it as an ordinary symmetric equality can produce false conclusions.
-/

end MathBooks.Discrete.S3_2

/-!
### 3.3 · Counting comparisons exactly

[Lesson in print](books/Discrete.pdf#page=53)

Scope. Exact comparison counts depend on the chosen algorithm and cost model.
-/

namespace MathBooks.Discrete.S3_3

/-!
Charge one unit for comparing the key with a head, even if it matches. An empty list costs zero comparisons. We count neither access to a node nor the return operation. Our goal is the maximum over all lists of a fixed length. We need both a bound for every run and an input attaining it.
-/

def cost (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if k = x then 1 else cost k xs + 1

/-!
Lemma · A length bound on every run

For every natural key k and list xs, the comparison count is at most the length of xs.

Proof. Induct on the list. The empty list costs zero. If the head matches, the cost is one. This can be strictly below the length when the tail is nonempty. Otherwise add one to the tail cost, bounded by the tail length by induction. Adding one restores the full length bound in the second case. These cases cover every run.
-/

theorem upper (k : Nat) (xs : List Nat) :
    cost k xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [cost, List.length_cons]
    split <;> omega

/-!
Figure 3.3. Compare the key 9 with each marked head. A dash means no comparison.
-/

/-!
Example · Same length, different work

Compare the costs of finding 9 in \[9, 2, 4, 9\] and \[2, 4, 7, 9\].

Solution. The first two rows give costs one and four. The third row has the same cost as the second but ends in failure. Cost alone cannot determine the Boolean answer.
-/

theorem earlyLate :
    (cost 9 [9,2,4,9], cost 9 [2,4,7,9]) = (1, 4) := by
  rfl

/-!
Exercise 3.3.1 · Every miss is expensive

Prove that an absent key causes exactly as many comparisons as there are entries.

Hint. Why must every head comparison fail? Apply the same observation to the tail.
-/

/-!
Solution 3.3.1. Induct on the list. An empty list needs no comparisons. In a nonempty list absence excludes both a head match and membership in the tail. Thus the head costs one and forces a recursive call. By induction that call costs the full tail length. In terms of scan, miss in Section 3.1 characterizes exactly the same absent inputs.
-/

theorem fullMiss (k : Nat) (xs : List Nat) (h : k ∉ xs) :
    cost k xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne : k ≠ x := fun e => h (List.mem_cons.mpr (.inl e))
    have absent : k ∉ xs :=
      fun m => h (List.mem_cons.mpr (.inr m))
    rw [cost, ite_eq_right ne, ih absent, List.length_cons]

/-!
Exercise 3.3.2 · Attaining the bound at every length

For every length n and key k, exhibit a list of length n for which the cost equals n.

Hint. Repeat a number that cannot equal the key. Include the empty list.
-/

/-!
Solution 3.3.2. Order of choices. Fix k, accept any length n, then construct the list xs. Choose n copies of k + 1. This avoids k and therefore reaches cost n by fullMiss, including when n = 0. Together with upper this determines the worst case for each n.
-/

theorem tight (k n : Nat) :
    ∃ xs : List Nat, xs.length = n ∧ cost k xs = n := by
  refine ⟨List.replicate n (k+1), List.length_replicate, ?_⟩
  have absent : k ∉ List.replicate n (k+1) := by
    simp
  rw [fullMiss k _ absent, List.length_replicate]

/-!
Theorem · Short-circuiting a successful chunk

If the first chunk contains the key, prove that appending any second chunk leaves its cost unchanged.

Proof. Induct on the first chunk. The empty case contradicts membership. At a matching head the cost is one in both lists. At a mismatch, membership must be in the tail, whose two costs agree by induction. Add one for the failed test.
-/

theorem stopInFirst (k : Nat) (xs ys : List Nat) (h : k ∈ xs) :
    cost k (xs ++ ys) = cost k xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases eq : k = x
    · simp [cost, eq]
    · have tail := (List.mem_cons.mp h).resolve_left eq
      simp [cost, eq, ih tail]

/-!
Takeaway. A universal upper bound and a family attaining it establish the worst case. An average would require a probability distribution on inputs. A last-position hit and a complete miss can each attain the maximum.
-/

end MathBooks.Discrete.S3_3

/-!
### 3.R · A binary search guarantee

[Lesson in print](books/Discrete.pdf#page=56)

Scope. The cut test is monotone. The number of candidates exceeds the interval width by one.
-/

namespace MathBooks.Discrete.S3_R

/-!
A monotone Boolean test returns true below a cut b and false from b onward. Given bounds l ≤ b ≤ r, binary search probes the midpoint m. A true answer replaces l by m + 1. A false answer replaces r by m. We give the search k rounds and make it return its current lower bound when the rounds run out. A closed interval has r − l + 1 candidate cuts, including both endpoints.

For bounds 8 and 15 the candidates are 8, 9, 10, 11, 12, 13, 14 and 15. Width seven means eight candidates. With two candidates l and l + 1 the midpoint is l. Success discards that position, leaving l + 1. Failure keeps l as the sole candidate. For a singleton, all remaining probes fail at the cut and leave the singleton unchanged.
-/

def Cut (test : Nat → Bool) (b : Nat) : Prop :=
  ∀ i, test i = true ↔ i < b
def seek (test : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | k+1, l, r =>
    let m := (l+r)/2
    if test m then seek test k (m+1) r
    else seek test k l m

/-!
Lemma · Keeping the cut in one step

Assume l ≤ b ≤ r and let m be the integer midpoint. Show that a successful probe leaves the cut in the right interval excluding m, while failure leaves it in the left interval including m.

Proof. Success means m < b by the cut law, so m + 1 ≤ b. Failure rules out m < b, giving b ≤ m. In each case the unchanged outer bound was part of the hypothesis.
-/

theorem keepCut (test : Nat → Bool) (b l r : Nat)
    (law : Cut test b) (lo : l ≤ b) (hi : b ≤ r) :
    let m := (l+r)/2
    (test m = true → m+1 ≤ b ∧ b ≤ r) ∧
    (test m = false → l ≤ b ∧ b ≤ m) := by
  intro m
  constructor
  · exact fun yes => ⟨(law m).mp yes, hi⟩
  · intro no
    refine ⟨lo, Nat.le_of_not_gt ?_⟩
    intro lt
    have yes := (law m).mpr lt
    rw [no] at yes
    contradiction

/-!
Theorem · A budget of k probes

Suppose test has cut b with l ≤ b ≤ r. If r − l < 2^k, then seek test k l r returns b.

Proof. The strict width bound r − l < 2^k is equivalent to the weak count bound r − l + 1 ≤ 2^k. Induct on k with both endpoints free. With zero rounds exactly one candidate remains. With k + 1 rounds the width w is below 2·2^k. The left interval has width ⌊w/2⌋. When possible, the right has width w − ⌊w/2⌋ − 1. Both are below 2^k. By keepCut the chosen interval still contains b, so the induction hypothesis applies.
-/

theorem correct (test : Nat → Bool) (b : Nat) (h : Cut test b)
    (k l r : Nat) (lo : l ≤ b) (hi : b ≤ r)
    (width : r-l < 2^k) : seek test k l r = b := by
  induction k generalizing l r with
  | zero =>
    rw [seek]
    simp at width
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at width
    rw [seek]
    simp only [h _]
    split
    · apply ih <;> omega
    · apply ih <;> omega

/-!
Figure 3.R. The shaded candidates at the start of the chapter shrink to one cut.
-/

/-!
Example · Locating the first failure

Use three probes for a test that is true below 13. Start with bounds 8 and 15.

Solution. The midpoint 11 succeeds, leaving \[12, 15\]. At 13 the test fails, leaving \[12, 13\]. Success at 12 makes both endpoints 13. The original eight candidates fit exactly into the budget.
-/

theorem findCut :
    seek (fun i => decide (i < 13)) 3 8 15 = 13 := by
  rfl

/-!
Exercise 3.R.1 · Too few rounds

Find a cut on \[0, 4\] where two probes return the wrong answer. Verify both the cut property and the returned value.

Hint. Five possible cuts give more possibilities than two binary replies can distinguish.
-/

/-!
Figure 3.Ra. Both candidates agree with the two replies.
-/

/-!
Solution 3.R.1. Let the test return true exactly below b = 1. Both 2 and 1 fail. The surviving candidates are 0 and 1, with no probes left. Returning the lower bound 0 is wrong because the actual cut is 1. This counterexample refutes the shorter run of seek. A lower bound for all decision procedures requires a separate argument about answer histories, as in Section 11.2.
-/

theorem insufficient :
    let t := fun i : Nat => decide (i < 1)
    Cut t 1 ∧ seek t 2 0 4 = 0 := by
  refine ⟨?_, rfl⟩
  intro i
  simp

/-!
Exercise 3.R.2 · An exact range of possible answers

Prove that ten probes recover any cut b between 0 and 1023, inclusive, for every test satisfying Cut test b.

Hint. Count cuts rather than gaps and compare with the tenth power of two.
-/

/-!
Solution 3.R.2. The width is 1023 and 2^10 equals 1024. The lower bound follows because b is natural. Supply these inequalities and the cut law to the budget theorem. The result holds simultaneously for all 1024 positions.
-/

theorem tenProbes (test : Nat → Bool) (b : Nat)
    (h : Cut test b) (hi : b ≤ 1023) :
    seek test 10 0 1023 = b := by
  exact correct test b h 10 0 1023 (Nat.zero_le b) hi (by decide)

/-!
Takeaway. The budget concerns probes, each treated as one operation. If evaluating the test is expensive, this bound must be combined with a separate estimate for each test evaluation.
-/

end MathBooks.Discrete.S3_R

/-!
## 4. Number theory and cryptography

[Read in the PDF](books/Discrete.pdf#page=60)

Prerequisites. Use multiplication, natural quotients and the inverse maps of 2.3.

Suppose a wheel with six stops starts at zero. After 17 moves, 17 = 6·2 + 5 records two completed circuits and position five. For a positive divisor d the remainder r always satisfies 0 ≤ r < d. Which part of this description changes when the wheel turns once more through all six stops?

We will track positions on clocks and in a row of memory banks. At the end, read the two rows of the opening timeline as event times beginning at zero and find a simultaneous event.

Scope. The bank theorem uses eight banks and stride three. Encoding results establish round trips only.
-/

/-!
### 4.1 · Divisibility and remainders

[Lesson in print](books/Discrete.pdf#page=60)

Scope. The familiar strict bound on the remainder assumes a positive divisor.
-/

namespace MathBooks.Discrete.S4_1

/-!
A machine packs n items exactly into trays of d slots if n = d·k for some natural number k. We write d ∣ n and call k the witness. This product definition still makes sense at d = 0. Only n = 0 is then possible, since 0·k = 0 for every k. No division by zero is needed.

When d > 0, division gives n = d·q + r with 0 ≤ r < d. The state on a clock of size d is this remainder, written n % d. Two counts are congruent modulo d when they have the same state.
-/

/-!
Lemma · Closure under linear combinations

If d divides both a and b, then d divides r·a + s·b for arbitrary natural coefficients r and s. This statement covers nonnegative combinations. An integer difference needs a different domain or an additional subtraction argument.

Proof. Choose u and v with a = d·u and b = d·v. Substitution gives r·(d·u) + s·(d·v). Move d to the front of each product and distribute backwards. The expression is d·(r·u + s·v), which supplies the required witness. No cancellation was used, so zero is allowed.
-/

theorem combine (d a b r s : Nat) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ r * a + s * b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨r * u + s * v, by rw [Nat.mul_add]; ac_rfl⟩

/-!
Example · Inventory

Can 14 batches of 18 and 5 batches of 30 fill trays of six without gaps?

Solution. Since 18 = 6·3 and 30 = 6·5, the witness multiplying six is 14·3 + 5·5 = 67 trays. Check the result independently. The two orders total 252 + 150 = 402 items, exactly 6·67.
-/

theorem trays : 6 ∣ 14 * 18 + 5 * 30 :=
  combine 6 18 30 14 5 ⟨3, rfl⟩ ⟨5, rfl⟩

/-!
Example · Counting full trays

Check the numerical witness in the inventory computation.

Solution. Multiplication gives 14·3 + 5·5 = 42 + 25 = 67. The combined item count is six times this number.
-/

theorem trayWitness :
    14*3 + 5*5 = 67 ∧ 14*18 + 5*30 = 6*67 := by decide

/-!
Exercise 4.1.1 · Zero as divisor

Characterize all natural n such that 0 ∣ n.

Hint. Unfold divisibility as an equation involving a product by zero.
-/

/-!
Solution 4.1.1. A witness would give n = 0·k, which forces n = 0. In the other direction, k = 0 is already a witness. A prohibition on division by zero would be irrelevant to this existential definition.
-/

theorem zeroDivides (n : Nat) : 0 ∣ n ↔ n = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    simpa using hk
  · rintro rfl
    exact ⟨0, rfl⟩

/-!
Exercise 4.1.2 · Whole revolutions

Show that adding k full turns leaves the remainder of x unchanged for every positive modulus m.

Hint. Decompose x into its quotient and remainder. Which part changes after a full turn?
-/

/-!
Solution 4.1.2. Write x = m·q + r with r < m. After the addition the quotient becomes q + k and the same r remains in range. The library packages this consequence of the division algorithm for all natural m.
-/

theorem revolutions (x m k : Nat) (_hm : 0 < m) :
    (x + m * k) % m = x % m :=
  Nat.add_mul_mod_self_left x m k

/-!
Takeaway. The opening wheel ends at 17 % 6 = 5. One full turn later, 23 % 6 = 5. Adding any number of full turns has the same effect on position.
-/

end MathBooks.Discrete.S4_1

/-!
### 4.2 · Binary digits and a decoding algorithm

[Lesson in print](books/Discrete.pdf#page=63)

Scope. Leading zeros may change a digit list without changing its high-first value.
-/

namespace MathBooks.Discrete.S4_2

/-!
A natural number has a unique decomposition into twice its quotient by two plus a bit. Iterating this observation produces the low bit first. Our decoder therefore reads a list of Booleans in little-endian order. A head bit contributes either zero or one, and every remaining place value doubles. The empty word represents zero. Writing 0 or 1 for a bit is convenient on paper, while Lean keeps bits separate from natural numbers.

Read the head of the displayed list at the left. It has weight one. The weights of the remaining bits would begin at one if we read the tail alone. Multiplication by two changes them to 2, 4, 8 and so on.
-/

/-!
Figure 4.2. The leftmost digit is the head passed to value.
-/

def bit (b : Bool) : Nat := if b then 1 else 0
def value : List Bool → Nat
  | [] => 0
  | b :: bs => bit b + 2 * value bs

/-!
Theorem · A bound from word length

Every word w represents a natural number strictly less than 2 raised to the length of w.

Proof. The empty word has value 0 < 1. Assume the tail has value v < 2ᵏ. Its largest possible value is 2ᵏ − 1. Adding a head bit gives at most 1 + 2(2ᵏ − 1) = 2ᵏ⁺¹ − 1. In Lean, splitting on the bit leaves only linear inequalities in v and 2ᵏ.
-/

theorem fits (w : List Bool) : value w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    rw [List.length_cons, Nat.pow_succ, value]
    cases b <;> simp only [bit, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-!
Example · Bit order

Decode \[true, false, true, true\].

Solution. In list order the bits of thirteen are 1, 0, 1, 1 with weights 1, 2, 4, 8. The sum is 1 + 4 + 8 = 13. The usual printed numeral for this same number is 1101, most significant bit first. Reading the printed numeral 1011 instead would give eleven.
-/

theorem thirteen : value [true, false, true, true] = 13 := rfl

/-!
Exercise 4.2.1 · Read one digit

Recover the head bit using only the remainder of the decoded word modulo two.

Hint. What is the parity of the doubled tail?
-/

/-!
Solution 4.2.1. All tail terms have a factor of two. Discard them by the whole-turn law of Section 4.1. The bit itself is 0 or 1, so reducing it modulo two returns the bit unchanged.
-/

theorem low (b : Bool) (bs : List Bool) :
    value (b :: bs) % 2 = bit b := by
  rw [value, Nat.add_mul_mod_self_left]
  cases b <;> rfl

/-!
Exercise 4.2.2 · Padding

Prove that appending a false bit at the high end preserves the represented number for every word.

Hint. Induct on the word and look first at the empty list.
-/

/-!
Solution 4.2.2. At length zero the padded word is a single zero. At a positive length the head contribution is unchanged. Apply the induction hypothesis to the padded tail before doubling it.
-/

theorem pad (w : List Bool) : value (w ++ [false]) = value w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, value, ih]

/-!
Takeaway. In list order both 1,0,1,1 and 1,0,1,1,0 encode thirteen. The length bound limits the largest possible value. It cannot certify that a given word is shortest.
-/

end MathBooks.Discrete.S4_2

/-!
### 4.3 · Primes and common divisors

[Lesson in print](books/Discrete.pdf#page=65)

Scope. A common divisor must divide both inputs. Check positivity before bounding a divisor.
-/

namespace MathBooks.Discrete.S4_3

/-!
Two rhythms of lengths a and b can be divided into equal blocks of positive size d exactly when d divides both lengths. The greatest common divisor g divides both, and every common divisor divides g. We will track these two directions separately.

A prime is a natural number at least two whose only positive divisors are one and itself. In primeTest the first clause rules out both 0 and 1. The second rules out composites by testing every candidate divisor from 0 to p. This range suffices because a divisor of a positive number cannot exceed that number. For 2, the first clause succeeds and the only divisors are 1 and 2.
-/

def primeTest (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin (p + 1), d.val ∣ p → d.val = 1 ∨ d.val = p

/-!
Example · The first three inputs

How does primeTest behave at zero, one and two?

Solution. The size condition fails at zero and one. At two, test the three candidates. Zero fails to divide, and the remaining candidates are precisely the permitted divisors.
-/

theorem primeBoundary : ¬primeTest 0 ∧ ¬primeTest 1 ∧ primeTest 2 := by
  unfold primeTest
  decide

/-!
Figure 4.3. Keep d arbitrary in both directions and let g = gcd(a,b).
-/

/-!
Lemma · One Euclidean step

For positive b, show that a and b have exactly the same common divisors as b and a % b.

Proof. Write a = bq + r with r = a % b. A divisor d of b also divides bq. Thus d divides r exactly when d divides bq + r = a. Keeping the shared condition d ∣ b proves the equivalence. Positivity ensures r < b for iteration. The divisibility identity itself remains true for the Lean convention a % 0 = a.
-/

theorem euclideanStep (a b d : Nat) :
    (d ∣ a ∧ d ∣ b) ↔ (d ∣ b ∧ d ∣ a % b) := by
  constructor
  · rintro ⟨da, db⟩
    exact ⟨db, (Nat.dvd_mod_iff db).mpr da⟩
  · rintro ⟨db, dr⟩
    exact ⟨(Nat.dvd_mod_iff db).mp dr, db⟩

/-!
Lemma · The gcd as a universal property

For all natural d, a and b, d divides gcd(a,b) exactly when d divides both a and b.

Proof. From left to right, concatenate divisibility witnesses along g ∣ a and g ∣ b. Conversely, if either number is zero, the other is the gcd. For positive inputs, divide the larger by the smaller and retain the smaller and the remainder. A divisor common to the inputs divides that remainder. Repeating reaches a zero argument and the other argument is the gcd. Lean uses the standard library’s theorem for this last implication.
-/

theorem common (d a b : Nat) :
    d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b := by
  constructor
  · intro h
    exact ⟨Nat.dvd_trans h (Nat.gcd_dvd_left a b),
           Nat.dvd_trans h (Nat.gcd_dvd_right a b)⟩
  · exact fun h => Nat.dvd_gcd h.1 h.2

/-!
Example · Euclid by hand

Compute gcd(84, 30).

Solution. Divide successively. We have 84 = 2·30 + 24, 30 = 1·24 + 6, then 24 = 4·6. Going forward, every common divisor divides the successive remainders 24 and 6. Going back, 6 divides 24 and zero. Hence it divides 30 = 24 + 6 and then 84 = 2·30 + 24. Therefore the last nonzero remainder 6 has both defining properties.
-/

theorem rhythm : Nat.gcd 84 30 = 6 := by decide

/-!
Exercise 4.3.1 · Testing primality

Verify that 13 passes the divisor test.

Hint. A positive divisor of 13 cannot exceed 13. Reduce the remaining finite test.
-/

/-!
Solution 4.3.1. One and thirteen divide 13. Zero fails since 13 is positive. Among 2 through 6 the remainders are 1, 1, 1, 3 and 1. From 7 through 12 the quotient is one with nonzero remainder. This exhausts the finite domain.
-/

theorem thirteenPrime : primeTest 13 := by
  unfold primeTest
  decide

/-!
Exercise 4.3.2 · Uniqueness

Suppose g divides a and b and every common divisor divides g. Show that g equals gcd(a,b).

Hint. Prove both divisibilities before using antisymmetry.
-/

/-!
Solution 4.3.2. First prove g ∣ gcd(a,b) by the reverse direction of common using the given divisibilities. For gcd(a,b) ∣ g, specialize the hypothesis on common divisors to gcd(a,b) itself. Antisymmetry of natural divisibility, Nat.dvd\_antisymm, now yields equality.
-/

theorem uniqueGcd (g a b : Nat) (ha : g ∣ a) (hb : g ∣ b)
    (h : ∀ t, t ∣ a → t ∣ b → t ∣ g) : g = Nat.gcd a b :=
  Nat.dvd_antisymm ((common g a b).mpr ⟨ha, hb⟩)
    (h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

/-!
Takeaway. The universal property still singles out gcd(0,0) = 0. Every natural number divides zero, and zero itself is among the common divisors in this case.
-/

end MathBooks.Discrete.S4_3

/-!
### 4.4 · Solving a linear congruence

[Lesson in print](books/Discrete.pdf#page=67)

Scope. A congruence identifies residues. Ordinary division may lose solutions.
-/

namespace MathBooks.Discrete.S4_4

/-!
A wheel advances six stops at a time around a dial with fifteen positions. Starting at zero, when does it reach nine? Record time as a natural number x. We want all x satisfying 6x ≡ 9 (mod 15). The coefficient and modulus have greatest common divisor three. Dividing the integer equation 6x − 9 = 15k by three gives 2x − 3 = 5k. The new modulus is five. Keeping fifteen after division would wrongly exclude x = 4.

Five more turns add thirty stops, which are two complete revolutions. The possible remainders therefore repeat after five turns. This argument solves the specific congruence with coefficients six and fifteen.
-/

/-!
Figure 4.4. Five consecutive inputs give a complete residue cycle.
-/

/-!
Theorem · All arrival times

For every natural x, the remainder of 6x modulo 15 is 9 exactly when x has remainder 4 modulo 5.

Proof. Write x = 5q + r with 0 ≤ r < 5. The term 30q contributes no remainder modulo 15. For r = 0, 1, 2, 3, 4 the remainders of 6r are 0, 6, 12, 3, 9. Exactly the last entry works. Lean’s integer arithmetic procedure checks both directions using the fixed moduli.
-/

theorem arrival (x : Nat) : (6 * x) % 15 = 9 ↔ x % 5 = 4 := by
  omega

/-!
Example · A distant time

Before calculating, predict whether time 10,004 works. Which of the two remainders in arrival is faster to test?

Solution. The last digit gives remainder 4 modulo 5, so the characterization proves arrival without computing the full displacement. The proof uses the right-to-left implication.
-/

theorem distant : (6 * 10004) % 15 = 9 :=
  (arrival 10004).mpr (by decide)

/-!
Exercise 4.4.1 · An impossible stop

Can the wheel ever reach position 8?

Hint. All possible positions have a common factor. Does the proposed target have it?
-/

/-!
Solution 4.4.1. No. Every displacement is divisible by three. Removing a multiple of fifteen preserves that property. Position eight fails this test, so no possible time is a witness.
-/

theorem impossible : ¬ ∃ x : Nat, (6 * x) % 15 = 8 := by
  intro h
  obtain ⟨x, hx⟩ := h
  omega

/-!
Exercise 4.4.2 · Construct the solution set

Show that the successful times are precisely the numbers 5q + 4 with natural q.

Hint. Use the remainder characterization in both directions and recover the quotient.
-/

/-!
Solution 4.4.2. Given a successful time, use the quotient x / 5 as the witness and recover x by division with remainder. For the converse, substitute 5q + 4 into the remainder test. This also handles the first solution, q = 0.
-/

theorem schedule (x : Nat) :
    (6 * x) % 15 = 9 ↔ ∃ q : Nat, x = 5 * q + 4 := by
  rw [arrival]
  constructor
  · intro h
    exact ⟨x / 5, by omega⟩
  · rintro ⟨q, rfl⟩
    omega

/-!
Example · One class becomes three

List all successful residue classes modulo fifteen.

Solution. Write x = 5q + 4 using schedule. As q ranges through its three classes modulo three, x takes residues 4, 9 and 14 modulo fifteen. Conversely, each such residue gives remainder four modulo five, so arrival applies.
-/

theorem threeArrivals (x : Nat) :
    (6*x) % 15 = 9 ↔ x % 15 = 4 ∨ x % 15 = 9 ∨ x % 15 = 14 := by
  rw [arrival]
  omega

/-!
Takeaway. Every solution is congruent to four modulo five. This single class splits into three classes modulo fifteen, represented by 4, 9 and 14. Each full block of fifteen contains one representative of each.
-/

end MathBooks.Discrete.S4_4

/-!
### 4.5 · Memory banks and periodic collisions

[Lesson in print](books/Discrete.pdf#page=69)

Scope. Bank indices are residues modulo eight. Distinct addresses can share a bank.
-/

namespace MathBooks.Discrete.S4_5

/-!
Imagine a simplified processor that distributes successive words cyclically over eight memory banks. Bank zero stores addresses 0, 8, 16 and so on. A group of lanes reads one word per lane using a common base address and a constant stride. We ask when two lane indices select the same bank. This is a question about residues. The model omits hardware features such as combined reads of an identical address.

Inputs to the bank function are a base, a stride and a lane index. Its output is a physical bank number between zero and seven. A collision means equal bank numbers for distinct lanes. At stride three, compare one full cycle starting at bank zero with one starting at bank one. Which pairs of lanes collide in either cycle?
-/

/-!
Figure 4.5a. Stride three is fixed while the starting bank changes.
-/

/-!
Figure 4.5. At base zero, stride three visits every bank once. Stride two repeats after four lanes.
-/

def bank (base stride lane : Nat) := (base + stride * lane) % 8

/-!
Theorem · Stride three on eight banks

At stride three two lanes select the same bank if and only if their indices agree modulo eight, whatever the base.

Proof. Equality of residues cancels a common base. Multiplying the remaining congruence by three gives 9i ≡ 9j. Since nine is congruent to one, i and j agree. Conversely, replacing an index by another in its residue class adds a multiple of eight to the address difference.
-/

theorem spread (base i j : Nat) :
    bank base 3 i = bank base 3 j ↔ i % 8 = j % 8 := by
  unfold bank
  omega

/-!
Example · A conflicting pair

For base 17 and stride two, find the banks used by lanes one and five.

Solution. The addresses are 19 and 27. Subtracting two and three full blocks of eight leaves remainder three in both cases. The lanes request distinct words.
-/

theorem conflict : bank 17 2 1 = 3 ∧ bank 17 2 5 = 3 := by decide

/-!
Exercise 4.5.1 · Reduced period

Characterize all collisions at stride two.

Hint. Tabulate the banks of lanes zero through seven and look for the first repetition.
-/

/-!
Solution 4.5.1. At base zero stride two gives 0,2,4,6 twice, while stride three gives 0,3,6,1,4,7,2,5. At stride two, cancel the common base and order the lanes so i ≤ j. The bank numbers agree exactly when eight divides 2(j − i), or equivalently four divides j − i. Thus the lane indices agree modulo four even if they differ as numbers.
-/

theorem pairs (base i j : Nat) :
    bank base 2 i = bank base 2 j ↔ i % 4 = j % 4 := by
  unfold bank
  omega

/-!
Exercise 4.5.2 · A conflict-free group

For stride three, prove that equality of banks forces equality of lane indices when each is below eight.

Hint. Use the fact that reducing an index smaller than eight leaves it unchanged.
-/

/-!
Solution 4.5.2. The forward implication of spread yields i % 8 = j % 8. Use hi to replace the left remainder by i and hj to replace the right one by j. Without the range restrictions, lanes 0 and 8 already give a counterexample.
-/

theorem distinct (base i j : Nat) (hi : i < 8) (hj : j < 8)
    (h : bank base 3 i = bank base 3 j) : i = j := by
  have he := (spread base i j).mp h
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  exact he

/-!
Example · An extra lane

Test lanes zero and eight at stride three for every base.

Solution. The extra lane adds 24 words, or three full groups of eight. The two lane indices are different but have the same remainder modulo eight. The reverse direction of spread gives the claimed bank equality.
-/

theorem wrapLane (base : Nat) :
    (0 : Nat) ≠ 8 ∧ bank base 3 0 = bank base 3 8 := by
  exact ⟨by decide, (spread base 0 8).mpr rfl⟩

/-!
Takeaway. Changing the base rotates every bank number together. The theorem quantifies over the base before comparing lanes, so the conclusion applies to every such rotation.
-/

end MathBooks.Discrete.S4_5

/-!
### 4.6 · Correctness of reversible encoding

[Lesson in print](books/Discrete.pdf#page=71)

Scope. A round trip proves recovery under the specified convention. It says nothing about secrecy.
-/

namespace MathBooks.Discrete.S4_6

/-!
Section 2.3 gives a correctness condition for reversible encoding. For one fixed key, the encoder enc : M → C maps messages to outputs and the decoder dec : C → M returns messages. RoundTrip means that dec after enc is the identity on M. The only property under study is recovery of inputs.

A decoder may assign an arbitrary message to a value outside the encoder’s image. The round-trip law never consults that choice. This illustrates both injectivity and the exact limit of the correctness statement.
-/

def RoundTrip {M C : Type} (enc : M → C) (dec : C → M) : Prop :=
  ∀ m, dec (enc m) = m

/-!
Theorem · A decoder forces injectivity

If enc and dec satisfy RoundTrip, then any two messages with equal encodings are equal.

Proof. Apply dec to the equality of outputs. Both sides are now decode-after-encode expressions. The round-trip law turns them into the respective original messages. Notice that dec was only ever evaluated at outputs produced by enc.
-/

theorem unique {M C : Type} (enc : M → C) (dec : C → M)
    (h : RoundTrip enc dec) (x y : M) (e : enc x = enc y) :
    x = y := by
  calc
    x = dec (enc x) := (h x).symm
    _ = dec (enc y) := congrArg dec e
    _ = y := h y

/-!
Example · A one-bit operation

Prove the round trip for toggling a bit twice.

Solution. The two journeys are false → true → false and true → false → true. These exhaust Bool.
-/

theorem toggle : RoundTrip Bool.not Bool.not := by
  intro b
  cases b <;> rfl

/-!
Figure 4.6. Reverse the order of the conversions on the return journey.
-/

/-!
Exercise 4.6.1 · A two-stage interface

If each of two successive conversions has a decoder, give a decoder for their composite and prove correctness.

Hint. Undo the second conversion before the first one.
-/

/-!
Solution 4.6.1. Undo the outer conversion first. Its input was the output of the inner conversion, which is an allowed instance of the outer law. Undoing the inner stage then returns the initial message.
-/

theorem layers {A B C : Type} (f : A → B) (g : B → C)
    (u : B → A) (v : C → B) (hf : RoundTrip f u)
    (hg : RoundTrip g v) : RoundTrip (g ∘ f) (u ∘ v) := by
  intro x
  change u (v (g (f x))) = x
  rw [hg, hf]

/-!
Exercise 4.6.2 · Unused outputs

Find a correct interface that cannot produce every value of its output type. Which additional equation would force every output to be used?

Hint. Try adding an unused output value to a reversible map.
-/

/-!
Solution 4.6.2. Send b to (b,false) and project to the first coordinate to decode. The image consists of (false,false) and (true,false). The unused outputs are (false,true) and (true,true). Decode the latter and encode again to get (true,false). The extra equation enc(dec(c)) = c for every c would make dec(c) a preimage of each c, guaranteeing coverage.
-/

theorem spare :
    RoundTrip (fun b : Bool => (b, false)) Prod.fst ∧
    ¬ ∃ b : Bool, (b, false) = (true, true) := by
  exact ⟨fun _ => rfl, by decide⟩

/-!
Example · An exact image test

Which pairs survive decoding by projection followed by re-encoding?

Solution. The first coordinate stays fixed and the new second coordinate is false. The pair is recovered exactly when the old second coordinate was also false. The first coordinate then provides a preimage.
-/

theorem imageOfPad (p : Bool × Bool) :
    ((∃ b : Bool, (b, false) = p) ↔ p.2 = false) ∧
    ((p.1, false) = p ↔ p.2 = false) := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-!
Takeaway. A left inverse says what the decoder does on the image. A separately specified right inverse would control all outputs, including pairs that the encoder never emits.
-/

end MathBooks.Discrete.S4_6

/-!
### 4.R · Synchronizing two clocks

[Lesson in print](books/Discrete.pdf#page=74)

Scope. A common time must meet both residue conditions with the same witness.
-/

namespace MathBooks.Discrete.S4_R

/-!
Two events now impose conditions on one time t. Time starts at zero and takes natural values. The first event fires at times congruent to two modulo five, the second at times congruent to three modulo seven. Inspect the timeline for 0 through 34. Which time appears in both rows? A representative gives one meeting. To prove it is the first, we must exclude all smaller nonnegative times.

Figure 4.R. One period beginning at time zero. Mark the first shared entry.
-/

/-!
The shorter check. The first event restricts t to 5q + 2. For q = 0, 1, 2, 3 this gives 2, 7, 12, 17, whose remainders modulo seven are 2, 0, 5, 3. Thus 17 works, and no earlier member of the first row works. The next step is to characterize every meeting.
-/

def sync (t : Nat) : Prop := t % 5 = 2 ∧ t % 7 = 3

/-!
Theorem · A complete characterization

The clocks fire together at t exactly when t has remainder 17 modulo 35.

Proof. Write t = 5q + 2 using the first clock. The second requires 5q ≡ 1 (mod 7). Since 5·3 ≡ 1, this means q ≡ 3 (mod 7). Substituting q = 7k + 3 gives t = 35k + 17. Conversely, removing 35k preserves both readings and 17 has the required two remainders.
-/

theorem simultaneous (t : Nat) : sync t ↔ t % 35 = 17 := by
  unfold sync
  omega

/-!
Example · First coincidence

Prove that 17 is the first nonnegative time at which both events occur.

Solution. The two direct remainder calculations certify 17. For any successful t, the characterization gives remainder 17. The remainder cannot exceed t because the quotient contributes a nonnegative multiple of 35.
-/

theorem first : sync 17 ∧ ∀ t, sync t → 17 ≤ t := by
  constructor
  · exact (simultaneous 17).mpr rfl
  · intro t h
    have hr := (simultaneous t).mp h
    omega

/-!
Exercise 4.R.1 · One period

Prove that a time below 35 is successful exactly when it is 17.

Hint. The possible residues in a single period have distinct values.
-/

/-!
Solution 4.R.1. In the first period, dividing by 35 gives quotient zero. Replace the remainder by the time itself in the characterization. Keeping the equivalence also proves existence within the specified period.
-/

theorem inRange (t : Nat) (h : t < 35) : sync t ↔ t = 17 := by
  rw [simultaneous, Nat.mod_eq_of_lt h]

/-!
Exercise 4.R.2 · Next coincidence

Given any successful t, prove success at t + 35 and rule out every intermediate success.

Hint. Compare the proposed second time with the first modulo both periods.
-/

/-!
Solution 4.R.2. Recurrence, the first conjunct. Adding 35 leaves the remainder unchanged, so t + 35 works. Exclusion, the second conjunct. For t < u < t + 35 the positive difference u − t lies between 1 and 34 inclusive. If both times worked, their remainders modulo 35 would agree, making the difference a multiple of 35. There is no such multiple in this interval.
-/

theorem nextTime (t : Nat) (h : sync t) :
    sync (t + 35) ∧ ∀ u, t < u → u < t + 35 → ¬ sync u := by
  have ht := (simultaneous t).mp h
  constructor
  · rw [simultaneous]
    omega
  · intro u hu hv hs
    have he := (simultaneous u).mp hs
    have gap : 1 ≤ u-t ∧ u-t ≤ 34 := by omega
    have period : (u-t) % 35 = 0 := by omega
    omega

/-!
Takeaway. The first meeting at 17 and the recurrence give a meeting at 52. Only the exclusion argument lets us call 52 the next meeting.
-/

end MathBooks.Discrete.S4_R

/-!
## 5. Induction and recursion

[Read in the PDF](books/Discrete.pdf#page=77)

Prerequisites. Read 2.4 and 3.1 first. For binary words use 4.2 and Appendix C.

Where should an induction hypothesis apply? Trace the recursive call. A growing square needs its predecessor, a fork needs both children, and an arithmetic compiler needs to handle a different stack and a different instruction suffix at each call.

Scope. The compiler handles literals and addition. Its simulation quantifies over all initial stacks and instruction suffixes.
-/

/-!
### 5.1 · Building squares one border at a time

[Lesson in print](books/Discrete.pdf#page=77)

Scope. The new border contains the corner once. The initial square has side zero.
-/

namespace MathBooks.Discrete.S5_1

/-!
Section 2.4 used a general summation function for the terms 2i + 1 with 0 ≤ i < n. Specialize its recursion to those terms and call the result odds. The first clause, odds(0) = 0, asks for the base case. The next clause uses only odds(n) to compute odds(n + 1), so induction needs precisely the claim at n to prove the claim at n + 1.

Count the border of a three-by-three square. Number the four new cells along the top from 1 to 4. Number the three remaining cells down the right side from 5 to 7. Cell 4 is the corner. This gives the area calculation on one line, old square + border = new square, or 9 + (4 + 3) = 16.
-/

def odds : Nat → Nat
  | 0 => 0
  | n+1 => odds n + (2*n + 1)

/-!
Theorem · The odd sum identity

For every natural n, the sum of the first n odd numbers is n².

Proof. Start with 0 = 0². Suppose odds(n) = n². In the same order as the picture, n² + (2n + 1) = (n + 1)². To check this line, expand (n + 1)(n + 1) as n² + n + n + 1. Substituting the hypothesis into the recursive clause proves the next equality.
-/

theorem square (n : Nat) : odds n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [odds, ih, Nat.add_mul, Nat.mul_add]
    simp only [Nat.one_mul, Nat.mul_one, Nat.two_mul]
    omega

/-!
Example · Counting a border

How many tiles lie in a 12 by 12 square outside its concentric 8 by 8 square?

Solution. Subtract the two areas. The four successive borders add 17, 19, 21 and 23 tiles, for a total of 80. Moving the inner square does not change the area difference while it stays inside.
-/

theorem border : odds 12 - odds 8 = 80 := by decide

/-!
Exercise 5.1.1 · Two steps at once

Find the increment from n terms to n + 2 terms.

Hint. Add the two consecutive new border sizes before simplifying.
-/

/-!
Solution 5.1.1. The next odd numbers are 2n + 1 and 2n + 3. Their sum is 4n + 4. Unfold the defining equation twice so that the original sum appears as a common term.
-/

theorem twoSteps (n : Nat) :
    odds (n+2) = odds n + 4*n + 4 := by
  rw [odds, odds]
  omega

/-!
Exercise 5.1.2 · Growth without subtraction

Prove that the sum of the first n odd numbers is at least n.

Hint. Each of the n terms contributes at least one tile.
-/

/-!
Solution 5.1.2. Both sides start at zero. Assume the old sum is at least n. Every new border contributes at least one, so the new sum is at least n + 1. This proof works for every sequence of positive integer increments.
-/

theorem lower (n : Nat) : n ≤ odds n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [odds]; omega

/-!
Two ways to grow. From side eight to side twelve, corner-aligned growth adds 17, 19, 21 and 23 cells. Concentric growth instead passes through side ten, adding rings of 36 and 44 cells. Both partitions give 80.

A jump by two. Which starting cases would you need if you used twoSteps to prove the square formula? Starting at zero reaches only even indices. Check one as well. From either parity, adding 4n + 4 changes n² into (n + 2)².

Takeaway. The lower bound starts at zero and remains valid at each step because every increment is positive. For a step that jumps over indices, check that every required target can be reached from a base case.
-/

/-!
Lemma · Induction in steps of two

Suppose a property holds at zero and one, and each instance implies the one two indices later. Then it holds at every natural number.

Proof. At zero and one use the given evidence. Every other index has the form n + 2. Apply the step to the recursively established case n.
-/

theorem jumpTwo (P : Nat → Prop) (h0 : P 0) (h1 : P 1)
    (step : ∀ n, P n → P (n+2)) : ∀ n, P n
  | 0 => h0
  | 1 => h1
  | n+2 => step n (jumpTwo P h0 h1 step n)

end MathBooks.Discrete.S5_1

/-!
### 5.2 · Strong induction and the first gap

[Lesson in print](books/Discrete.pdf#page=80)

Scope. Every use of the induction hypothesis must decrease the chosen natural parameter.
-/

namespace MathBooks.Discrete.S5_2

/-!
A machine sells tokens in packs of three and five. For the same target n > 0, ordinary induction offers P(n − 1), whereas strong induction offers P(m) for every m < n. Here P(m) says that if m ≥ 8, then m can be ordered. Why might taking away three tokens be a problem? From ten we reach seven. The implication at seven supplies no order.

Start three chains at once. The entire starting strip is 8 = 3 + 5, 9 = 3 + 3 + 3 and 10 = 5 + 5. Every later target has a predecessor three units earlier inside the advertised range.
-/

/-!
Figure 5.2. Each row stays in one residue class. The first runs from 8 to 11 to 14.
-/

def attainable (n : Nat) : Prop :=
  ∃ a b : Nat, n = 3*a + 5*b

/-!
Lemma · A complete tail

Every natural number n at least 8 is attainable.

Proof. For 8, 9 and 10 the displayed decompositions give the witnesses. For n ≥ 11, apply the induction hypothesis to m = n − 3. Check n − 3 < n to select that hypothesis and 8 ≤ n − 3 to use its premise. A representation of m by a small packs and b large ones gives a representation of n by a + 1 and b.
-/

theorem allLarge (n : Nat) : 8 ≤ n → attainable n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases small : n < 11
    · have h3 : n = 8 ∨ n = 9 ∨ n = 10 := by omega
      rcases h3 with rfl | rfl | rfl
      · exact ⟨1, 1, rfl⟩
      · exact ⟨3, 0, rfl⟩
      · exact ⟨0, 2, rfl⟩
    · have smaller : n - 3 < n := by omega
      have inRange : 8 ≤ n - 3 := by omega
      obtain ⟨a, b, hab⟩ := ih (n-3) smaller inRange
      exact ⟨a+1, b, by omega⟩

/-!
Example · Fulfilling a request

Give an explicit order for 47 tokens using exactly four large packs.

Solution. Four large packs supply 20 tokens. The remaining 27 require nine small packs. Thus 47 = 3 × 9 + 5 × 4. This is one witness. The induction step above must work for every n ≥ 11.
-/

theorem order47 : ∃ a : Nat, 47 = 3*a + 5*4 :=
  ⟨9, rfl⟩

/-!
Exercise 5.2.1 · Sharp threshold

Prove that seven cannot be ordered.

Hint. At most one pack of five fits. Test the residual amount in each case.
-/

/-!
Solution 5.2.1. The possible five-pack counts are 0 and 1. They leave 7 − 0 = 7 and 7 − 5 = 2 respectively. Neither remainder is divisible by three. Two or more five-packs already overshoot seven.
-/

theorem gap : ¬ attainable 7 := by
  rintro ⟨a, b, h⟩
  omega

/-!
Exercise 5.2.2 · Descent principle

Suppose every natural satisfying P has a smaller natural satisfying P. Show that P holds nowhere.

Hint. Assume some witness exists and select the least one.
-/

/-!
Solution 5.2.2. Fix n and suppose the conclusion holds for every smaller input. A witness for P at n would give a smaller witness. Apply the induction hypothesis there to derive a contradiction. This proves the impossibility of perpetual descent without selecting an infinite sequence.
-/

theorem descent (P : Nat → Prop)
    (step : ∀ n, P n → ∃ m, m < n ∧ P m) (n : Nat) : ¬ P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    obtain ⟨m, hm, hp⟩ := step n hn
    exact ih m hm hp

/-!
Takeaway. Seven is the largest impossible order. If a later admissible order failed, the least such failure could neither lie in the starting strip nor descend to a smaller failure.
-/

end MathBooks.Discrete.S5_2

/-!
### 5.3 · Proofs that follow a tree

[Lesson in print](books/Discrete.pdf#page=82)

Scope. Structural induction supplies one hypothesis for each recursive child.
-/

namespace MathBooks.Discrete.S5_3

/-!
Instead of descending to one smaller number, a tree proof descends to two smaller objects. A full binary tree is either a tip with no children or a fork with exactly two ordered subtrees. These are the only constructors. Each clause of a recursive function matches one constructor. At a fork the structural induction principle supplies one hypothesis about the left subtree and one about the right.
-/

inductive Tree where
  | tip
  | fork (left right : Tree)
open Tree
def tips : Tree → Nat
  | tip => 1
  | fork a b => tips a + tips b
def forks : Tree → Nat
  | tip => 0
  | fork a b => forks a + forks b + 1
def mirror : Tree → Tree
  | tip => tip
  | fork a b => fork (mirror b) (mirror a)

/-!
Theorem · The extra tip

Every full binary tree has exactly one more tip than fork.

Proof. A tip gives the pair of counts (1, 0). At a fork, the two children contribute one extra tip apiece by induction. Joining adds one fork and leaves all tips in place. The excess drops from two to one.
-/

theorem balance (t : Tree) : tips t = forks t + 1 := by
  induction t with
  | tip => rfl
  | fork a b ha hb => simp only [tips, forks, ha, hb]; omega

/-!
Example · An uneven tree

Mirror a fork whose left child is a tip and whose right child joins two tips.

Solution. Write T for a tip and F for a fork. Before reflection we have F(T,F(T,T)). Once gives F(F(T,T),T). Twice gives F(T,F(T,T)) again. The small fork has two tips and one fork. Joining it to the lone tip gives three tips and two forks.

Figure 5.3. Read each count as (tips, forks). The smaller fork changes sides and then returns.
-/

theorem uneven :
    mirror (fork tip (fork tip tip)) = fork (fork tip tip) tip :=
  rfl

/-!
Exercise 5.3.1 · Conservation

Show that mirroring preserves the number of tips.

Hint. Write one hypothesis for each of the two subtrees and compare the two sums.
-/

/-!
Solution 5.3.1. A single tip is fixed. At a fork, replace each mirrored child count by the original count using its induction hypothesis. The remaining equality exchanges the two addends, so commutativity finishes the proof.
-/

theorem sameTips (t : Tree) : tips (mirror t) = tips t := by
  induction t with
  | tip => rfl
  | fork a b ha hb => simp only [mirror, tips, ha, hb, Nat.add_comm]

/-!
Exercise 5.3.2 · Recovering the shape

Prove that mirroring twice restores the entire tree.

Hint. Follow an ordered pair of children through two exchanges.
-/

/-!
Solution 5.3.2. At each fork, two swaps restore the child order. The children themselves have each been mirrored twice, so both induction hypotheses apply. A tip is unchanged throughout. The result recovers all constructor positions, which is stronger than preserving any one count.
-/

theorem twice (t : Tree) : mirror (mirror t) = t := by
  induction t with
  | tip => rfl
  | fork a b ha hb => simp only [mirror, ha, hb]

/-!
Which conclusion gives more information about the twice-reflected tree? Knowing that its tip count agrees would still allow a different shape, as the first reflection shows. Equality of trees recovers the shape, so it implies equality of every count.

Takeaway. The full binary hypothesis matters. A unary node above a single tip would change the number of internal nodes without adding a tip. The constructors exclude that case.
-/

end MathBooks.Discrete.S5_3

/-!
### 5.4 · Exponentiation by repeated squaring

[Lesson in print](books/Discrete.pdf#page=84)

Scope. The exponent is decoded from low-order bits first. The empty word represents zero.
-/

namespace MathBooks.Discrete.S5_4

/-!
Store an exponent in a list of bits, least significant first. The empty list represents zero. A leading false doubles the value of the remaining list, while true doubles it and adds one. This recursion suggests a fast algorithm. Compute the power for the tail once. Square the result and, for an odd exponent, multiply once more by the base. Recursion terminates because each call removes a bit.

Read the bit list from the left. The current base x remains fixed in this implementation. Each return squares the answer for the tail and uses the current bit to decide whether to multiply by x. The trace for x = 3 labels each call by its remaining word, written low bit first.
-/

def decode : List Bool → Nat
  | [] => 0
  | false :: bs => 2 * decode bs
  | true :: bs => 2 * decode bs + 1
def power (x : Nat) : List Bool → Nat
  | [] => 1
  | b :: bs =>
    let y := power x bs
    if b then y*y*x else y*y

/-!
Theorem · Correctness of repeated squaring

For every natural base and every bit list, the algorithm computes the base raised to the decoded exponent.

Proof. The empty list gives the zeroth power, one. Suppose the tail represents n and the recursive call returns x to the power n. Its square is x to the power n + n. If the low bit is false, this is the desired power. If true, multiplying by x supplies the extra unit of exponent.
-/

theorem powerSpec (x : Nat) (bs : List Bool) :
    power x bs = x ^ decode bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [power, decode, ih, Nat.two_mul, Nat.pow_add]

/-!
Example · Trace the algorithm

Evaluate the power of 3 for the bits \[true, false, true\].

Solution. The bits represent 1 + 4 = 5. Returning from the deepest call, the high bit gives 3, the middle bit gives 9 and the low bit gives 9 × 9 × 3 = 243.
-/

theorem tracePower : power 3 [true,false,true] = 243 := rfl

/-!
Figure 5.4. Evaluation returns from the empty word up to the full three-bit word.

Cost model. Count each multiplication as one unit, including a square of one. An empty word costs zero. On a nonempty word count one square and, for a true bit, one extra multiplication. The trace uses 3 + 2 = 5 units. The value theorem alone gives no cost bound.
-/

/-!
Exercise 5.4.1 · Padding the high end

Show that appending a false bit leaves the decoded exponent unchanged.

Hint. A new high digit matters only through its contribution to the decoded exponent.
-/

/-!
Solution 5.4.1. The padded word 1 0 1 0 represents 5 just as 1 0 1 does. It has one more recursive step. For the empty list a single zero still represents zero. Otherwise apply induction to the padded tail, then double and add the unchanged low bit.
-/

theorem pad (bs : List Bool) :
    decode (bs ++ [false]) = decode bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [decode, ih]

/-!
Exercise 5.4.2 · Factor a product

Prove that the algorithm on a product of two bases returns the product of the two separate answers at the same bit list.

Hint. Apply the correctness theorem to each of the three calls, then use a product power law.
-/

/-!
Solution 5.4.2. Set n = decode(bs). After using powerSpec three times we need (xy)ⁿ = xⁿyⁿ, the law Nat.mul\_pow with a common exponent. A different law, multiplying powers by adding their exponents, requires the same base in both factors. Replacing the second base by 3 in 2¹ × 2¹ changes 4 to 6. The first law allows the bases to differ.
-/

theorem product (x y : Nat) (bs : List Bool) :
    power (x*y) bs = power x bs * power y bs := by
  rw [powerSpec, powerSpec, powerSpec, Nat.mul_pow]

def products : List Bool → Nat
  | [] => 0
  | b :: bs => products bs + if b then 2 else 1

/-!
Theorem · Operation count for this recursion

In the stated cost model the count is the word length plus the number of true bits.

Proof. An empty word gives zero for both counts. Prefixing false adds one to the length alone. Prefixing true increases both summands by one. These changes agree with the two cost clauses.
-/

theorem productCount (bs : List Bool) :
    products bs = bs.length + bs.count true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [products, ih] <;> omega

/-!
Example · A redundant digit

How does one extra high zero affect the returned power and the multiplication count?

Solution. The decoded exponent is unchanged by pad, so powerSpec gives the same answer. The new digit adds one to the length and nothing to the number of true bits. Thus it costs exactly one extra square.
-/

theorem paddingCost (x : Nat) (bs : List Bool) :
    power x (bs ++ [false]) = power x bs ∧
    products (bs ++ [false]) = products bs + 1 := by
  constructor
  · rw [powerSpec, powerSpec, pad]
  · simp [productCount, List.count_append]
    <;> omega

/-!
Takeaway. Appending a zero leaves the answer unchanged, but prepending a zero doubles the exponent. The position of a bit in the list encodes its place value.
-/

end MathBooks.Discrete.S5_4

/-!
### 5.5 · Finding an invariant for an accumulator

[Lesson in print](books/Discrete.pdf#page=87)

Scope. The accumulator invariant must hold at the updated state as well as the initial state.
-/

namespace MathBooks.Discrete.S5_5

/-!
A loop begins with counter n and accumulator a. While the counter is positive, it decrements the counter and adds three to the accumulator. An invariant is a quantity or proposition preserved by each transition. A variant is a quantity that strictly decreases in a well-founded order. Here the expression a + 3n tracks the final output, and n itself guarantees termination. Tail recursion makes both arguments visible.

Try fixing the initial accumulator at 2. The induction hypothesis would say run(n,2) = 2 + 3n. Yet the step for run(n + 1,2) needs run(n,5). Replace the frozen premise by “for every a, run(n,a) = a + 3n”. We can now choose a = 5 or any other updated value.
-/

/-!
Figure 5.5. The counter changes and the register changes. The total stays fixed.
-/

def run : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => run n (a+3)

/-!
Theorem · Total correctness

For every initial counter n and accumulator a, the run returns a + 3n.

Proof. At counter zero the return value is a. Assume the formula holds at n for every accumulator. One transition from n + 1 leaves counter n and accumulator a + 3. Apply the hypothesis with that new accumulator to obtain (a + 3) + 3n. Regrouping gives the desired formula.
-/

theorem runSpec (n a : Nat) : run n a = a + 3*n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [run, ih]; omega

/-!
Example · Checking a trace

Start at counter 4 and accumulator 7. What value is returned?

Solution. The invariant is 7 + 3 × 4 = 19. At termination n is zero, so the surviving accumulator equals 19.
-/

theorem traceValue : run 4 7 = 19 := rfl

/-!
Exercise 5.5.1 · Restarting a loop

Prove that running for m steps and then n more steps has the same result as one run of length m + n.

Hint. Give the accumulator after the first run a name and substitute the formula twice.
-/

/-!
Solution 5.5.1. The first run ends at a + 3m. Starting the second there gives a + 3m + 3n. By distributivity this is a + 3(m + n), the output of the combined run.
-/

theorem restart (a m n : Nat) :
    run n (run m a) = run (m+n) a := by
  simp only [runSpec]
  omega

/-!
Exercise 5.5.2 · Recovering the start

Two runs of the same length return equal outputs. Prove that their initial accumulators agreed.

Hint. Cancel the identical increase in the two final registers.
-/

/-!
Solution 5.5.2. Replace each output by its specification. The equality has the same additive term 3n on both sides. Cancel it to recover equality of the initial values. No subtraction of natural numbers is necessary.
-/

theorem recover (n a b : Nat) (h : run n a = run n b) :
    a = b := by
  rw [runSpec, runSpec] at h
  omega

/-!
Restart and recover. Pause the original trace after one step at (2,5). Starting there gives 5 + 3 × 2 = 11, just as (3,2) gave 2 + 3 × 3 = 11. Restart permits different remaining lengths. Recovery requires a fixed length. Given output 11 and two remaining steps, the initial accumulator must be 5. Without the length, both starting pairs fit.

Takeaway. Fixing a before induction gives a hypothesis about the wrong accumulator. The command generalizing a keeps the hypothesis available at every value that a recursive call might receive.
-/

end MathBooks.Discrete.S5_5

/-!
### 5.R · Compiling arithmetic expressions

[Lesson in print](books/Discrete.pdf#page=89)

Scope. The compiler handles addition and literals on arbitrary initial stacks and continuations.
-/

namespace MathBooks.Discrete.S5_R

/-!
Can we exchange two subexpressions without changing a program’s final output? Write the stack with its top first. A state consists of the remaining instructions and the current stack. Use k for the untouched program suffix and s for the untouched stack tail. The instruction some n pushes n. The instruction none replaces the top pair a, b by b + a and leaves a stack of fewer than two entries unchanged.

A numeral emits one push. For x + y, first emit the program for x, then the one for y, then an addition. The stack just before adding must be value(y) :: value(x) :: s. Once the sum replaces its operands, k may use the result or the old stack.
-/

inductive Expr where
  | lit (n : Nat)
  | plus (x y : Expr)
open Expr
def value : Expr → Nat
  | lit n => n
  | plus x y => value x + value y
abbrev Code := List (Option Nat)
def addTop : List Nat → List Nat
  | a :: b :: s => (b+a) :: s
  | s => s
def exec : Code → List Nat → List Nat
  | [], s => s
  | some n :: k, s => exec k (n :: s)
  | none :: k, s => exec k (addTop s)
def emit : Expr → Code → Code
  | lit n, k => some n :: k
  | plus x y, k => emit x (emit y (none :: k))

/-!
Theorem · Compiler correctness

Running the compiled expression with suffix k equals pushing its value and then running k.

Proof. Quantify over every continuation k and every stack s. For a literal both sides push its value and run k. For a sum, use hx with continuation emit y (none :: k) and stack s. This pushes value x. Now use hy with continuation none :: k and stack value x :: s. The new top pair becomes value x + value y by addTop. Execution resumes at k on exactly the claimed stack.
-/

theorem compileOK (e : Expr) (k : Code) (s : List Nat) :
    exec (emit e k) s = exec k (value e :: s) := by
  induction e generalizing k s with
  | lit n => rfl
  | plus x y hx hy =>
    rw [emit, hx (emit y (none :: k)) s,
      hy (none :: k) (value x :: s)]
    rfl

/-!
Example · Inspect the code

What instructions implement 2 + (3 + 5) with empty suffix?

Solution. Push 2, push 3, push 5, add, add. With one old stack entry 9, the trace below ends at 10 :: 9 :: nil. With an empty initial stack the same pushes give (2), (3,2), (5,3,2), followed by (8,2) and (10).
-/

theorem emitted :
    emit (plus (lit 2) (plus (lit 3) (lit 5))) [] =
      [some 2, some 3, some 5, none, none] := rfl

/-!
Figure 5.R. The pre-existing stack entry survives all five instructions. Top is at the left.
-/

/-!
Exercise 5.R.1 · A closed program

Prove that execution with empty suffix and stack yields the singleton list containing the expression value.

Hint. Choose the empty list for both free context arguments.
-/

/-!
Solution 5.R.1. Specialize the general theorem to the empty suffix and empty stack. Execution of an empty suffix returns the stack unchanged. It contains exactly the value just pushed.
-/

theorem closed (e : Expr) : exec (emit e []) [] = [value e] := by
  rw [compileOK]
  rfl

/-!
Exercise 5.R.2 · Reorder operands

Show that swapping the two subexpressions of a sum preserves the result in every stack and continuation context.

Hint. Use the simulation twice. Which equality between the two computed values remains?
-/

/-!
Solution 5.R.2. Apply compileOK to each side. The suffix k and lower stack s agree. Only the two proposed top entries differ. The single rewrite Nat.add\_comm turns value x + value y into value y + value x. Both executions now start the same continuation in the same state.
-/

theorem swap (x y : Expr) (k : Code) (s : List Nat) :
    exec (emit (plus x y) k) s = exec (emit (plus y x) k) s := by
  rw [compileOK, compileOK, value, value, Nat.add_comm]

/-!
Example · Different instructions with the same effect

Can swapping the operands of 2 + 3 change the emitted program even when the result is preserved?

Solution. The first program begins with a push of 2 and the second with a push of 3. Their lists differ at the first instruction. The swap theorem proves equality of their effects even on a nonempty stack.
-/

theorem differentPrograms :
    let x := plus (lit 2) (lit 3)
    let y := plus (lit 3) (lit 2)
    emit x [] ≠ emit y [] ∧ ∀ s, exec (emit x []) s = exec (emit y []) s :=
  ⟨by decide, fun s => swap (lit 2) (lit 3) [] s⟩

/-!
What would fail for an order-sensitive operation? The rewrite by commutativity would have no justification. Natural subtraction already separates 5 − 3 = 2 from 3 − 5 = 0 with an empty continuation.

Takeaway. Proving correctness only for an empty initial stack would block the second child. Its input already contains the first result. The stronger theorem supplies exactly the missing induction hypothesis.
-/

end MathBooks.Discrete.S5_R

/-!
## 6. Counting

[Read in the PDF](books/Discrete.pdf#page=93)

Prerequisites. Use functions, list induction and the distinction between an object and its name.

Follow the two levels of the choice tree on the opening page. The outputs in order are 1 → 00, 2 → 01, 3 → 10 and 4 → 11. Each leaf records both decisions. What happens if two different paths carry the same label?

Ask whether order matters, whether repetition is allowed and whether the empty choice is legal. Decide these before choosing a formula.

Scope. A length counts occurrences. A claim about distinct objects needs coverage and control of repeated representations.
-/

/-!
### 6.1 · Counting choices by construction

[Lesson in print](books/Discrete.pdf#page=93)

Scope. Multiplication counts pairs of choices when the number of continuations is fixed.
-/

namespace MathBooks.Discrete.S6_1

/-!
A laboratory lists fabrics and cuts. Fix a fabric, pair it with each cut in turn, then append the rows for the remaining fabrics. The lists count positions. Equal labels can describe different swatches.

Take two swatches both labelled 4 and three cuts labelled 1, 2, 3. Generation prints (4,1), (4,2), (4,3) and the same three labels again. There are six positions but only three distinct pairs. Even a correct length formula cannot distinguish these meanings.
-/

def grid (ys : List Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => ys.map (fun y => (x,y)) ++ grid ys xs

/-!
Theorem · Product rule for lists

The grid of two finite lists has length equal to the product of their lengths.

Proof. The initial grid has length zero. For one additional fabric the first summand is the new row length, ys.length. The induction hypothesis gives xs.length × ys.length for the remaining rows. Adding these gives (xs.length + 1) × ys.length. With no cuts this is zero for every fabric list, the case in Exercise 6.1.1.
-/

theorem gridSize (xs ys : List Nat) :
    (grid ys xs).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    simp only [grid, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-!
Example · Read the output

List all results for fabrics 4 and 7 with cuts 1 and 2, in the order produced.

Solution. Branch first on the fabric and then on the cut. The four leaves, in order, are 1 → (4,1), 2 → (4,2), 3 → (7,1) and 4 → (7,2). The fabric changes more slowly than the cut.
-/

theorem small :
    grid [1,2] [4,7] = [(4,1),(4,2),(7,1),(7,2)] := rfl

/-!
Exercise 6.1.1 · A missing choice

Prove that a catalog with no cuts has no pairs, however many fabrics it offers.

Hint. Use the product formula with the second length zero, then recover the list.
-/

/-!
Solution 6.1.1. The product rule makes the length equal to the fabric count times zero. A nonempty list has successor length, so zero length forces the entire grid to be empty.
-/

theorem noCuts (xs : List Nat) : grid [] xs = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [gridSize]
  simp

/-!
Exercise 6.1.2 · Changing the stage order

Show that interchanging the two input lists preserves the output length.

Hint. Compare the lengths before attempting to compare the lists themselves.
-/

/-!
Solution 6.1.2. Apply gridSize twice and commute the two lengths. A pair (4,1) becomes (1,4) if its coordinates are swapped. Does swapping each pair restore the generated order? The first row would be (1,4), (2,4), whereas generating by cut first starts (1,4), (1,7). The conclusion of exchange is equality of lengths.
-/

theorem exchange (xs ys : List Nat) :
    (grid ys xs).length = (grid xs ys).length := by
  rw [gridSize, gridSize, Nat.mul_comm]

/-!
Example · Position and order tests

Compare repeated swatches with distinct labels, then test whether swapping each coordinate pair reverses the stages of generation.

Solution. Removing duplicates from the six outputs leaves three. With distinct swatches the two lists contain corresponding pairs but disagree at the second position, as computed above.
-/

theorem positionTests :
    let g := grid [1,2,3] [4,4]
    g.length = 6 ∧ g.eraseDups.length = 3 ∧
    (grid [1,2] [4,7]).map Prod.swap ≠ grid [4,7] [1,2] := by
  decide

/-!
Rows of different lengths. Suppose the first fabric permits two cuts and the second permits three. The catalogue has five entries. Multiplying the two fabrics by three would count a nonexistent option for the first fabric. Adding row lengths works even when no common row length exists.

Takeaway. When later options depend on earlier choices, draw rows of unequal lengths. Add those row lengths first. Multiplication follows only when the row length is constant.
-/

end MathBooks.Discrete.S6_1

/-!
### 6.2 · When some box must overflow

[Lesson in print](books/Discrete.pdf#page=95)

Scope. A bound on each box becomes a bound on the sum only after counting all boxes.
-/

namespace MathBooks.Discrete.S6_2

/-!
Write the load of a box as the number of objects in that one box. The sum of the loads counts every object once, including a contribution of zero for each empty box. A list of loads has one position per box. For capacity k, an overload means strictly more than k. A box with k objects still fits.

If every entry fits, the total is at most k times the list length. When the total exceeds this bound we can actually find an overloaded box. Test the head, then continue on the tail if the head fits.
-/

/-!
Theorem · An overloaded box

If a list of natural counts has sum greater than its length times k, an entry exceeds k.

Proof. The empty list cannot have a positive surplus. In a nonempty list, take the head if it exceeds k. Otherwise removing that head discards at most k objects while reducing the allowed total by exactly k. The tail still has a surplus, so induction supplies an offending entry there. It remains an entry of the original list.
-/

theorem overflow (xs : List Nat) (k : Nat)
    (h : xs.length*k < xs.sum) : ∃ x ∈ xs, k < x := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : k < a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rw [List.sum_cons, List.length_cons, Nat.succ_mul] at h
      obtain ⟨x, hx, hk⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, hk⟩

/-!
Example · Server loads

Twenty-three jobs are assigned to five servers. Prove that one receives at least five jobs.

Solution. Suppose each of the five loads is at most four. Adding the five inequalities term by term gives 23 = x₁ + x₂ + x₃ + x₄ + x₅ ≤ 4 + 4 + 4 + 4 + 4 = 20. The contradiction forces a load strictly above four. Since loads are integral, that means at least five.
-/

theorem servers (xs : List Nat) (a : xs.length = 5)
    (b : xs.sum = 23) : ∃ x ∈ xs, 5 ≤ x :=
  overflow xs 4 (by rw [a, b]; decide)

/-!
Exercise 6.2.1 · What happens at equality?

Exhibit four boxes with total twelve in which no entry exceeds three.

Hint. Place every box exactly at its limit.
-/

/-!
At the boundary, capacity two and three boxes allow a total of six. Compare (2,2,2) with (3,2,1). The first proves that an exact fit exists. The second disproves the claim that every distribution with that total fits. Now change to capacity three and four boxes.
-/

/-!
Solution 6.2.1. Fill every box exactly to capacity. The resulting list has length four and sum twelve. Any member must equal three. This example rules out replacing the strict surplus assumption by a weak inequality.
-/

theorem exactFit :
    ∃ xs : List Nat, xs.length = 4 ∧ xs.sum = 12 ∧
      ∀ x ∈ xs, x ≤ 3 := by
  exact ⟨[3,3,3,3], rfl, rfl, by simp⟩

/-!
Exercise 6.2.2 · Take the contrapositive

If all entries are at most k, prove the capacity bound on their sum.

Hint. Suppose the total is too large. Which theorem supplies a violating entry? Alternatively, induct on the list and charge at most k for the head.
-/

/-!
Solution 6.2.2. Suppose the sum violated the bound. The overflow theorem gives a particular member larger than k. Apply the assumed bound to precisely this member. The two inequalities are incompatible.
-/

theorem capacity (xs : List Nat) (k : Nat)
    (h : ∀ x ∈ xs, x ≤ k) : xs.sum ≤ xs.length*k := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨x, hx, hk⟩ := overflow xs k bad
  exact Nat.not_lt_of_ge (h x hx) hk

/-!
Example · Equal totals, different guarantees

At total six, must three boxes of capacity two all fit?

Solution. Both load vectors above sum to six. Every coordinate in the first is at most two, whereas the first coordinate in the second is three.
-/

theorem boundary :
    let x := [2,2,2]
    let y := [3,2,1]
    x.sum = 6 ∧ y.sum = 6 ∧ (∀ k ∈ x, k ≤ 2) ∧ (∃ k ∈ y, 2 < k) := by
  decide

/-!
How strong is the guarantee? Loads 5,5,5,4,4 distribute all 23 jobs across five servers while keeping each load at most five. Thus the guaranteed lower bound of five cannot be improved to six. Removing a server with at most four jobs leaves at least nineteen jobs for four servers.

Takeaway. To force an occupancy of at least r + 1, use capacity r. Recording empty boxes keeps the denominator fixed when comparing different assignments of the same objects.
-/

end MathBooks.Discrete.S6_2

/-!
### 6.3 · Ordering a selection

[Lesson in print](books/Discrete.pdf#page=98)

Scope. Order matters for a sequence of choices. Check whether reuse is permitted.
-/

namespace MathBooks.Discrete.S6_3

/-!
Take three distinct people, Ana, Ben and Cam. The committee of Ana and Ben is a single unordered pair. Give them the distinct roles chair and secretary, and it produces two assignments. Write AB for Ana as chair with Ben as secretary. BA is the other assignment. Forgetting roles groups all the ordered pairs into equally sized classes.

Let n count candidates. In perm(n,k), k counts roles to fill without reusing a person. In choose(n,k), k counts committee members. In fact(k), k counts members to put in order. At k = 0 each gives one, the empty choice. With zero candidates and positive k both selection counts vanish. Filling the first role gives n choices and leaves one fewer role and one fewer candidate.
-/

/-!
Figure 6.3. Forgetting order pairs the six lists into three committees.
-/

def perm : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => (n+1)*perm n k
/-!
For committees, distinguish one candidate and separate the groups containing that person from the groups omitting them. For ordering a committee, pick its first member and then order the remaining members.
-/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

/-!
Theorem · Ordering factor

For all natural n and k, P(n,k) equals C(n,k) times k factorial.

Proof. Forgetting roles partitions the ordered teams by their underlying committee. Each group contains exactly k! assignments since the members and the roles are distinct. Here is a recurrence proof. Mark one of m people beside a list of j distinct choices. A fresh mark extends the list and a repeated mark identifies one of its j positions. Thus P(m,j + 1) + jP(m,j) = mP(m,j). The helper shift proves this additive identity by induction on m, multiplying the smaller identity by m + 1 in the successor case.

Now induct on n. Empty selections and empty pools give the initial equations. For the transition to n + 1 people and k + 1 roles, multiply Pascal’s split by (k + 1)!. The induction hypotheses convert the two terms to (k + 1)P(n,k) and P(n,k + 1). The shift identity turns their sum into (n + 1)P(n,k), exactly P(n + 1,k + 1).
-/

theorem orders (n k : Nat) :
    perm n k = choose n k * fact k := by
  have shift (m j : Nat) :
      perm m (j+1) + j * perm m j = m * perm m j := by
    induction m generalizing j with
    | zero => cases j <;> simp [perm]
    | succ m ih =>
      cases j with
      | zero => simp [perm]
      | succ j =>
        have e := congrArg (fun t => (m+1)*t) (ih j)
        simp only [perm]
        grind
  induction n generalizing k with
  | zero => cases k <;> simp [perm, choose, fact]
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have h := shift n k
      rw [ih (k+1), ih k, fact] at h
      rw [perm, choose, ih k, fact]
      grind

/-!
Example · Assigning roles

How many committees and how many ordered teams of three can seven students form?

Solution. The role choices give 7 × 6 × 5 = 210. Each three-person committee gives six orders, so dividing by six gives 35 committees.
-/

theorem teams : choose 7 3 = 35 ∧ perm 7 3 = 210 := by decide

/-!
Figure 6.3a. Each diagonal entry counts a feasible request. One more place makes it impossible.

At k = 0 the result is the one empty choice, even for n = 0. An impossible positive request has zero outcomes, an entirely different count.
-/

/-!
Exercise 6.3.1 · Impossible requests

Prove P(n,k) vanishes for k greater than n.

Hint. Peel off one candidate and one role until the candidate list is empty.
-/

/-!
Solution 6.3.1. If n is zero then k must be positive. Otherwise remove one role and one candidate. The remaining request still exceeds the supply, so its count vanishes by induction. Multiplication by the initial supply preserves zero.
-/

theorem tooMany (n k : Nat) (h : n < k) : perm n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [perm, ih k (by omega), Nat.mul_zero]

/-!
Exercise 6.3.2 · Fill every role

Prove the count of teams of size n chosen in order from n candidates is n!.

Hint. Compare the diagonal recurrence with the factorial recurrence, starting at zero.
-/

/-!
Solution 6.3.2. There is one empty order. For n + 1 candidates, select the first person in n + 1 ways and order the remaining n by induction. This is precisely the factorial recursion.
-/

theorem fullOrder (n : Nat) : perm n n = fact n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [perm, ih, fact]

/-!
Lemma · The committee boundary

For every n, choosing all n people gives one committee, while choosing n + 1 gives none.

Proof. A factorial is positive by induction since each new factor is positive. Substitute fullOrder and tooMany into the ordering identity and cancel that positive factorial in each case.
-/

theorem committeeEdge (n : Nat) :
    choose n n = 1 ∧ choose n (n+1) = 0 := by
  have pos (k : Nat) : 0 < fact k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k h => exact Nat.mul_pos (Nat.succ_pos _) h
  constructor
  · apply Nat.eq_of_mul_eq_mul_right (pos n)
    rw [← orders, fullOrder, Nat.one_mul]
  · apply Nat.eq_of_mul_eq_mul_right (pos (n+1))
    rw [← orders, tooMany n (n+1) (by omega), Nat.zero_mul]

/-!
Takeaway. The auxiliary equality P(m,j + 1) + jP(m,j) = mP(m,j) counts possible extensions, including the j forbidden repeats. Its additive form also works when j exceeds m.
-/

end MathBooks.Discrete.S6_3

/-!
### 6.4 · Summing a row of Pascal’s triangle

[Lesson in print](books/Discrete.pdf#page=101)

Scope. The coefficient outside its row is zero. The row at index zero sums to one.
-/

namespace MathBooks.Discrete.S6_4

/-!
In the product of n copies of (1 + x), a term x to the power k arises by choosing x from k factors. The coefficient C(n,k) therefore counts k-element subsets. In a new row, each coefficient is the sum of two neighbors above it. Let rowPart(n,k) add the coefficients from index zero through k, including both endpoints. Extending coefficients by zero beyond the row simplifies the boundary.

A distinguished factor supplies x or 1. These alternatives yield two copies of row three, offset by one place. The first copy ends in the extra entry C(3,4) = 0. The other begins with zero because no subset of size zero uses the distinguished object.

Figure 6.4a. Add each column to obtain row four. The two endpoint zeros have different explanations.
-/

/-!
Figure 6.4. The totals on the cover double when an additional item becomes available.
-/

def c : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => c n k + c n (k+1)
def rowPart (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => rowPart n k + c n (k+1)

/-!
Lemma · A shifted sum

For all n and k, rowPart(n + 1,k + 1) equals rowPart(n,k) plus rowPart(n,k + 1).

Proof. At k equal to zero the new prefix is 1 + C(n,0) + C(n,1), which matches the two old prefixes. Increasing k adds one new coefficient to the left. Pascal’s rule splits this coefficient into exactly the two terms needed to extend the old prefixes. This proves the identity by induction.
-/

theorem shifted (n k : Nat) :
    rowPart (n+1) (k+1) = rowPart n k + rowPart n (k+1) := by
  induction k with
  | zero => simp [rowPart, c]
  | succ k ih =>
    rw [rowPart, ih, c]
    simp only [rowPart]
    omega

/-!
Example · Small subsets

How many subsets of a six-element set have size at most two?

Solution. The empty set contributes one, singletons contribute six, and pairs contribute fifteen. Adding these gives 22. The prefix endpoint includes pairs.
-/

theorem smallSets : rowPart 6 2 = 22 := by decide

/-!
Group the subsets of A, B and C by size. At zero there is the empty set. At one come A, B, C as singletons. At two come AB, AC and BC. At three comes ABC. The counts are 1, 3, 3, 1. A request for four requires an object that does not exist, so its count is zero.
-/

/-!
Exercise 6.4.1 · Beyond the boundary

Prove C(n,k) is zero whenever k exceeds n.

Hint. Use the two neighboring positions one row earlier and check the boundary at row zero.
-/

/-!
Solution 6.4.1. In row zero every positive index vanishes. Moving from n to n + 1, an out-of-range entry has positive index. Both parent indices exceed n, so the two entries vanish by induction. Pascal’s rule gives zero.
-/

theorem outside (n k : Nat) (h : n < k) : c n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [c, ih k (by omega), ih (k+1) (by omega)]

/-!
Exercise 6.4.2 · All subsets

Deduce that the sum of row n equals 2 to the power n.

Hint. Extend a complete row by one zero, then apply the shifted-prefix identity.
-/

/-!
Solution 6.4.2. The initial row sums to one. In the shifted identity put k equal to n. The longer old prefix extends only by a zero coefficient, so both old prefixes equal the full old sum. Doubling yields the next power of two.
-/

theorem rowSum (n : Nat) : rowPart n n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shifted, rowPart, outside n (n+1) (by omega),
      ih, Nat.pow_succ]
    omega

/-!
Takeaway. The cover’s doubling rule gives 2⁸ = 256 at row eight. A second count makes eight independent decisions, include or omit, one per distinct object. Both arguments count every subset exactly once.
-/

end MathBooks.Discrete.S6_4

/-!
### 6.5 · Repetition and separators

[Lesson in print](books/Discrete.pdf#page=104)

Scope. Consecutive separators allow empty trays. A positive allocation reserves a unit per tray.
-/

namespace MathBooks.Discrete.S6_5

/-!
A subset records which distinct objects were selected. Now the objects are indistinguishable tiles and the trays are labelled. Encode n tiles in b + 1 trays by a word with n stars and b bars. Each bar closes a tray. For example, bar, star, bar, bar decodes to (0,1,0,0). The first bar closes an empty first tray, adjacent bars leave the third empty, and the empty final run records the fourth.

Define ways(n,b) to count these words by first symbol. A star leaves one fewer star. A bar leaves one fewer bar. When either symbol runs out there is a unique completion. The workshop proves how to translate between the words and actual allocations. In §6.6 we verify the size, coverage and uniqueness of the resulting list.
-/

/-!
Figure 6.5. Two adjacent bars leave the middle tray empty.
-/

def ways : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, b+1 => ways n (b+1) + ways (n+1) b
def c : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => c n k + c n (k+1)

/-!
Theorem · Stars and bars

The distribution count ways(n,b) equals C(n + b,b).

Proof. Choose the b separator positions among n + b slots. Filling every remaining slot by a star recovers the distribution. Algebraically, with no stars all slots are separators, and with no bars the choice is empty. With both symbols present, the two smaller problems are precisely the two terms in Pascal’s rule. For the zero-tile branch use C(b,b) = 1. Its induction step needs C(b,b+1) = 0, the first case above the diagonal. The workshops below verify the inverse maps between trays and separator words and the separate reduction for positive loads.
-/

theorem starsBars (n b : Nat) : ways n b = c (n+b) b := by
  have beyond (m j : Nat) (h : m < j) : c m j = 0 := by
    induction m generalizing j with
    | zero => cases j <;> first | omega | rfl
    | succ m ih =>
      cases j with
      | zero => omega
      | succ j => rw [c, ih j (by omega), ih (j+1) (by omega)]
  induction n generalizing b with
  | zero =>
    simp only [ways, Nat.zero_add]
    induction b with
    | zero => rfl
    | succ b ih => rw [c, beyond b (b+1) (by omega), Nat.add_zero, ih]
  | succ n ih =>
    induction b with
    | zero => rw [ways, c]
    | succ b ib =>
      rw [ways, ih, ib, Nat.add_succ (n+1), c,
        Nat.succ_add, Nat.add_succ n, Nat.add_comm]

/-!
Example · Empty trays allowed

Count allocations of five tiles to three trays.

Solution. Two bars make three trays. Choose their two positions among seven slots. There are 7 × 6 divided by 2, or 21, possible allocations.
-/

theorem trays : ways 5 2 = 21 := by rw [starsBars]; decide

/-!
Exercise 6.5.1 · Positive occupancies

Count allocations of five tiles to three trays if every tray receives at least one tile. Verify the reduced count.

Hint. Reserve one tile for each tray and count what is free to move.
-/

/-!
Solution 6.5.1. First check feasibility. The total must be at least the three compulsory tiles, and 5 ≥ 3. The valid triple (3,1,1) gives (2,0,0) of total two and is recovered by adding one. Trying (2,0,3) instead gives (1,0,2) of total three because natural subtraction stops at zero. For the positive triples choose two bar positions among four slots. This gives six. The general inverse proof follows in the workshop.
-/

theorem reduced : ways 2 2 = 6 := by rw [starsBars]; decide

/-!
Exercise 6.5.2 · Two trays

Show that two trays can receive n tiles in exactly n + 1 ways.

Hint. Specify the first tray completely. The second tray is then forced.
-/

/-!
Solution 6.5.2. The first tray can hold any number from zero through n. That choice fixes the second tray. In the recurrence, adding a star increases the count by one because the branch with no bars remaining has only one continuation.
-/

theorem twoTrays (n : Nat) : ways n 1 = n+1 := by
  induction n with
  | zero => rw [ways]
  | succ n ih => rw [ways, ih, ways]

/-!
Takeaway. An allocation to b trays uses b − 1 separators when b is positive. Parameterizing the model by separators keeps the case of one tray in the domain.
-/

/-!
Workshop · Reading a separator word in both directions

Label the trays from left to right. The first tray has a count a, and the remaining tray counts form a list xs. Write false for a tile and true for a separator. The word for (2, 0, 3) has bars at positions three and four. A bar at either end and two consecutive bars are all legal.

Construction. Encode by writing a run of tiles and then, if another tray follows, a bar and the rest of the encoding. For example, tile, bar, tile, tile, bar records (1,2,0). Decode this word from right to left. A bar puts the unfinished count at the front of the completed list and starts a fresh count of zero. A tile increases the unfinished count.
-/

def encode (a : Nat) : List Nat → List Bool
  | [] => List.replicate a false
  | b :: bs => List.replicate a false ++ true :: encode b bs

/-!
Figure 6.5a. Read the word from its last symbol to its first. A final bar preserves a zero run.
-/

def addTile (p : Nat × List Nat) := (p.1 + 1, p.2)
def splitWord : List Bool → Nat × List Nat
  | [] => (0, [])
  | true :: w => (0, (splitWord w).1 :: (splitWord w).2)
  | false :: w => addTile (splitWord w)

/-!
Lemma. Prepending a run of k tiles adds k to the first count and leaves every later count unchanged.

Proof. The empty run changes nothing. Peeling off the first tile leaves the shorter run, and the final increment supplies the missing unit.
-/

theorem runTiles (k : Nat) (w : List Bool) :
    splitWord (List.replicate k false ++ w) =
      ((splitWord w).1 + k, (splitWord w).2) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, splitWord, ih, addTile, Nat.add_assoc]

/-!
Theorem. For every a in the naturals and xs a list of natural numbers, splitting the encoding recovers every tray. In symbols, (splitWord ∘ encode)(a,xs) = (a,xs), reading encode as a function on pairs.

Proof. Induct on the remaining trays. With one tray apply the run lemma to the empty word. With more trays first recover the tail by induction. The intervening bar inserts a zero at the front. The run lemma then changes that zero to the original first count.
-/

theorem recoverTrays (a : Nat) (xs : List Nat) :
    splitWord (encode a xs) = (a, xs) := by
  induction xs generalizing a with
  | nil => simpa [encode, splitWord] using runTiles a []
  | cons b bs ih =>
    rw [encode, runTiles, splitWord, ih]
    simp

/-!
Theorem. For every Boolean word w, (encode ∘ splitWord)(w) = w. This reverses recoverTrays, which started from tray counts. Here recoverWord starts from symbols.

Proof. Re-encoding (1,2,0) gives a tile, a bar, two tiles, a bar and no final tiles. This restores the terminal bar. In general induct on the word. The empty word gives a single empty tray. Prefixing a bar adds an empty first tray, while prefixing a tile increases the first run by one. In both cases induction restores the remaining symbols.
-/

theorem recoverWord (w : List Bool) :
    encode (splitWord w).1 (splitWord w).2 = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have step (a : Nat) (xs : List Nat) :
          encode (a+1) xs = false :: encode a xs := by
        cases xs <;> simp [encode, List.replicate_succ]
      simp only [splitWord, addTile, step, ih]
    · simp [splitWord, encode, ih]

/-!
Lemma. An allocation with b further trays gives exactly b bars and as many tiles as its total load.

Proof. A run contributes only tiles. Each transition to another tray contributes one bar. Add both contributions to the inventory of the tail.
-/

theorem inventory (a : Nat) (xs : List Nat) :
    (encode a xs).count true = xs.length ∧
    (encode a xs).count false = a + xs.sum := by
  have blanks (k : Nat) : (List.replicate k false).count true = 0 := by
    induction k with
    | zero => rfl
    | succ k h => simp [List.replicate_succ, h]
  induction xs generalizing a with
  | nil => simp [encode, blanks]
  | cons b bs ih =>
    simp [encode, List.count_append, blanks, (ih b).1, (ih b).2]

/-!
Workshop · A warm-up with three compulsory tiles

Each row joins one distribution of two free tiles to the positive distribution of five obtained by adding one to each entry. Read it in either direction.

Figure 6.5b. Every free pair of tiles lies together in one tray or apart in two trays.
-/

/-!
Lemma. Removing a compulsory tile. A positive triple with total five becomes a nonnegative triple with total two after subtracting one from each entry. Adding one to every entry is the inverse in both directions.

Proof. The three reserved tiles change total two into total five. First inverse law, (u + 1) − 1 = u for every natural u. Second inverse law, (x − 1) + 1 = x for positive x. Positivity is essential in the second calculation. At zero the left side is one because subtraction truncates.
-/

theorem reserveThree (x y z : Nat) :
    (0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z = 5 →
      (x-1)+(y-1)+(z-1) = 2 ∧ x-1+1 = x ∧ y-1+1 = y ∧ z-1+1 = z) ∧
    (x+y+z = 2 →
      0 < x+1 ∧ 0 < y+1 ∧ 0 < z+1 ∧ (x+1)+(y+1)+(z+1) = 5 ∧
      x+1-1 = x ∧ y+1-1 = y ∧ z+1-1 = z) := by
  omega

/-!
Workshop · Reserving one tile in every tray

Here b counts trays, whereas the earlier ways argument counted separators. For example, Free 2 3 holds for (1,1,0) because the length is three and the sum is two. Its image (2,2,1) satisfies Positive 2 3 because it still has length three, its sum is 2 + 3 = 5 and each entry is positive. First form the new list, then supply evidence that its length, sum and entries meet the conditions.
-/

def Free (n b : Nat) (xs : List Nat) : Prop :=
  xs.length = b ∧ xs.sum = n
def Positive (n b : Nat) (xs : List Nat) : Prop :=
  xs.length = b ∧ xs.sum = n + b ∧ ∀ x ∈ xs, 0 < x
def restore (xs : List Nat) := xs.map Nat.succ
def release (xs : List Nat) := xs.map Nat.pred

/-!
Lemma · Reserving tiles

Restoring one tile per tray takes a free allocation to a positive one. Releasing these tiles recovers the original allocation.

Proof. Each successor is positive. It adds one to the running total and leaves the number of entries unchanged. Summing the increments gives the length, even for an empty list. The predecessor of each successor is its original value.
-/

theorem reserve {n b : Nat} {xs : List Nat} (h : Free n b xs) :
    Positive n b (restore xs) ∧ release (restore xs) = xs := by
  obtain ⟨rfl, rfl⟩ := h
  induction xs with
  | nil => simp [Positive, restore, release]
  | cons x xs ih =>
    obtain ⟨⟨len, total, pos⟩, inv⟩ := ih
    change Positive _ _ (x.succ :: restore xs) ∧
      x :: release (restore xs) = x :: xs
    refine ⟨⟨by simp [len], ?_, ?_⟩, by rw [inv]⟩
    · simp only [List.sum_cons, List.length_cons, total]
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.succ_pos _
      · exact pos a ha

/-!
Lemma · Releasing tiles

Releasing one tile from every positive tray gives a free allocation. Restoring those tiles recovers the positive allocation.

Proof. For a positive entry x we have (x − 1) + 1 = x. Induction therefore restores the whole list. The release preserves length. By the preceding lemma, restoring it adds b to its sum. Compare this with the known total n + b and cancel b.
-/

theorem unreserve {n b : Nat} {xs : List Nat} (h : Positive n b xs) :
    Free n b (release xs) ∧ restore (release xs) = xs := by
  obtain ⟨len, total, pos⟩ := h
  have inv : restore (release xs) = xs := by
    clear len total
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx := pos x (by simp)
      have recov := ih (fun y hy => pos y (by simp [hy]))
      change x.pred.succ :: restore (release xs) = x :: xs
      rw [recov, Nat.succ_pred_eq_of_pos hx]
  have size : (release xs).length = b := by simp [release, len]
  have mass := (reserve (n := (release xs).sum) ⟨size, rfl⟩).1.2.1
  rw [inv, total] at mass
  exact ⟨⟨size, Nat.add_right_cancel mass.symm⟩, inv⟩

/-!
Figure 6.5c. Both paths return the starting list. The forward map in positiveBijection is restore.
-/

/-!
Theorem · The reduction for any number of trays

For each n and b there are maps in both directions between free and positive allocations that undo each other on the specified domains.

Proof. Choose f = restore and g = release. In reserve, the first component proves that the output satisfies Positive and the second proves g(f(xs)) = xs. In unreserve these components prove Free and f(g(ys)) = ys. The equalities concern underlying lists. The constraints are separate propositions, so no equality between proofs is needed.
-/

theorem positiveBijection (n b : Nat) :
    ∃ f g : List Nat → List Nat,
      (∀ xs, Free n b xs → Positive n b (f xs) ∧ g (f xs) = xs) ∧
      (∀ ys, Positive n b ys → Free n b (g ys) ∧ f (g ys) = ys) :=
  ⟨restore, release, fun _ h => reserve h, fun _ h => unreserve h⟩

end MathBooks.Discrete.S6_5

/-!
### 6.6 · Generating subsets without guessing

[Lesson in print](books/Discrete.pdf#page=113)

Scope. Coverage and absence of duplicates are separate requirements for an exact enumeration.
-/

namespace MathBooks.Discrete.S6_6

/-!
Assign a Boolean position to each item. A true entry selects the item, and false excludes it. Generate all masks of length n + 1 by taking every shorter mask twice, first with a leading false and then with a leading true. This order groups the results by the first decision. A fixed-size combination can be obtained by retaining just the masks with the desired number of true entries.

The zero-length output contains one mask, the empty word. In list notation it is \[\[\]\], whereas \[\] is an output containing no mask at all. Each later bit refers to a position even when two positions carry the same label. Can a membership test detect whether a mask appears twice?
-/

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 =>
    (masks n).map (List.cons false) ++
    (masks n).map (List.cons true)

/-!
Theorem · Coverage and soundness

A Boolean list w occurs in masks(n) exactly when its length equals n.

Proof. At zero the only output is the empty word. Forward, every longer generated mask has one head and an inductively certified tail of length n. Reverse, a list of length n + 1 has a tail of length n. By induction the tail is generated, and the head selects the correct block.
-/

theorem generated (w : List Bool) (n : Nat) :
    w ∈ masks n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [masks]
  | succ n ih =>
    cases w with
    | nil => simp [masks]
    | cons b w => cases b <;> simp [masks, ih]

/-!
Example · Two choices

Write the complete ordered output with two positions.

Solution. The length-one output contains false and true, in that order. Prefix both first by false and then by true. The pair with only the second bit set precedes the pair with only the first bit set.
-/

theorem two :
    masks 2 = [[false,false],[false,true],[true,false],[true,true]] :=
  rfl

/-!
Exercise 6.6.1 · Count the output

Show that the length of the output list is 2 to the power n.

Hint. Each prefixed list retains the old length. Add the lengths of the two halves.
-/

/-!
Solution 6.6.1. The initial output contains one empty mask. Mapping a fixed prefix onto every mask preserves the number of entries. Appending the two equal-sized blocks doubles the old count. The power recurrence gives the formula.
-/

theorem outputSize (n : Nat) : (masks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [masks, List.length_append, List.length_map, List.length_map,
      ih, Nat.pow_succ]
    omega

/-!
Exercise 6.6.2 · Three positions from four

Count the masks of length four containing exactly three true entries.

Hint. Choose the single position that is false.
-/

/-!
Solution 6.6.2. The full generator prints 2⁴ = 16 masks. Retain the ones with a single missing position. In order of that position the results are 0111, 1011, 1101 and 1110. Thus the filtered length is four. The following computation checks the filter directly.
-/

theorem threeOfFour :
    ((masks 4).filter (fun w => w.count true == 3)).length = 4 :=
  by decide

/-!
Suppose the shorter generator repeated 01. Prefixing false twice would put two copies of 001 in the same block, even though membership remained correct. A collision between 001 and a member of the true block is impossible because the first bits differ.
-/

/-!
Workshop · Why the generator never repeats a mask

Theorem. For every length, the output list contains no repeated word.

Proof. The initial list has a single word. Within a block, remove the common head. A collision would give equal tails in the smaller duplicate-free family. Between blocks the first bits disagree. These are the two obligations in nodup\_append, with the within-block check required once per block.
-/

theorem uniqueMasks (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    rw [masks, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map _ (by simp) ih
    · exact List.Pairwise.map _ (by simp) ih
    · intro a ha b hb
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      simp

/-!
Lemma. A two-branch list has no duplicate outputs. Let x and y be distinct labels. Prefix the lists in one duplicate-free family by x and those in another duplicate-free family by y. Their concatenation has no repeated list.

Proof. Within either block, equality would force the tails to be equal, contradicting distinctness of the original entries. Across blocks, equal lists would have equal heads. This would give x = y, contrary to the hypothesis. Either family may be empty.
-/

theorem distinctBlocks {A : Type} (x y : A) (hne : x ≠ y)
    (u v : List (List A)) (hu : u.Nodup) (hv : v.Nodup) :
    (u.map (List.cons x) ++ v.map (List.cons y)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun a e => a (List.cons.inj e).2) hu
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun a e => a (List.cons.inj e).2) hv
  · intro l hl r hr e
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    exact hne (List.cons.inj e).1

/-!
Workshop · From a count to the objects counted

Keep only masks with k selected positions. We can now connect three earlier pictures. Read each retained true bit as a separator and each false bit as a tile. First we must count the retained masks.
-/

def fixed (n k : Nat) :=
  (masks n).filter (fun w => w.count true == k)

/-!
Theorem · The generator realizes Pascal’s count

Exactly C(n,k) generated masks of length n have k true entries.

Proof. The empty word has zero true entries. On adding a position, prefixing false preserves the number of true entries. Prefixing true increases it by one. Thus at level k + 1 we add the old counts for k + 1 and k. At zero only the false branch can contribute.
-/

theorem fixedSize (n k : Nat) :
    (fixed n k).length = MathBooks.Discrete.S6_5.c n k := by
  simp only [fixed, ← List.countP_eq_length_filter]
  induction n generalizing k with
  | zero => cases k <;> simp [masks, MathBooks.Discrete.S6_5.c]
  | succ n ih =>
    simp only [masks, List.countP_append, List.countP_map]
    cases k with
    | zero =>
      simp [Function.comp_def, ih, MathBooks.Discrete.S6_5.c]
    | succ k =>
      simp [Function.comp_def, ih, MathBooks.Discrete.S6_5.c,
        Nat.add_comm]

/-!
Choose length n + b and retain exactly b true bits. Apply the separator decoder from §6.5 to each retained word. The resulting pairs record a first tray and the list of all subsequent trays.
-/

open MathBooks.Discrete.S6_5
def allocations (n b : Nat) :=
  (fixed (n+b) b).map splitWord

/-!
Lemma · Reading the inventory

A word has length equal to the number of tiles plus the number of separators.

Proof. For the empty word all three counts are zero. Either first symbol increases exactly one count and increases the length by one.
-/

theorem inventorySize (w : List Bool) :
    w.length = w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp <;> omega

/-!
Theorem · Counting actual allocations

The list allocations(n,b) has length ways(n,b), contains no duplicates, and contains (a,xs) exactly when xs has length b and the total load including a is n.

Proof. Filtering selects exactly the words of length n + b with b separators. Their count is the binomial coefficient just proved, equal to ways(n,b). Filtering preserves distinctness. Equal decoded outputs would encode back to equal words by recoverWord, so decoding preserves distinctness too. For membership, a selected word has n tiles by inventorySize. Apply inventory to its decoded counts, then recoverWord, to read off the required length and total. Conversely, encode a proposed allocation. Its inventory puts the word in the filtered list, and recoverTrays restores the input.
-/

theorem enumerates (n b : Nat) :
    (allocations n b).length = ways n b ∧
    (allocations n b).Nodup ∧
    ∀ a xs, (a, xs) ∈ allocations n b ↔
      xs.length = b ∧ a + xs.sum = n := by
  unfold allocations
  refine ⟨by rw [List.length_map, fixedSize, starsBars], ?_, ?_⟩
  · have h : (fixed (n+b) b).Nodup :=
      (uniqueMasks _).sublist List.filter_sublist
    apply List.Pairwise.map _ _ h
    intro u v ne he
    apply ne
    rw [← recoverWord u, ← recoverWord v, he]
  · intro a xs
    simp only [List.mem_map, fixed, List.mem_filter, generated,
      beq_iff_eq]
    constructor
    · rintro ⟨w, ⟨len, bars⟩, eq⟩
      have inv := inventory (splitWord w).1 (splitWord w).2
      rw [recoverWord, eq] at inv
      simp only at inv
      have total := inventorySize w
      omega
    · rintro ⟨size, sum⟩
      have inv := inventory a xs
      exact ⟨encode a xs,
        ⟨by rw [inventorySize, inv.1, inv.2, size, sum],
         inv.1.trans size⟩, recoverTrays a xs⟩

/-!
Example · All six positive assignments

What does the list of five tiles in three positive trays look like after restoring the compulsory tiles?

Solution. Filter four-bit words with two bars, decode the runs, then restore one tile per tray. In generator order we get (3,1,1), (2,2,1), (2,1,2), (1,3,1), (1,2,2) and (1,1,3). Exhaustiveness follows from enumerates and positiveBijection. The computation checks the order as well.
-/

theorem positiveList :
    (allocations 2 2).map (fun p => restore (p.1 :: p.2)) =
      [[3,1,1],[2,2,1],[2,1,2],[1,3,1],[1,2,2],[1,1,3]] := by
  decide

/-!
Takeaway. Counting a generated list answers a question about objects only after proving both coverage and uniqueness. Decoding is safe here because encoding provides a left inverse.
-/

end MathBooks.Discrete.S6_6

/-!
### 6.R · Counting competing pairs

[Lesson in print](books/Discrete.pdf#page=119)

Scope. A pair counted on two machines would need an explicit rule to avoid double counting.
-/

namespace MathBooks.Discrete.S6_R

/-!
Two jobs compete if they share a machine. In a group of n jobs, each unordered pair contributes one conflict. Define pairs recursively by adding a job. It competes with each of the previous jobs exactly once. We will compare assignments on two machines without enumerating the pairs. The central question is how much a single move changes the total.

Put jobs A, B and C on the left and D and E on the right. Within the left group we have AB, AC and BC. Within the right group we have DE. The crossing pairs are AD, AE, BD, BE, CD and CE. The product 3 × 2 counts each once because a crossing pair has exactly one left endpoint.
-/

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

/-!
Theorem · Merging two groups

For disjoint groups of sizes m and n, the merged pair count equals the two internal counts plus mn.

Proof. A pair lies entirely in one group or uses one member from each. The latter choices form an m by n grid. For the recurrence proof, start with the second group empty. Growing it by one introduces m + n new pairs, of which n are internal and m cross the boundary.
-/

theorem merge (m n : Nat) :
    pairs (m+n) = pairs m + pairs n + m*n := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [Nat.add_succ, pairs, ih, pairs, Nat.mul_succ]
    omega

/-!
Example · A split workload

Two machines receive 6 and 4 jobs. Count the conflicts and the cross-machine pairs.

Solution. The first group contributes fifteen conflicts and the second contributes six. The product 6 × 4 gives twenty-four pairs on separate machines. Their sum checks against the forty-five pairs of ten jobs.
-/

theorem workload :
    pairs 6 + pairs 4 = 21 ∧ 6*4 = 24 ∧ pairs 10 = 45 :=
  by decide

/-!
Exercise 6.R.1 · A closed form

Prove the division-free identity 2 pairs(n) + n = n².

Hint. Compare both sides at n + 1 and use the recurrence for the added pairs.
-/

/-!
Solution 6.R.1. Both sides start at zero. Adding one job increases twice the pair count by 2n and adds one to the linear term. These are exactly the increments obtained by expanding the next square. The identity also counts all ordered pairs, including repeated entries.
-/

theorem squareCount (n : Nat) : 2*pairs n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pairs]; grind

/-!
Exercise 6.R.2 · A balancing move

For loads a + 1 and b with b < a, show that moving one job from the first to the second strictly reduces conflicts.

Hint. The departing job loses a conflicts in the first group and gains b in the second.
-/

/-!
Solution 6.R.2. The moved job loses a conflicts with old neighbors and acquires b conflicts with new neighbors. All other pairs are unaffected. Since b is smaller, the new total strictly decreases. Expanding one recursive equation on each side expresses the exchange directly.
-/

theorem rebalance (a b : Nat) (h : b < a) :
    pairs a + pairs (b+1) < pairs (a+1) + pairs b := by
  rw [pairs, pairs]
  omega

/-!
Figure 6.R. Conflicts removed equal a. Conflicts introduced equal b. An improvement requires b to be smaller.

Takeaway. The theorem certifies one move. For a global minimum one would also need to show that strict moves terminate, that stopping forces balanced loads and that no feasible split has lower cost. A gap of one merely exchanges the loads.
-/

/-!
Theorem · Global balance on two machines

Let b and c be balanced loads, meaning b ≤ c ≤ b + 1. For any other loads x and y with the same total, the balanced split has no more conflicts.

Proof. Strict moves must terminate because each decreases a natural conflict count. At a stopping point the gap is at most one, since a gap of two would permit another move by rebalance after putting the larger load first. To certify global optimality directly, compare squared gaps. If b = c, the balanced gap is zero. Otherwise the total is odd and x and y cannot coincide. The balanced squared gap is one, so it is again smallest. Expanding the inequality and using 2 pairs(n) + n = n² gives the required comparison.
-/

theorem balancedMinimum (b c x y : Nat)
    (lo : b ≤ c) (hi : c ≤ b+1) (total : b+c = x+y) :
    pairs b + pairs c ≤ pairs x + pairs y := by
  have hb := squareCount b
  have hc := squareCount c
  have hx := squareCount x
  have hy := squareCount y
  have gap (u v : Nat) (hu : u ≤ v) (eq : b+c = u+v) :
      b*b + c*c + 2*(u*v) ≤ u*u + v*v + 2*(b*c) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
    by_cases h : b = c
    · subst c
      grind
    · by_cases e : d = 0
      · subst d
        grind
      · have pos : 0 < d*d := Nat.mul_pos (by omega) (by omega)
        have : c = b+1 := by omega
        subst c
        grind
  have sumSquare := congrArg (fun t => t*t) total
  rcases Nat.le_total x y with h | h
  · have p := gap x y h total
    grind
  · have p := gap y x h (by omega)
    grind

end MathBooks.Discrete.S6_R

/-!
## 7. Discrete probability

[Read in the PDF](books/Discrete.pdf#page=123)

Prerequisites. Use the product rule and complementary counting from Chapter 6. Rat denotes exact rational numbers.

Choose the elementary outcomes before doing arithmetic. For one fair die the outcomes are the six faces, all with equal weight. For two independent fair dice they are the 36 ordered pairs, also with equal weight. Sums are different. Only (1,1) makes two, whereas six ordered pairs make seven. A list of the eleven sums therefore cannot assign each sum the same weight.

Use exact rationals to record weights. A finite probability distribution assigns each outcome a nonnegative weight and has total weight one. An event is a collection of outcomes and its probability is the sum of their weights.

Scope. Probabilities have nonnegative weights of total one. A rational identity may hold on a larger domain. Conditioning requires positive mass.
-/

/-!
### 7.1 · From counts to probability

[Lesson in print](books/Discrete.pdf#page=123)

Scope. Frequencies count occurrences. A probability law needs positive total mass.
-/

namespace MathBooks.Discrete.S7_1

/-!
In a uniform experiment on t > 0 outcomes each weight is 1/t. Adding a such weights gives a/t. This is where equal weights are needed. With unequal weights, use the sum of weights rather than the number of outcomes.

In the opening grid, each of the 36 points has weight 1/36. The five-by-five region with both coordinates at most five is the complement of “at least one six”. It has 25 points. The last row and last column share (6,6). What would go wrong with the count 6 + 6?
-/

def share (a t : Rat) : Rat := a / t

/-!
Theorem · The complement rule

For any rational a and positive rational t, the shares of a and t − a add to one.

Proof. The two parts use the same total. Combine the fractions to get (a + t − a)/t. The numerator reduces to t, and division by the positive total gives one. For a probability model, impose 0 ≤ a ≤ t so both shares lie in the unit interval.
-/

theorem complement (a t : Rat) (h : 0 < t) :
    share a t + share (t-a) t = 1 := by
  unfold share
  grind

/-!
Example · At least one six

With two independent fair dice, find the probability that at least one shows six.

Solution. Keep the denominator at 36. The complementary region leaves 36 − 25 = 11 favorable pairs. Alternatively, add the six hits in the last row to the five remaining hits in the last column. Excluding the shared corner from the second group makes these groups disjoint. The probability is 11/36.
-/

theorem six : share (6*6 - 5*5) (6*6) = 11/36 := by
  decide +kernel

/-!
Exercise 7.1.1 · Disjoint events

Prove that the shares of two disjoint groups add to the share of their combined weight.

Hint. Write the two shares with an identical denominator. Where did disjointness enter?
-/

/-!
Solution 7.1.1. Disjointness lets us count the combined weight as a + b. Both fractions use the same denominator. Factor its reciprocal out of the sum by distributivity. The algebraic identity also holds for Lean’s total division at zero, outside the probability model.
-/

theorem disjointSum (a b t : Rat) :
    share a t + share b t = share (a+b) t := by
  unfold share
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

/-!
Exercise 7.1.2 · Changing units

Show that multiplying both weights by the same positive factor preserves the share when the total is positive.

Hint. Factor the scale out of the denominator and keep track of the two nonzero factors.
-/

/-!
Solution 7.1.2. Write the rescaled share as (a times k)/(t times k). The common factor k is nonzero and cancels. This explains why recording counts in thousands has no effect on a relative frequency.
-/

theorem rescale (a t k : Rat) (ht : 0 < t) (hk : 0 < k) :
    share (a*k) (t*k) = share a t := by
  unfold share
  grind

/-!
Rescale the observations. Among (1,2,2), the even positions give 2 hits out of 3. In (1,2,2,1,2,2), both numerator and denominator double, so 4/6 = 2/3. The distinct observed values in both samples are just 1 and 2. The positions carry the weights.
-/

/-!
Workshop · Building an event from observations

Choose a nonempty finite list and sample a position uniformly. The function hits counts passing positions, including repeated values. A test assigns each position to an event or to its complement. On a fair die, “even” and “at least four” both include 4 and 6. Ordinary addition would count those outcomes twice. The next statements explain what we may add safely.
-/

def hits {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + hits p xs

/-!
Theorem. The event and its complement partition the observations.

Proof. Both counts start at zero. At a new position exactly one of the tests succeeds. The combined count and the length therefore increase by the same amount.
-/

theorem splitCount {α : Type} (p : α → Bool) (xs : List α) :
    hits p xs + hits (fun x => !(p x)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [hits, h] <;> omega

/-!
Lemma. The event count never exceeds the length of the list.

Proof. In the partition identity the complementary count is a natural number, hence nonnegative. Dropping it gives the bound.
-/

theorem bounded {α : Type} (p : α → Bool) (xs : List α) :
    hits p xs ≤ xs.length := by
  have h := splitCount p xs
  omega

/-!
Theorem. The normalized event weight lies between zero and one whenever the numerator lies between zero and the positive denominator.

Proof. Multiplication by a positive total preserves order. After multiplying the desired inequalities by that total, they become the two bounds on the numerator.
-/

theorem unitInterval (a t : Rat) (h : 0 ≤ a) (k : a ≤ t) (p : 0 < t) :
    0 ≤ share a t ∧ share a t ≤ 1 := by
  unfold share
  have e := Rat.div_mul_cancel (a := a) (show t ≠ 0 by grind)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ p
    rw [e, Rat.zero_mul]
    exact h
  · apply Rat.le_of_mul_le_mul_right _ p
    rw [e, Rat.one_mul]
    exact k

/-!
Theorem · An event cut from a list

For every nonempty list, the share of positions passing a Boolean test lies between zero and one.

Proof. First 0 ≤ hits ≤ length, by nonnegativity and bounded. Converting whole counts to rationals preserves both inequalities. Since the length is positive, division by it gives 0 ≤ hits / length ≤ 1. On an empty list, hits and length both still return zero. There is no position to sample and this argument cannot normalize the count.
-/

theorem observedShare {α : Type} (p : α → Bool) (xs : List α)
    (h : 0 < xs.length) :
    0 ≤ share (hits p xs) xs.length ∧ share (hits p xs) xs.length ≤ 1 :=
  unitInterval _ _ Rat.natCast_nonneg
    (Rat.natCast_le_natCast.mpr (bounded p xs)) (Rat.natCast_pos.mpr h)

/-!
Theorem · Adding disjoint event probabilities

If no sampled position passes both tests, the two probabilities add to the probability of passing either test.

Proof. Induct on the observations. The head contributes zero or one to each side of the count identity because the two tests cannot both pass. Add the tail identity, convert the resulting sum to rationals, then use disjointSum with the same positive total.
-/

theorem disjointUnion {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = false) (live : 0 < xs.length) :
    share (hits p xs) xs.length + share (hits q xs) xs.length =
      share (hits (fun x => p x || q x) xs) xs.length ∧
    0 < (xs.length : Rat) := by
  refine ⟨?_, Rat.natCast_pos.mpr live⟩
  have count : hits p xs + hits q xs = hits (fun x => p x || q x) xs := by
    clear live
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have head := h x (by simp)
      have tail := ih (fun y hy => h y (by simp [hy]))
      cases hp : p x <;> cases hq : q x <;> simp [hits, hp, hq] <;> grind
  rw [disjointSum, ← count, Rat.natCast_add]

/-!
Example · Doubling a small sample

Compare the counts of even outcomes on the sample above, its repetition and the empty list.

Solution. Every occurrence of 2 contributes one hit. There are two, four and zero such positions respectively. Only the first two samples have positive length.
-/

theorem duplicateSample :
    let even := fun n : Nat => n % 2 == 0
    let xs := [1,2,2]
    hits even xs = 2 ∧ hits even (xs ++ xs) = 4 ∧ hits even [] = 0 ∧
      share (hits even xs) xs.length =
        share (hits even (xs ++ xs)) (xs ++ xs).length := by
  decide +kernel

end MathBooks.Discrete.S7_1

/-!
### 7.2 · Conditioning and independence

[Lesson in print](books/Discrete.pdf#page=128)

Scope. Conditioning requires a positive reference weight, even if the joint weight is zero.
-/

namespace MathBooks.Discrete.S7_2

/-!
Let a = P(A), b = P(B) and j = P(A and B). Conditioning on B restricts the sample space to B, so P(A given B) = j/b if b > 0. Independence is instead the equality j = ab. It makes sense even when b = 0. The theorem below relates these tests where division is meaningful.

Check the four cells before doing any division. Each entry must be nonnegative. This restriction belongs to the probability model. The rational identity below only needs the divisor to be nonzero, which follows from b > 0.
-/

/-!
Figure 7.2. The intersection fixes the other three cells once both marginals are known.
-/

def cond (j b : Rat) : Rat := j / b
def independent (a b j : Rat) : Prop := j = a*b

/-!
Theorem · A test for independence

When b is positive, independence holds exactly when conditioning on B leaves the probability of A unchanged.

Proof. If j equals ab, divide by the nonzero factor b to obtain j/b = a. Conversely, multiply the conditional equality by b. The product (j/b)b equals j, so the result is j = ab. Both directions use the same positivity hypothesis.
-/

theorem unchanged (a b j : Rat) (hb : 0 < b) :
    independent a b j ↔ cond j b = a := by
  have nz : b ≠ 0 := by grind
  unfold independent cond
  constructor
  · intro h
    rw [h, Rat.mul_div_cancel nz]
  · intro h
    rw [← h, Rat.div_mul_cancel nz]

/-!
Figure 7.2a. Condition on B by keeping faces 4, 5 and 6. Two of the three retained faces also satisfy A.
-/

/-!
Example · A fair die

Let A mean even and B mean at least four. Find P(A given B).

Solution. The restricted outcomes are four, five and six, of which four and six are even. The joint probability is 2/6 and B has probability 3/6. Their ratio equals two thirds, larger than the original one half.
-/

theorem evenHigh : cond (2/6) (3/6) = 2/3 := by decide +kernel

/-!
Exercise 7.2.1 · Independence from the complement

Given independence, prove that the formal joint weight a − j equals a times the complementary weight 1 − b.

Hint. Write the remaining cell in the A row as the row total minus the joint cell.
-/

/-!
Solution 7.2.1. The event A splits into its portions inside B and outside B. The outside weight is a − j. Substitute j = ab and factor out a to obtain a(1 − b). This establishes independence from the complement even when b is one. Conditioning on the complement would additionally require 1 − b > 0, or b < 1.
-/

theorem complementEvent (a b j : Rat) (h : independent a b j) :
    independent a (1-b) (a-j) := by
  unfold independent at *
  grind

/-!
Exercise 7.2.2 · Disjoint positive events

Show that disjoint events of positive probability cannot be independent.

Hint. What sign must the product of two positive probabilities have?
-/

/-!
Solution 7.2.2. Disjointness makes the joint weight zero. If independence held, the product of two positive rational numbers would equal zero. A product of positive numbers is strictly positive, contradicting the equality.
-/

theorem incompatible (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    ¬ independent a b 0 := by
  have hp := Rat.mul_pos ha hb
  unfold independent
  grind

/-!
Takeaway. If b = 1 then the complement of B has zero weight. The product criterion still applies to it, while conditional probabilities given that event have no elementary meaning.
-/

/-!
Workshop · When the table describes an experiment

Theorem. The four cell weights are all nonnegative exactly when j is at least both zero and a + b − 1, and at most both a and b.

Proof. The first cell is j itself. Moving j to the other side of each off-diagonal inequality supplies the upper bounds. The remaining cell gives the second lower bound. Reversing the rearrangements proves sufficiency. The four expressions sum to one.
-/

theorem feasible (a b j : Rat) :
    (0 ≤ j ∧ 0 ≤ a-j ∧ 0 ≤ b-j ∧ 0 ≤ 1-a-b+j) ↔
    (0 ≤ j ∧ a+b-1 ≤ j ∧ j ≤ a ∧ j ≤ b) := by
  grind

/-!
Example · A table with a negative cell

Can two events each have weight 3/4 while their intersection has weight 1/4? Which cell would fail?

Solution. The individual-only cells weigh 1/2 each. The outside cell would be 1 − 3/4 − 3/4 + 1/4 = −1/4. These three proposed input numbers all lie between zero and one, yet no experiment has this table.
-/

theorem impossibleTable :
    let a : Rat := 3/4
    let b : Rat := 3/4
    let j : Rat := 1/4
    a-j = 1/2 ∧ b-j = 1/2 ∧ 1-a-b+j = -1/4 ∧ ¬ (a+b-1 ≤ j) := by
  decide +kernel

/-!
Example · A nonempty event of probability zero

Can a finite probability space have a nonempty event that cannot serve as a conditioning event?

Solution. Give false weight one and true weight zero. These two weights are nonnegative and total one. The event consisting of true alone contains a point, but has mass zero. The expression for its conditional probability therefore has a zero denominator.
-/

def weight (b : Bool) : Rat := if b then 0 else 1

/-!
The last conjunct exhibits a point in the event. Testing whether an event contains a point cannot replace testing whether its total weight is positive.

Figure 7.2b. The selected event contains the outcome true alone. Its weight is zero.
-/

theorem nullSingleton :
    (∀ b, 0 ≤ weight b) ∧ weight false + weight true = 1 ∧
    (∃ b : Bool, b = true ∧ weight b = 0) := by
  refine ⟨?_, by decide +kernel, true, rfl, rfl⟩
  intro b
  cases b <;> decide +kernel

end MathBooks.Discrete.S7_2

/-!
### 7.3 · Bayes’ rule and base rates

[Lesson in print](books/Discrete.pdf#page=131)

Scope. The two detector rates use row totals. The posterior uses the flagged column total.
-/

namespace MathBooks.Discrete.S7_3

/-!
An optical sorter flags objects with faint markings. Ask two questions. Among the marked objects, what fraction trigger a flag? Among the flagged objects, what fraction are marked? Read one row and one column before trying to exchange these questions.
-/

/-!
Figure 7.3. Read down the flagged column. These frequencies give 90 genuine flags among 585.

Among 100 marked objects there are 90 flags, so the first answer is 90/100. Among 585 flags there are 90 marked objects, so the second answer is 90/585. The numerator is the same. The denominators count different populations.

Change only the prior. At one percent marked, the two parts of the flagged column are 90 and 495. At ten percent marked, the same rates in a batch of 10,000 give 900 and 450. Predict which flagged group is now larger before attempting Exercise 7.3.1.

To write Bayes’ rule, put a = P(marked), b = P(flagged) and j = P(marked and flagged). Given a prior p, the detector’s hit and stray rates yield j = p × hit and b = p × hit + (1 − p) × stray by partitioning all flags.
-/

def posterior (p hit stray : Rat) : Rat :=
  (p*hit) / (p*hit + (1-p)*stray)

/-!
Theorem · Bayes’ rule

For positive rational a and b and joint weight j, P(A given B) equals P(B given A) times a divided by b. Thus j/b = ((j/a)a)/b, and multiplying the result by b recovers j.

Proof. First restrict to A. Its fraction that also lies in B is j/a. Multiplication by a restores the joint weight j. Restrict instead to B by dividing this weight by b. The two positive marginals ensure that both conditional probabilities exist. Multiplication by b recovers the joint probability from the posterior in exactly the same way.
-/

theorem bayes (a b j : Rat) (ha : 0 < a) (hb : 0 < b) :
    j/b = ((j/a)*a)/b ∧ (j/b)*b = j := by
  constructor
  · rw [Rat.div_mul_cancel (by grind : a ≠ 0)]
  · exact Rat.div_mul_cancel (by grind)

/-!
Workshop · From the four cells to the posterior

Build the formula from a table of probabilities. Let a and b be the marked weights with and without a flag. Use c and d for the corresponding unmarked weights. Before simplifying a ratio, circle the row or column that has to be nonempty.

Theorem · Conditional rates from a joint distribution

Suppose the four weights are nonnegative and sum to one, both rows have positive weight and a + c is positive. With prior a + b, hit rate a/(a + b) and stray rate c/(c + d), the posterior is a/(a + c). Its denominator before division is exactly the weight of the flagged column.

Proof. The unmarked weight is 1 − (a + b) = c + d. Multiplying each conditional rate by its own row weight cancels a positive denominator, recovering a and c. Their sum is the positive flagged weight, and the marked contribution is a. Nonnegativity makes the cells probabilities. Only the row totals and normalization enter the cancellation.
-/

theorem fromCells (a b c d : Rat)
    (law : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+c+d = 1)
    (m : 0 < a+b) (u : 0 < c+d) (f : 0 < a+c) :
    let p := a+b
    let h := a/(a+b)
    let s := c/(c+d)
    p*h + (1-p)*s = a+c ∧ 0 < p*h + (1-p)*s ∧
      posterior p h s = a/(a+c) := by
  dsimp only
  have h₁ : (a+b)*(a/(a+b)) = a := by
    rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt m)]
  have h₂ : (1-(a+b))*(c/(c+d)) = c := by
    rw [show 1-(a+b) = c+d by grind, Rat.mul_comm,
      Rat.div_mul_cancel (Rat.ne_of_gt u)]
  unfold posterior
  rw [h₁, h₂]
  exact ⟨rfl, f, rfl⟩

/-!
Example · Rare markings

One item in 100 is marked. The sorter flags 9 in 10 marked items and 1 in 20 unmarked items. What fraction of flags are genuine?

Solution. Use the 10,000 objects in the table. Of the 100 marked items 90 trigger flags. The remaining 9,900 contribute 495 flags. Thus 90/(90 + 495) = 90/585 = 2/13. Most flags come from unmarked objects even though the stray rate is small.
-/

theorem sorter : posterior (1/100) (9/10) (1/20) = 2/13 := by
  decide +kernel

/-!
Exercise 7.3.1 · A different prior

Keep the same two flag rates but raise the prior probability to one tenth. Find the new posterior.

Hint. Start with ten thousand objects and partition the flagged column by true marking status.
-/

/-!
Solution 7.3.1. Now 1,000 of the 10,000 objects are marked. They yield 900 genuine flags and the other 9,000 yield 450 stray flags. The new posterior is 900/1,350 = 2/3.
-/

theorem richer : posterior (1/10) (9/10) (1/20) = 2/3 := by
  decide +kernel

/-!
Exercise 7.3.2 · An uninformative flag

Prove that equal positive flag rates leave the prior p unchanged.

Hint. Factor the common positive flag rate from the denominator.
-/

/-!
Solution 7.3.2. For equal rates r, the denominator pr + (1 − p)r equals r. Positivity permits cancellation in pr/r. This rational identity holds for every rational p. As probabilities we also require 0 ≤ p ≤ 1 and 0 < r ≤ 1. At r = 0, the denominator vanishes and that cancellation fails. No object has been flagged.
-/

theorem noNews (p r : Rat) (h : 0 < r) :
    posterior p r r = p := by
  unfold posterior
  have e : p*r + (1-p)*r = r := by grind
  rw [e, Rat.mul_div_cancel (by grind : r ≠ 0)]

/-!
Takeaway. The denominator in posterior includes flags from both groups. Using only the flag rate among unmarked items there would confuse a conditional rate with the total probability of evidence.
-/

/-!
Workshop · When the conditional question has no answer

A detector can flag nobody. Even perfect arithmetic cannot select a random flagged item from an empty group. Use an optional result to force the caller to distinguish this case from a real proportion equal to zero.
-/

def amongFlags (genuine other : Nat) : Option Rat :=
  if genuine + other = 0 then none
  else some ((genuine : Rat) / ((genuine + other : Nat) : Rat))

/-!
Example. Compare empty, rare and more frequent marked populations.

Solution. Supply the two parts of the flagged column for each prior. The optional result records 2/13 and 2/3 in the two populated samples. With no flags it returns none. One false flag and no genuine flag instead gives a defined proportion of zero.
-/

theorem threeBatches :
    amongFlags 0 0 = none ∧ amongFlags 90 495 = some (2/13) ∧
    amongFlags 900 450 = some (2/3) := by decide +kernel

/-!
Example · No flags or no genuine flags?

Compare an empty flagged population with a single false alarm.

Solution. In the first case the total is zero and division is skipped. In the second the denominator is one and the numerator is zero. These two answers have different constructors.
-/

theorem undefinedOrZero :
    amongFlags 0 0 = none ∧ amongFlags 0 1 = some 0 := by
  decide +kernel

end MathBooks.Discrete.S7_3

/-!
### 7.4 · Expectation and spread

[Lesson in print](books/Discrete.pdf#page=135)

Scope. A Bernoulli weight lies between zero and one, including both endpoints.
-/

namespace MathBooks.Discrete.S7_4

/-!
A law lists pairs (x,w) with an outcome x and weight w. Probabilistic weights are nonnegative and sum to one. A payoff f assigns f(x) to that outcome. The function avg sums w × f(x). The identity payoff id returns x itself. The variance of these values is the average squared distance from their mean.

For payoffs f and g on the same list, each outcome carries the same weight w in both averages. The sum rule uses these shared weights. Independence of the payoffs is unnecessary. Even signed weights allow the algebra, though weights 2 and −1 would fail to define a probability distribution.
-/

abbrev Law := List (Rat × Rat)
def avg (f : Rat → Rat) : Law → Rat
  | [] => 0
  | (x,w) :: xs => w*f x + avg f xs
def variance (xs : Law) : Rat :=
  avg (fun x => (x - avg id xs)*(x - avg id xs)) xs
def coin (p : Rat) : Law := [(1,p),(0,1-p)]

/-!
Theorem · Linearity of expectation

For any rational constants a and b and functions f and g, the weighted mean of af + bg equals a times the mean of f plus b times the mean of g.

Proof. For an empty list both sides vanish. In a nonempty list split off the first pair. Distribute its weight over af(x) + bg(x) and use induction on the remaining pairs. Grouping all f terms and all g terms gives the desired linear combination. No independence assumption enters.
-/

theorem linear (xs : Law) (a b : Rat) (f g : Rat → Rat) :
    avg (fun x => a*f x + b*g x) xs = a*avg f xs + b*avg g xs := by
  induction xs with
  | nil => simp [avg, Rat.add_zero]
  | cons pair xs ih =>
    obtain ⟨x, w⟩ := pair
    simp only [avg, ih]
    grind

/-!
Example · A fixed payoff on two outcomes

Suppose the payoff always equals c. For weights p and 1 − p find the mean and variance, assuming 0 ≤ p ≤ 1 for the interpretation.

Solution. Weighting the two copies of c gives pc + (1 − p)c = c. Both deviations vanish and so does their weighted sum of squares. The algebra remains valid for any rational p.
-/

theorem fixedPayoff (c p : Rat) :
    let xs : Law := [(c,p),(c,1-p)]
    avg id xs = c ∧ variance xs = 0 := by
  dsimp only
  have h : avg id [(c,p),(c,1-p)] = c := by
    simp only [avg, id]
    grind
  refine ⟨h, ?_⟩
  unfold variance
  rw [h]
  simp only [avg]
  grind

/-!
Example · A two-point distribution

A variable takes value 2 with probability 3/4 and value 6 otherwise. Find its mean and variance.

Solution. The mean is (3 × 2 + 6)/4 = 3. The squared deviations from three are one and nine. Weighting them by 3/4 and 1/4 yields 3, so here the two quantities happen to agree.
-/

theorem twoPoint :
    let xs : Law := [(2,3/4),(6,1/4)]
    avg id xs = 3 ∧ variance xs = 3 := by decide +kernel

/-!
Predict first. For p = 0 or p = 1 the bit is fixed, so expect variance zero. At p = 1/2 both values lie half a unit from their mean. The predicted variance is 1/4.

Figure 7.4. An indicator and its square have identical values at both outcomes.
-/

/-!
Exercise 7.4.1 · An indicator

Prove that the mean of a zero-one indicator of success probability p is p.

Hint. Which product vanishes for every p? Check what happens to the other product when p equals zero.
-/

/-!
Solution 7.4.1. The success outcome contributes p times one. Failure contributes (1 − p) times zero. Adding gives p. The identity works even for deterministic indicators with p equal to zero or one.
-/

theorem coinMean (p : Rat) : avg id (coin p) = p := by
  simp [coin, avg, Rat.add_zero]

/-!
Exercise 7.4.2 · The Bernoulli variance

Derive p(1 − p) for the variance of the indicator.

Hint. Compute the deviations from p at the outcomes zero and one before squaring.
-/

/-!
Solution 7.4.2. Each bit b is zero or one, so b² = b. If X denotes this bit, averaging X² gives the same p as averaging X. Expanding the variance gives E(X²) − 2p E(X) + p² = p − p² = p(1 − p). Equivalently, read the table and weight its last column to get (1 − p)p² + p(1 − p)².
-/

theorem coinVar (p : Rat) : variance (coin p) = p*(1-p) := by
  unfold variance
  rw [coinMean]
  simp only [coin, avg]
  grind

/-!
Example · What fails at an inadmissible weight?

Compare the variances at 0, 1/2, 1 and 2.

Solution. Substitution gives zero, one quarter, zero and negative two. Only the first three are variances of probability laws. At p = 2 the weight assigned to zero is negative. The algebra still evaluates.
-/

theorem endpoints :
    variance (coin 0) = 0 ∧ variance (coin (1/2)) = 1/4 ∧
    variance (coin 1) = 0 ∧ variance (coin 2) = -2 := by
  simp only [coinVar]
  decide +kernel

/-!
Takeaway. The weights attach to outcomes before averaging. Averaging the distinct numerical values with equal weight would give four for the example, even though the lower value is three times as likely.
-/

end MathBooks.Discrete.S7_4

/-!
### 7.R · Dependence in a pair of trials

[Lesson in print](books/Discrete.pdf#page=139)

Scope. Fixing two marginals leaves the joint success weight subject to four cell constraints.
-/

namespace MathBooks.Discrete.S7_R

/-!
Let X and Y be indicators for events A and B. Fill the four cells from §7.2 with their sum S = X + Y. The marginal weights a and b are fixed. The intersection weight j may vary only within the bounds proved in feasible.

Figure 7.Rb. Read along a row to see how one event contributes to each weighted moment.

Add the rows for the two single successes. Their combined weight is a + b − 2j. In the first moment it cancels the joint contribution 2j down to a + b. In the second moment we add 4j instead, leaving a + b + 2j. Which sums have positive weight if the two bits are identical, independent or always opposite?
-/

def moment (a b j : Rat) (f : Rat → Rat) : Rat :=
  j*f 2 + (a+b-2*j)*f 1 + (1-a-b+j)*f 0
def spread (a b j : Rat) : Rat :=
  let m := moment a b j id
  moment a b j (fun x => (x-m)*(x-m))

/-!
Theorem · The mean ignores dependence

The mean of S equals a + b for every joint success weight j.

Proof. Two successes contribute 2j to the expectation. Exactly one contributes a + b − 2j, and zero contributes nothing. The joint term cancels, leaving the sum of the marginal probabilities. The identity is polynomial and therefore also holds for weights outside the probability domain.
-/

theorem meanSum (a b j : Rat) : moment a b j id = a+b := by
  simp only [moment, id]
  grind

/-!
Figure 7.R. Three pairs of fair bits have the same mean sum and different variances.
-/

/-!
Example · The same fair bit twice

Use one fair bit for both trials. What is the variance of the sum?

Solution. Both success probabilities and the joint probability are one half. The sum takes only zero and two with equal weight, and its mean is one. Both deviations have squared magnitude one, so the variance equals one.
-/

theorem shared : spread (1/2) (1/2) (1/2) = 1 := by
  decide +kernel

/-!
Exercise 7.R.1 · Opposite fair bits

Let Y equal one minus X for a fair bit X. Find the variance.

Hint. List the two possible pairs when the second bit is the complement of the first.
-/

/-!
Solution 7.R.1. The joint probability is zero. Exactly one trial succeeds every time. Thus the sum is identically one and every squared deviation from its mean vanishes.
-/

theorem opposite : spread (1/2) (1/2) 0 = 0 := by
  decide +kernel

/-!
Exercise 7.R.2 · Isolate the correction

Prove that the variance equals the sum of the two Bernoulli variances plus twice the difference j − ab.

Hint. In the square of a sum, which product appears twice?
-/

/-!
Solution 7.R.2. Write m = a + b. Expanding the weighted squared deviations gives the second moment minus m². The second moment is 4j + a + b − 2j. Subtract a² + 2ab + b² and group terms by marginal to obtain the claimed decomposition.
-/

theorem correction (a b j : Rat) :
    spread a b j = a*(1-a) + b*(1-b) + 2*(j-a*b) := by
  unfold spread
  rw [meanSum]
  simp only [moment]
  grind

/-!
Theorem · The line of fair pairs

For two fair indicators, feasible intersection weights are exactly 0 ≤ j ≤ 1/2. On that segment the variance of their sum equals 2j.

Proof. Substitute a = b = 1/2 in feasible. Both lower bounds become zero and both upper bounds become 1/2. In correction the two marginal variances contribute 1/2, cancelled by −2ab. At j = 0 the variance is zero. At j = 1/4 it is 1/2, and at j = 1/2 it is one.
-/

theorem fairLine (j : Rat) :
    ((0 ≤ j ∧ 0 ≤ 1/2-j ∧ 0 ≤ 1/2-j ∧ 0 ≤ 1-1/2-1/2+j) ↔
       0 ≤ j ∧ j ≤ 1/2) ∧ spread (1/2) (1/2) j = 2*j := by
  rw [MathBooks.Discrete.S7_2.feasible, correction]
  grind

/-!
Figure 7.Ra. Fair bits trace a straight segment from zero variance to one. The middle point is independence.
-/

/-!
Takeaway. The covariance j − ab is the mean of XY minus the product of the means. A positive covariance increases the variance above the independent value. A negative one reduces it. For fair bits the two extreme values occur at j = 0 and j = 1/2.
-/

end MathBooks.Discrete.S7_R

/-!
## 8. Advanced counting techniques

[Read in the PDF](books/Discrete.pdf#page=142)

Prerequisites. Use 5.2, 6.4 and 6.6. Read Appendix B before the merge budget.

Start with a strip of length zero. Its one tiling is the empty list. A strip of length one has one tiling, a single square. These are meaningful completed objects. We will count the longer strips by their first tile, then see what remains of the argument when all we retain is a recurrence.

Later, a power series records all those counts at once. Before using it, we will learn to check initial values and to distinguish a partition into disjoint cases from a count with overlaps.

Scope. Series are coefficient sequences. No analytic convergence is assumed. The merge calculation concerns a budget on powers of two.
-/

/-!
### 8.1 · A recurrence from the first tile

[Lesson in print](books/Discrete.pdf#page=143)

Scope. Count the empty tiling once. A domino can start a strip only when two cells remain.
-/

namespace MathBooks.Discrete.S8_1

/-!
A square has width one and a domino has width two. Record the widths in their order along the strip. At length n + 2 a square first leaves n + 1 cells, while a domino first leaves n. The cases are disjoint because a first width cannot be both one and two. They are exhaustive because there are no other permitted tiles. Both facts are needed to add the counts.

The generator places the square-first block before the domino-first block. Its length counts output positions. To conclude that it counts distinct legal tilings we still have to check legality, completeness and the absence of repeats.
-/

/-!
Figure 8.1. An initial square or domino leaves a shorter legal strip.
-/

def tiles : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [[1]]
  | n+2 =>
    (tiles (n+1)).map (List.cons 1) ++ (tiles n).map (List.cons 2)
def count : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => count (n+1) + count n

/-!
Theorem · Counting the generator

For every n the length of the generated list equals the recurrence count at n.

Proof. At lengths zero and one there is exactly one list. For n + 2, the two recursive calls produce lists of the predicted lengths by induction. Prepending a fixed tile to each tiling changes no list count. Concatenation adds the two lengths, giving the recursive formula.
-/

theorem size : ∀ n, (tiles n).length = count n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [tiles, List.length_append, List.length_map, List.length_map,
      size n, size (n+1), count]

/-!
Example · A strip of length four

Produce all tilings of a strip of length four in generator order.

Solution. The square-first block is (1,1,1,1), (1,1,2), (1,2,1). The domino-first block is (2,1,1), (2,2). Removing each first piece recovers a suffix from the indicated shorter generator. The theorem exactTiles below checks both directions for all lengths.
-/

theorem four : tiles 4 =
    [[1,1,1,1],[1,1,2],[1,2,1],[2,1,1],[2,2]] := by decide

/-!
Exercise 8.1.1 · No missing lengths

Prove that the recurrence count is positive for every n.

Hint. Imagine a strip tiled entirely by squares. How does the recurrence preserve a positive summand?
-/

/-!
Solution 8.1.1. The first counts are count(0) = 1, count(1) = 1, count(2) = 2 and count(3) = 3. A later value is the sum of two earlier values, at least one of which is positive by induction. This guarantees a nonempty output list. It does not yet certify any particular entry.
-/

theorem positive : ∀ n, 0 < count n
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    rw [count]
    have h := positive n
    omega

/-!
Exercise 8.1.2 · Strict growth

Show that a strip of length n + 2 has more tilings than a strip of length n + 1.

Hint. Subtract the count one width earlier and identify the remaining positive term.
-/

/-!
Solution 8.1.2. Strict growth begins from length one to length two. At each step from n + 1 to n + 2 the square-first block already has the old size. The domino-first block contributes count(n) additional entries, a strictly positive number by the preceding proof.
-/

theorem grows (n : Nat) : count (n+1) < count (n+2) := by
  rw [count]
  have h := positive n
  omega

/-!
Takeaway. An empty list of tilings would mean impossibility. A list containing the empty tiling records one successful completion. This distinction determines the contribution of the final domino.
-/

/-!
Workshop · Exact enumeration of a strip

A strip is legal if every piece has width one or two and the widths add to its length. This definition tests a proposed word directly. It does not mention the generator.
-/

def Legal (n : Nat) (w : List Nat) :=
  w.sum = n ∧ ∀ x ∈ w, x = 1 ∨ x = 2

/-!
Example · Testing a proposed strip

Compare (1,2,1), (1,3) and (1,2) at width four.

Solution. The first uses only allowed pieces and sums to four. The second has the right sum but an illegal width. The third has allowed pieces but sums to three.
-/

theorem legalTests :
    Legal 4 [1,2,1] ∧ ¬ Legal 4 [1,3] ∧ ¬ Legal 4 [1,2] := by
  simp [Legal]

/-!
Theorem. A word appears in the list for n precisely when it is a legal tiling of width n.

Proof. From output to legality, the empty and one-cell generators give the required words directly. At width k + 2, strip off the prefix supplied by the generator. Its width is one or two. The relevant induction hypothesis gives the correct sum and allowed pieces on the shorter strip. Adding back the prefix restores the full sum.

From legality to output, positive piece widths force the empty list at width zero and a single square at width one. At width k + 2 the list is nonempty. A head of one leaves a legal word of width k + 1. A head of two leaves one of width k. Use the matching induction hypothesis, then reattach that head in the corresponding block.
-/

theorem exactTiles (n : Nat) (w : List Nat) :
    w ∈ tiles n ↔ Legal n w := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases w with
    | nil =>
      match n with
      | 0 => simp [tiles, Legal]
      | 1 => simp [tiles, Legal]
      | k+2 => simp [tiles, Legal]
    | cons x w =>
      have zero : ∀ v : List Nat, Legal 0 v ↔ v = [] := by
        intro v
        cases v with
        | nil => simp [Legal]
        | cons a t => simp [Legal]; omega
      match n with
      | 0 => rw [zero]; simp [tiles]
      | 1 =>
        simp only [tiles, List.mem_singleton, List.cons.injEq]
        rw [← zero]
        simp [Legal]
        grind
      | k+2 =>
        simp [tiles, ih (k+1) (by omega), ih k (by omega), Legal]
        grind

/-!
Theorem. The list of legal tilings has no duplicates.

Proof. Widths zero and one each yield a singleton. Within either block, removing the common prefix recovers a unique tail, so prefixing preserves distinctness. Across blocks, equal words would have to start with both one and two. These two checks exhaust the places where a duplicate could arise.
-/

theorem distinctTiles : ∀ n, (tiles n).Nodup
  | 0 => by simp [tiles]
  | 1 => by simp [tiles]
  | n+2 => by
    rw [tiles, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map _ (by simp) (distinctTiles (n+1))
    · exact List.Pairwise.map _ (by simp) (distinctTiles n)
    · intro a ha b hb
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
      simp

/-!
Takeaway. Use size for the list length, exactTiles for legality and coverage, and distinctTiles to rule out repeated entries. Together the three statements identify count(n) with the number of distinct legal strips.
-/

end MathBooks.Discrete.S8_1

/-!
### 8.2 · Finding and certifying a closed form

[Lesson in print](books/Discrete.pdf#page=147)

Scope. A recurrence determines a sequence only after enough initial values have been fixed.
-/

namespace MathBooks.Discrete.S8_2

/-!
Suppose a natural number sequence obeys a(n + 2) + 6a(n) = 5a(n + 1). Starting from a(0) = 2 and a(1) = 5 gives a(2) + 12 = 25, hence a(2) = 13. Cancellation is safe because if u + c = v + c then u = v. Replacing the recurrence by a subtraction in the naturals could silently turn a negative difference into zero.

A warning about existence. Starting with 1 and 0 would require a(2) + 6 = 0. There is no such natural number. Our first task is uniqueness under the assumption that two solutions exist.
-/

def follows (a : Nat → Nat) : Prop :=
  ∀ n, a (n+2) + 6*a n = 5*a (n+1)
def model (n : Nat) := 2^n + 3^n

/-!
Lemma · Uniqueness for two initial values

If two natural sequences satisfy the recurrence and agree at zero and one, they agree at every index.

Proof. At index zero use h0 and at index one use h1. At n + 2 call the induction hypothesis at n for e0 and at n + 1 for e1. The two recurrence equations now have equal right sides by e1. Their left sides share the same summand 6a(n) by e0. Cancel this common summand to obtain a(n + 2) = b(n + 2).
-/

theorem unique (a b : Nat → Nat) (ha : follows a) (hb : follows b)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    ∀ n, a n = b n
  | 0 => h0
  | 1 => h1
  | n+2 => by
    have e0 := unique a b ha hb h0 h1 n
    have e1 := unique a b ha hb h0 h1 (n+1)
    have u := ha n
    have v := hb n
    omega

/-!
Finding a candidate. Substitute the trial powers 1, r, r² into the first equation. Over the integers this gives r² − 5r + 6 = (r − 2)(r − 3) = 0. Try A times the powers of two plus B times the powers of three. To fit 2 and 5, solve A + B = 2 and 2A + 3B = 5. Subtract twice the first equation from the second to get B = 1, then A = 1. This finds constants. The check at every index comes next.
-/

/-!
Example · Check the candidate

Verify that the sum of the powers of two and three satisfies the recurrence.

Solution. Compare the multipliers of each power on both sides. At any n the multipliers of 2ⁿ are 4 + 6 = 5 × 2. Those of 3ⁿ are 9 + 6 = 5 × 3. Adding the two equalities gives the recurrence for model.
-/

theorem candidate : follows model := by
  intro n
  simp only [model, Nat.pow_succ]
  omega

/-!
Exercise 8.2.1 · Solve the initial-value problem

Prove the formula a(n) = 2 to the power n plus 3 to the power n when a starts at 2 and 5 and follows the recurrence.

Hint. Verify both starting values and substitute each power separately into the recurrence.
-/

/-!
Solution 8.2.1. At zero the formula gives 1 + 1 = 2. At one it gives 2 + 3 = 5. The previous calculation supplies the recurrence for the proposed formula, so uniqueness identifies the sequences at every index.
-/

theorem solve (a : Nat → Nat) (h : follows a)
    (u : a 0 = 2) (v : a 1 = 5) (n : Nat) :
    a n = 2^n + 3^n :=
  unique a model h candidate u v n

/-!
Figure 8.2. The first value alone leaves a choice. Compare the second entries of these two solutions.
-/

/-!
Exercise 8.2.2 · One value is insufficient

Exhibit two sequences satisfying the recurrence that agree at zero and differ at one.

Hint. Consider the two individual geometric solutions before adding them.
-/

/-!
Solution 8.2.2. Use the two individual geometric solutions. Both start at one. Their next terms, two and three, differ. Substitution of each power verifies its recurrence by the same multiplier calculation.
-/

theorem ambiguity :
    ∃ a b, follows a ∧ follows b ∧ a 0 = b 0 ∧ a 1 ≠ b 1 := by
  refine ⟨fun n => 2^n, fun n => 3^n, ?_, ?_, rfl, by decide⟩
  · intro n; simp only [Nat.pow_succ]; omega
  · intro n; simp only [Nat.pow_succ]; omega

/-!
Example · Impossible starting values

Can a natural-valued solution start at one and then zero?

Solution. At n = 0 the recurrence forces a(2) + 6 = 0. The left side is at least six.
-/

theorem impossibleStart (a : Nat → Nat) (ha : follows a)
    (h : a 0 = 1) : a 1 ≠ 0 := by
  have first := ha 0
  change a 2 + 6 * a 0 = 5 * a 1 at first
  omega

/-!
Takeaway. Choose the coefficients using the starting values. Check every recurrence equation by substitution. Invoke uniqueness only after those two tests have been met.
-/

end MathBooks.Discrete.S8_2

/-!
### 8.3 · The cost of merging equal halves

[Lesson in print](books/Discrete.pdf#page=150)

Scope. The level calculation assumes equal halves and a power-of-two input size.
-/

namespace MathBooks.Discrete.S8_3

/-!
Label a node by the length N of its list. A tree of height h has N = 2 to the power h entries at the root. Splitting into equal halves reduces the height by one. When merging two sorted lists, compare their heads, remove the smaller one and continue until either input is empty. Ties choose the left input. We count comparisons of keys, with a maximum budget of N − 1 per nonempty merge.

For eight entries the height is three. Read the tree from the leaves to the root. Four pairs cost at most four comparisons in total, the next two merges at most six, and the final merge at most seven. This gives 4 + 6 + 7 = 17.
-/

/-!
Figure 8.3. A comparison budget for eight entries split into equal halves.
-/

def budget : Nat → Nat
  | 0 => 0
  | h+1 => 2*budget h + (2^(h+1) - 1)

/-!
Theorem · Exact comparison budget

For every h, budget(h) + 2 to the power h equals h times 2 to the power h plus one.

Proof. At height zero the single item requires no comparisons. Put N = 2 to the power h. The next level costs twice the previous budget plus 2N − 1. Adding 2N to this gives twice the previous budget plus 4N − 1. Substitute the induction identity to obtain (h + 1)2N + 1. Positivity of N justifies the subtraction.
-/

theorem exactBudget (h : Nat) :
    budget h + 2^h = h * 2^h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have pos : 0 < 2^h := Nat.pow_pos (by decide)
    rw [budget, Nat.pow_succ, Nat.succ_mul h (2^h*2),
      ← Nat.mul_assoc h (2^h) 2]
    omega

/-!
Example · A list of sixteen

Find the comparison budget at height four.

Solution. Place two eight-entry trees below a new root. Each contributes 17 units and the last merge contributes 16 − 1 = 15. Thus 2 × 17 + 15 = 49, agreeing with 4 × 16 − 16 + 1.
-/

theorem sixteen : budget 4 = 49 := by decide

/-!
Exercise 8.3.1 · An upper bound

Prove that the budget is at most h times 2 to the power h.

Hint. Move the correction term to the other side by comparing with one.
-/

/-!
Solution 8.3.1. By the exact formula the only correction to the proposed upper bound is one minus 2 to the power h. This is nonpositive at every natural h, including equality at zero. Use the additive identity to avoid signed arithmetic.
-/

theorem upper (h : Nat) : budget h ≤ h*2^h := by
  have hb := exactBudget h
  have hp : 0 < 2^h := Nat.pow_pos (by decide)
  omega

/-!
Exercise 8.3.2 · A matching lower bound

For h at least two, prove that twice the budget is at least h times 2 to the power h.

Hint. For h at least two, reserve two copies of the input length out of h copies.
-/

/-!
Solution 8.3.2. Put N = 2 to the power h. The hypothesis gives 2N ≤ hN. The exact formula gives twice the budget as 2hN + 2 − 2N. Replacing the deducted 2N by the larger hN establishes the required inequality.
-/

theorem lower (h : Nat) (hh : 2 ≤ h) :
    h*2^h ≤ 2*budget h := by
  have hb := exactBudget h
  have hm := Nat.mul_le_mul_right (2^h) hh
  omega

/-!
Takeaway. For h ≥ 2 and N = 2 to the power h, the recurrence lies between hN/2 and hN. This establishes growth proportional to N log₂ N for the budget. A lower bound on the cost of an actual sorting algorithm still needs inputs witnessing high costs across its levels.
-/

/-!
Workshop · What happens inside one merge

A budget charges every merge its full allowance. The following counter follows the actual head comparisons on natural keys. Each recursive call removes one entry, so the total remaining length gives the termination argument.
-/

def comparisons : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    if x ≤ y then 1 + comparisons xs (y :: ys)
    else 1 + comparisons (x :: xs) ys
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp <;> omega

/-!
Lemma · A single merge stops in time

For two lists of total length N, this head comparison procedure uses at most N − 1 comparisons with natural subtraction.

Proof. An empty input costs zero, including when both lists are empty. If both are nonempty, then N ≥ 2. One comparison leaves N − 1 entries. Apply induction to the remaining merge, which uses at most N − 2 comparisons, and add the comparison just made.
-/

theorem mergeLimit (xs ys : List Nat) :
    comparisons xs ys ≤ xs.length + ys.length - 1 := by
  fun_induction comparisons xs ys <;> simp_all <;> omega

/-!
Example · Same lengths, different costs

Merge (1,3) with (2,4). Then merge (1,2) with (3,4). Can the length-four merge attain its budget?

Solution. The first merge removes 1, 2 and 3 by three comparisons. The second empties its first list in two comparisons. Thus the bound of three is attainable at this merge, although some inputs cost less.
-/

theorem smallMerges :
    comparisons [1,3] [2,4] = 3 ∧ comparisons [1,2] [3,4] = 2 := by
  simp [comparisons]

end MathBooks.Discrete.S8_3

/-!
### 8.4 · Generating functions as coefficient rules

[Lesson in print](books/Discrete.pdf#page=153)

Scope. Coefficients are formal. Each calculation uses only finitely many entries.
-/

namespace MathBooks.Discrete.S8_4

/-!
Restart indexing at zero. A formal power series has one integer coefficient for each natural index. For example, the constant sequence 2, 2, 2, … has cumulative sequence 2, 4, 6, … . Equality of series means equality at every index. No value is substituted for x and no convergence is assumed.

Multiplication by x shifts coefficients one position to the right and inserts zero at the start. To multiply by 1 − rx, subtract r times this shifted copy. Degree zero is untouched. Degree n + 1 becomes a(n + 1) − r a(n).

Figure 8.4. The constant term survives because the shifted sequence starts with zero.
-/

abbrev Series := Nat → Int
def factor (r : Int) (a : Series) : Series
  | 0 => a 0
  | n+1 => a (n+1) - r*a n
def unitSeries : Series
  | 0 => 1
  | _+1 => 0
def cumulative (a : Series) : Series
  | 0 => a 0
  | n+1 => cumulative a n + a (n+1)

/-!
Theorem · The formal geometric series

For every integer r, multiplying the series with coefficient r to the power n by 1 − rx gives the constant series one.

Proof. The initial coefficient equals r to the power zero, namely one. At each higher position the new coefficient is the difference of the next power and r times the previous power. These are equal by the power recursion and commutativity. Function extensionality combines the coefficient equalities.
-/

theorem geometric (r : Int) :
    factor r (fun n => r^n) = unitSeries := by
  funext n
  cases n with
  | zero => simp [factor, unitSeries]
  | succ n => simp [factor, unitSeries, Int.pow_succ, Int.mul_comm]

/-!
Example · Alternating coefficients

For r equal to −2, evaluate the coefficient at index three before and after multiplication.

Solution. Multiplication by the negative ratio −2 flips the sign at every step. The coefficients start 1, −2, 4, −8. At degree three the factor subtracts −2 × 4 from −8, giving zero.
-/

theorem alternating :
    ((-2:Int)^3 = -8) ∧ factor (-2) (fun n => (-2)^n) 3 = 0 :=
  by decide

/-!
Exercise 8.4.1 · Recover a sequence from its running sums

Prove that multiplying the cumulative series by 1 − x returns the original series.

Hint. Compare two consecutive cumulative sums, paying special attention to the constant term.
-/

/-!
Solution 8.4.1. If the running sums begin 3, 2, 6, keep 3 at index zero and then take 2 − 3 = −1 and 6 − 2 = 4. In general the new running sum at n + 1 equals the old sum plus the next input. Subtract the old sum to recover that input.
-/

theorem recover (a : Series) : factor 1 (cumulative a) = a := by
  funext n
  cases n with
  | zero => rfl
  | succ n => rw [factor, cumulative, Int.one_mul]; omega

/-!
Exercise 8.4.2 · Determine the inverse uniquely

If multiplication by 1 − rx gives the constant series one, show that the coefficient at every n equals r to the power n.

Hint. The constant coefficient fixes the first input. What recurrence does a zero higher coefficient impose?
-/

/-!
Solution 8.4.2. At degree zero the unchanged constant must equal one, giving a(0) = 1 = r⁰. At each degree n + 1 the output must vanish, so a(n + 1) = r a(n). Insert the induction hypothesis a(n) = rⁿ to obtain the next power.
-/

theorem unique (a : Series) (r : Int) (h : factor r a = unitSeries)
    (n : Nat) : a n = r^n := by
  induction n with
  | zero => simpa [factor, unitSeries] using congrFun h 0
  | succ n ih =>
    have e := congrFun h (n+1)
    rw [factor, unitSeries, ih] at e
    rw [Int.pow_succ, Int.mul_comm]
    omega

/-!
Takeaway. The operation factor implements multiplication by a specific linear polynomial. Its constant coefficient is one. That fact lets us determine each unknown coefficient from earlier ones without solving a division problem.
-/

end MathBooks.Discrete.S8_4

/-!
### 8.5 · Correcting a double count

[Lesson in print](books/Discrete.pdf#page=155)

Scope. A member of both classes is counted twice before the intersection is subtracted.
-/

namespace MathBooks.Discrete.S8_5

/-!
Test an observation with two predicates P and Q. Let the indicator of a test be one for true and zero for false. Compare the sum of the two indicators with the sum of the indicators for the union and intersection.

Figure 8.5. Compare the totals in each row. The last row exposes the double count.

Each occurrence has its own row. If two observations have equal values, include both rows. Summing the identity over a list will therefore count positions. For a finite set, list each element just once.
-/

def bit (b : Bool) : Nat := if b then 1 else 0
def hits (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => bit (p x) + hits p xs

/-!
Example · Repeated observations

How many entries of \[1, 2, 2, 3, 5\] are even or at most two?

Solution. The even indicators are 0,1,1,0,0 and the small-value indicators are 1,1,1,0,0. Both positions containing 2 are in the intersection. Thus 2 + 3 − 2 = 3 observations pass the union, although they display only two distinct values.
-/

theorem repeated :
    hits (fun n => n % 2 == 0 || n ≤ 2) [1,2,2,3,5] = 3 :=
  by decide

/-!
Theorem · Two tests

The count passing either test plus the count passing both equals the sum of the two individual counts.

Proof. For the empty list all counts vanish. At the head use its row in the indicator table. At the tail use the induction hypothesis. Adding these two equalities sums the identity over all observations. Keeping the intersection on the left avoids subtraction of naturals.
-/

theorem unionCount (p q : Nat → Bool) (xs : List Nat) :
    hits (fun x => p x || q x) xs + hits (fun x => p x && q x) xs =
      hits p xs + hits q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [hits]
    cases hp : p x <;> cases hq : q x <;> simp [bit] <;> omega

/-!
Exercise 8.5.1 · Counting failures

Show that the success and failure counts for one test sum to the list length.

Hint. A test and its negation contribute exactly one hit between them at each occurrence.
-/

/-!
Solution 8.5.1. Each entry contributes exactly one to the two counts together. The empty list has both counts zero. Removing the head decreases the total and the length by one, so the equality follows by induction.
-/

theorem partition (p : Nat → Bool) (xs : List Nat) :
    hits p xs + hits (fun x => !(p x)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [hits, List.length_cons]
    cases h : p x <;> simp [bit] <;> omega

/-!
Exercise 8.5.2 · A third test

Prove the three-test inclusion–exclusion identity for a single entry, with all pair indicators moved to the left.

Hint. Test one entry that passes all three tests. How often do the pairwise corrections remove it?
-/

/-!
Solution 8.5.2. When all three tests pass, add the hits for A, B and C. Subtract the hits for AB, BC and AC. This gives 3 − 3 = 0, so restore one hit for ABC to obtain 3 − 3 + 1 = 1. With two successes only their one common pair is subtracted. With fewer than two successes neither correction contributes. Move all pair counts to the left to state the identity with natural addition.
-/

theorem triple (a b c : Bool) :
    bit (a || b || c) + bit (a && b) + bit (b && c) +
      bit (a && c) = bit a + bit b + bit c + bit (a && b && c) := by
  cases a <;> cases b <;> cases c <;> decide

/-!
Theorem · Three tests on a list

For any three tests, the size of the union plus the three pair counts equals the sum of the individual counts plus the triple count. Each count includes all occurrences.

Proof. All terms start at zero. On adding one observation the increments obey the preceding identity for its three Boolean outcomes. Add the identity for the tail to obtain the new count equality.
-/

theorem threeCounts (p q r : Nat → Bool) (xs : List Nat) :
    hits (fun x => p x || q x || r x) xs +
      hits (fun x => p x && q x) xs + hits (fun x => q x && r x) xs +
      hits (fun x => p x && r x) xs =
    hits p xs + hits q xs + hits r xs +
      hits (fun x => p x && q x && r x) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have row := triple (p x) (q x) (r x)
    simp only [hits]
    omega

/-!
Takeaway. A pointwise identity can be summed across observations. For three events, subtracting every pair removes a triple intersection three times, so one copy of the triple must be restored.
-/

end MathBooks.Discrete.S8_5

/-!
### 8.6 · A sieve for periodic schedules

[Lesson in print](books/Discrete.pdf#page=158)

Scope. Check the counting interval and the common period before removing duplicate events.
-/

namespace MathBooks.Discrete.S8_6

/-!
Task A runs on every third day and task B on every fifth. Count the days free of both from day 1 through day n, endpoints included. Day zero is outside the schedule. On a shared task day, does subtracting both task counts from the length leave one too many free days or one too few?

Figure 8.6. Read down each five-day block. Day 15 carries both marks. A dash means a free day.

A shared day is removed twice, so add one back. Since 3 and 5 are coprime, being divisible by both is equivalent to being divisible by 15. Thus the correction counts multiples of 15. Each recursive counter examines the newly included last day.
-/

def mult (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mult d n + if (n+1) % d = 0 then 1 else 0
def freeDays : Nat → Nat
  | 0 => 0
  | n+1 => freeDays n +
      if (n+1) % 3 ≠ 0 ∧ (n+1) % 5 ≠ 0 then 1 else 0

/-!
Lemma · The overlap period

For each day d, both remainders modulo three and five vanish exactly when the remainder modulo fifteen vanishes.

Proof. Writing d = 15q + r with 0 ≤ r < 15, the multiples of three in this range are 0, 3, 6, 9, 12. Only zero is also divisible by five. Conversely, every multiple of fifteen is a multiple of both periods.
-/

theorem overlap (d : Nat) :
    (d % 3 = 0 ∧ d % 5 = 0) ↔ d % 15 = 0 := by omega

/-!
Theorem · Correcting for simultaneous tasks

For every n, the free count plus the counts of multiples of three and five equals n plus the count of multiples of fifteen.

Proof. On a free day only the free counter increases. On a day with one task only its counter increases. Both cases add one to each side. When both tasks occur, both individual counters increase. The day count and the overlap count then increase together. The initial values are all zero.
-/

theorem sieve (n : Nat) :
    freeDays n + mult 3 n + mult 5 n = n + mult 15 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [freeDays, mult, ← overlap]
    split <;> split <;> split <;> split <;> omega

/-!
Example · One cycle

How many days are free during the first fifteen days?

Solution. There are five multiples of three, three multiples of five and one day shared by the schedules. Seven days are occupied, so eight remain free. The recursive count checks this directly.
-/

theorem cycleDays : freeDays 15 = 8 := by decide

/-!
Exercise 8.6.1 · A counter in closed form

Prove that the three-day task has occurred exactly n divided by three times, rounded down.

Hint. Compare the quotient on consecutive days. Which remainders cause it to rise?
-/

/-!
Solution 8.6.1. The quotient starts at zero. The quotient for n + 1 exceeds the quotient for n by one exactly when n + 1 is divisible by three. Otherwise the quotients agree. This is precisely the update rule for the counter.
-/

theorem thirds (n : Nat) : mult 3 n = n/3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mult, ih]; split <;> omega

/-!
Exercise 8.6.2 · No simulation required

Derive an exact formula using floor division for all three counters in the sieve.

Hint. Apply the same quotient step at divisors five and fifteen before combining the counters.
-/

/-!
Solution 8.6.2. Repeat the quotient argument for five and fifteen. Replace each counter by its quotient in the sieve identity. The free count can now be found using three divisions, independently of how many days are requested.
-/

theorem formula (n : Nat) :
    freeDays n + n/3 + n/5 = n + n/15 := by
  have fifths (k : Nat) : mult 5 k = k/5 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [mult, ih]; split <;> omega
  have both (k : Nat) : mult 15 k = k/15 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [mult, ih]; split <;> omega
  rw [← thirds, ← fifths, ← both, sieve]

/-!
Endpoint check. On day 14 the free count is 14 − 4 − 2 + 0 = 8. On day 15 it is 15 − 5 − 3 + 1 = 8. The extra day belongs to both tasks. In general n = dq + r with 0 ≤ r < d includes the qth multiple of d when q > 0 but excludes the next one.

Takeaway. For periods sharing a factor, the overlap period is their least common multiple. Periods four and six would first coincide on day twelve, well before their product.
-/

end MathBooks.Discrete.S8_6

/-!
### 8.R · A generating function for tilings

[Lesson in print](books/Discrete.pdf#page=161)

Scope. A shift by two positions leaves the first two coefficients without a domino contribution.
-/

namespace MathBooks.Discrete.S8_R

/-!
Return to the square and domino strips in §8.1. The integer coefficient sequence t starts with t₀ = 1, t₁ = 1 and t₂ = 2. The single shift starts with 0, 1, 1 and the double shift with 0, 0, 1. Define op to subtract both shifts, implementing multiplication by 1 − x − x². The first two degrees require their own clauses because one or both predecessors are absent.
-/

/-!
Figure 8.R. The shifted rows cancel every coefficient except the constant.
-/

abbrev Series := Nat → Int
def t : Series
  | 0 => 1
  | 1 => 1
  | n+2 => t (n+1) + t n
def op (a : Series) : Series
  | 0 => a 0
  | 1 => a 1 - a 0
  | n+2 => a (n+2) - a (n+1) - a n
def delta : Series
  | 0 => 1
  | _+1 => 0

/-!
Theorem · A rational generating function

Multiplying the tiling series by 1 − x − x² gives the constant series one.

Proof. At degree zero we get t₀ = 1.

At degree one we get t₁ − t₀ = 0.

At every degree n + 2 we get t(n + 2) − t(n + 1) − t(n) = 0 by the recurrence. These coefficient equalities say that op(t) is the unit series. This is the formal meaning of T = 1/(1 − x − x²).
-/

theorem identity : op t = delta := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rw [op, t, delta]; omega

/-!
Example · Recover an individual count

How many tilings correspond to the coefficient of degree seven?

Solution. Starting at degrees zero and one with 1, 1, the next entries are 2, 3, 5, 8, 13 and 21. The generator of §8.1 also produces 21 lists at length seven. We will prove equality for every length below.
-/

theorem seven : t 7 = 21 := by decide

/-!
Exercise 8.R.1 · Reverse the calculation

Prove that any series whose product is one must equal T at every index.

Hint. Read the constant and linear coefficients before comparing the tail.
-/

/-!
Solution 8.R.1. At degree zero, a(0) = 1. At degree one, a(1) − a(0) = 0, giving a(1) = 1. At degree two the first recurrence equation is a(2) − 1 − 1 = 0, so a(2) = 2. For every n ≥ 0, the equation at n + 2 forces a(n + 2) = a(n + 1) + a(n). Apply the two induction hypotheses. This recovers every coefficient, with no truncation.
-/

theorem recover (a : Series) (h : op a = delta) :
    ∀ n, a n = t n
  | 0 => congrFun h 0
  | 1 => by
    have e := congrFun h 1
    have h0 : a 0 = 1 := congrFun h 0
    rw [op, delta] at e
    rw [t]
    omega
  | n+2 => by
    have e := congrFun h (n+2)
    rw [op, delta, recover a h n, recover a h (n+1)] at e
    rw [t]
    omega

/-!
Exercise 8.R.2 · Cut a strip

Prove T(m + n + 2) = T(m + 1)T(n + 1) + T(m)T(n).

Hint. Fix one strip length. Show both expressions follow the same recurrence in the other length.
-/

/-!
Solution 8.R.2. Cut between two pieces of lengths m + 1 and n + 1. With no crossing domino the pieces tile independently. A crossing domino leaves lengths m and n, also independent. The code certifies this split algebraically by induction on n, using the recurrence twice in the step.
-/

theorem cut (m : Nat) : ∀ n, t (m+n+2) =
    t (m+1)*t (n+1) + t m*t n
  | 0 => by simp [t]
  | 1 => by
    simp only [t]
    grind
  | n+2 => by
    have recT (k : Nat) : t (k+2) = t (k+1) + t k := rfl
    change t (m+n+2+2) = t (m+1)*t (n+1+2) + t m*t (n+2)
    rw [recT (m+n+2), cut m n, recT (n+1), recT n]
    have e : t (m+n+2+1) = t (m+1)*t (n+2) + t m*t (n+1) :=
      cut m (n+1)
    rw [e, recT n]
    grind

/-!
Check the cut at m = n = 1. A strip of length four without a crossing domino splits into two independent width-two strips, giving 2 × 2 = 4 choices. A crossing domino forces two outer squares, giving one more choice.
-/

/-!
Workshop · Matching the two counts

Write each tiling as its sequence of widths. The empty word is the unique length-zero tiling. The generator counts in the naturals. The polynomial operator subtracts in the integers.

Figure 8.Ra. The same tilings have a natural count and an integer coefficient. Read 12 as a square followed by a domino.
-/

/-!
Theorem. The generating series counts the same strips. For every index n, the integer coefficient in §8.R equals the natural count from §8.1 after conversion to integers.

Proof. Both initial values are one. At n + 2 apply induction to the two preceding coefficients. Converting a natural to an integer preserves zero and successor. By induction on the second summand this preserves addition, so the two converted terms add to the converted natural count. This is the conversion step performed by simp.
-/

theorem coefficientCount : ∀ n : Nat, t n = (MathBooks.Discrete.S8_1.count n : Int)
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [t, MathBooks.Discrete.S8_1.count, coefficientCount (n+1), coefficientCount n]
    simp

/-!
Theorem · From a formal identity to the generated list

If an integer series solves the product equation, its coefficient at every n equals the number of entries printed by the generator in §8.1, converted to an integer.

Proof. Apply recover to identify the series with t, coefficientCount to identify t with the converted count, and size to identify the count with the list length. The earlier coverage and uniqueness proofs explain why every legal tiling contributes once.
-/

theorem generatedLength (a : Series) (h : op a = delta) (n : Nat) :
    a n = ((MathBooks.Discrete.S8_1.tiles n).length : Int) := by
  rw [recover a h, coefficientCount, MathBooks.Discrete.S8_1.size]

/-!
Example · Checking degree seven against the generator

Check the count 21 without listing all the strips again.

Solution. Apply the preceding equality to the product identity for t at seven. Its left side is 21 by seven. The natural-to-integer conversion reflects equality.
-/

theorem sevenGenerated :
    (MathBooks.Discrete.S8_1.tiles 7).length = 21 := by
  have h := generatedLength t identity 7
  rw [seven] at h
  omega

/-!
Takeaway. The tiling generator, the natural count and the integer coefficients now agree at every index. A formal identity gives the exact count because the two boundary equations fix the start of the recurrence.
-/

end MathBooks.Discrete.S8_R

/-!
## 9. Relations

[Read in the PDF](books/Discrete.pdf#page=166)

Prerequisites. Use 2.1, 2.2 and the proof by cases from Chapter 1.

Keep track of which objects can follow one another. We examine what happens when two tables are joined, every walk becomes a relation, or equivalent objects are grouped together.

Ada and Bo share a project. Cy works alone and has no entry in the register. Which of the three points will the relation see?

Scope. Relations are predicates. The component comparison is an order on actual component labels for reflexive, transitive reachability.
-/

/-!
### 9.1 · How far does symmetry take us?

[Lesson in print](books/Discrete.pdf#page=166)

Scope. An isolated vertex may lack a loop even when the relation is symmetric and transitive.
-/

namespace MathBooks.Discrete.S9_1

/-!
A binary relation R on a type A assigns a proposition to each ordered pair. Write x R y when the pair belongs to R. Symmetry reverses a pair, transitivity chains two pairs, and reflexivity on A requires x R x for every x in A. The support consists of the active points, those with an outgoing arrow. Reflexivity on the support asks for loops only there.

Read Ada ↔ Bo as two arrows, with Cy isolated. Under symmetry the arrow to Bo supplies its return. Under transitivity the trip out and back supplies a loop at Ada. Try doing the same for Cy. There is no first arrow to reverse.
-/

variable {A : Type} {R : A → A → Prop}
def Active (R : A → A → Prop) (x : A) := ∃ y, R x y
def Nearby (x y : Nat) := x ≤ y + 1 ∧ y ≤ x + 1

/-!
Lemma · Reflexivity on the active part

If R is symmetric and transitive, then x is active exactly when x R x.

Proof. Take an outgoing pair x R y. Symmetry gives y R x. Transitivity now joins these two pairs at y and returns x R x. Conversely, a diagonal pair supplies its own witness of activity. The reverse implication uses neither hypothesis.
-/

theorem onSupport (hs : ∀ a b, R a b → R b a)
    (ht : ∀ a b c, R a b → R b c → R a c) (x : A) :
    Active R x ↔ R x x := by
  constructor
  · rintro ⟨y, h⟩
    exact ht x y x h (hs x y h)
  · exact fun h => ⟨x, h⟩

/-!
Theorem · The precise missing hypothesis

For symmetric transitive R, reflexivity on the whole carrier is equivalent to every point having an outgoing arrow.

Proof. Apply the pointwise equivalence at each x. If a loop exists use x itself as the neighbor. In the other direction the outgoing arrow and its reverse form the required loop.
-/

theorem fullSupport (hs : ∀ a b, R a b → R b a)
    (ht : ∀ a b c, R a b → R b c → R a c) :
    (∀ x, R x x) ↔ ∀ x, Active R x :=
  ⟨fun h x => (onSupport hs ht x).mpr (h x),
   fun h x => (onSupport hs ht x).mp (h x)⟩

/-!
Example · Neighbors on a line

Declare two natural numbers related when their distance is at most one. Show symmetry.

Solution. There are two inequalities because either endpoint could be larger. Reversing the pair interchanges these inequalities. Swap the two pieces of the given conjunction.
-/

theorem flipNearby (x y : Nat) (h : Nearby x y) : Nearby y x :=
  ⟨h.2, h.1⟩

/-!
Exercise 9.1.1 · A broken chain

Find a three-term chain showing that Nearby fails transitivity.

Hint. Try three consecutive integers. Compare the distance of the two endpoints.
-/

/-!
Solution 9.1.1. The short arrows 0 → 1 and 1 → 2 exist. The missing long arrow 0 → 2 would require 2 ≤ 0 + 1. Reversing either short arrow cannot repair that inequality.
-/

theorem broken : Nearby 0 1 ∧ Nearby 1 2 ∧ ¬ Nearby 0 2 := by
  unfold Nearby
  decide

/-!
Exercise 9.1.2 · A missing diagonal

On natural numbers take R a b to mean a = 1 and b = 1. Prove symmetry and transitivity, and exhibit the missing diagonal at zero.

Hint. A pair in this relation forces both coordinates to be one. Test the diagonal at zero.
-/

/-!
Solution 9.1.2. Exchanging the equalities proves symmetry. For a chain from a to c, retain the first equality of its first pair and the second equality of its last pair. A pair starting at zero would force 0 = 1.
-/

theorem isolated :
    let S := fun a b : Nat => a = 1 ∧ b = 1
    (∀ a b, S a b → S b a) ∧
    (∀ a b c, S a b → S b c → S a c) ∧ ¬ S 0 0 := by
  exact ⟨fun _ _ h => ⟨h.2, h.1⟩,
    fun _ _ _ h k => ⟨h.1, k.2⟩, fun h => Nat.zero_ne_one h.1⟩

/-!
Figure 9.1a. The restriction deletes the zero row and column. The only remaining entry is a loop.

Here the displayed matrix shows the restriction of S to 0 and 1. Every other natural number has the same empty row as 0. For all x we have (∃ y, S x y) ↔ S x x. At 0 the hypothesis ∃ y, S 0 y fails even though both closure laws hold.

Takeaway. When a proof starts by choosing a neighbor, locate the hypothesis that supplies it. Omitting that one witness turns the valid support theorem into a false global assertion.
-/

end MathBooks.Discrete.S9_1

/-!
### 9.2 · Projecting and rejoining a table

[Lesson in print](books/Discrete.pdf#page=169)

Scope. Rejoining projections can introduce combinations absent from the original table.
-/

namespace MathBooks.Discrete.S9_2

/-!
A table with n columns is an n-ary relation. Take three columns for a student, a course and a room. In the projection SC, a student and course survive if some room completes the row. The projection CR hides the student instead. Their natural join recombines entries agreeing on the course. A course determines its room if any two rows sharing that course also share their room. That dependency can make this decomposition lossless.

The row (Ada, Logic, 1) projects to (Ada, ⟨Logic⟩) and (⟨Logic⟩, 1). The angle brackets mark the shared key. Now add (Ben, Logic, 2). Which two rows violate the dependency? The two just listed agree on Logic but have different rooms. Rejoining can borrow Ben’s room for Ada.
-/

/-!
Figure 9.2. A join on the course alone invents the last two rows.
-/

variable {A B C : Type}
def Joined (T : A → B → C → Prop) (a : A) (b : B) (c : C) :=
  (∃ z, T a b z) ∧ (∃ x, T x b c)
def Lab (a _b c : Bool) := a = c

/-!
Theorem · Lossless join under a dependency

Suppose the middle column of T determines the last. Then each proposed triple is in the join exactly when it is in T.

Proof. Retaining rows. Each actual row (a,b,c) witnesses both projections by taking the missing entries c and a. No dependency is needed.

Excluding invented rows. From the projections recover witnesses (a,b,z) and (x,b,c). The dependency on b gives z = c. Substitute in the first row. This is the only use of the dependency.
-/

theorem lossless (T : A → B → C → Prop)
    (fd : ∀ a x b z c, T a b z → T x b c → z = c)
    (a : A) (b : B) (c : C) : Joined T a b c ↔ T a b c := by
  constructor
  · rintro ⟨⟨z, h⟩, ⟨x, k⟩⟩
    exact fd a x b z c h k ▸ h
  · exact fun h => ⟨⟨c, h⟩, ⟨a, h⟩⟩

/-!
Example · One student per room label

Let Lab require only that the student and room bits agree. Does the join contain (false,true,true)?

Solution. Use the original rows (false,true,false) and (true,true,true). Their shared middle bit is true. The crossed row (false,true,true) uses the first row’s student and the second row’s room.
-/

theorem inJoin : Joined Lab false true true :=
  ⟨⟨false, rfl⟩, ⟨true, rfl⟩⟩

/-!
Example · Which dependency failed?

Show that two Lab rows agree on the course while disagreeing on both student and room.

Solution. Keep the middle bit true in both rows. Choose the other two bits false in one row and true in the other. Both rows belong to Lab, but neither the student nor the room is determined by the course.
-/

theorem failedDependency :
    ∃ a x b z c, Lab a b z ∧ Lab x b c ∧ a ≠ x ∧ z ≠ c :=
  ⟨false, true, true, false, true, rfl, rfl, by decide, by decide⟩

/-!
Exercise 9.2.1 · Detecting a fabricated row

Prove that the proposed row in the example fails the original table predicate.

Hint. Compare the first and last coordinates required by the original relation.
-/

/-!
Solution 9.2.1. Lab ignores the course bit. Comparing the student and room would require equality of the two distinct Boolean constructors. This refutes the row even though its projections exist.
-/

theorem fabricated : ¬ Lab false true true := by
  unfold Lab
  decide

/-!
Exercise 9.2.2 · Changing the determining column

Prove lossless reconstruction when the middle column determines the first instead of the last.

Hint. Keep the two middle entries fixed and use their common value to identify the first coordinates.
-/

/-!
Solution 9.2.2. Use the very same pair of supporting rows. The new dependency identifies a with x. Start with the second row, which already carries the desired last coordinate, and replace x by a.
-/

theorem otherKey (T : A → B → C → Prop)
    (fd : ∀ a x b z c, T a b z → T x b c → a = x)
    (a : A) (b : B) (c : C) : Joined T a b c ↔ T a b c := by
  constructor
  · rintro ⟨⟨z, h⟩, ⟨x, k⟩⟩
    rw [fd a x b z c h k]
    exact k
  · exact fun h => ⟨⟨c, h⟩, ⟨a, h⟩⟩

/-!
The alternative key lets us keep the second supporting row. When the room depends on the course we instead keep the first. Each proof uses only the dependency stated for it.

Takeaway. This model treats a relation as a set of rows. A database that retains duplicate rows can also change multiplicities during a join. The proofs concern membership alone.
-/

end MathBooks.Discrete.S9_2

/-!
### 9.3 · Matrices of possible moves

[Lesson in print](books/Discrete.pdf#page=171)

Scope. Boolean products record the existence of an intermediate point, regardless of its count.
-/

namespace MathBooks.Discrete.S9_3

/-!
Rows give starts and columns give destinations. The left factor acts first. If R moves from x to y and S from y to z, then y witnesses Then R S x z. Reverse the route. From z use Rev S to reach y and Rev R to return to x. The witness y has stayed in place even though the factors exchanged places.

On a finite set the entry is the disjunction, over possible y, of the conjunction R x y ∧ S y z. An existential quantifier expresses the same test even when there are infinitely many candidate states.
-/

variable {A : Type}
def Then (R S : A → A → Prop) (x z : A) := ∃ y, R x y ∧ S y z
def Rev (R : A → A → Prop) (x y : A) := R y x
def Tick (x y : Nat) := y = x + 1

/-!
Theorem · Transpose reverses the order of multiplication

Form the composite that takes an R step followed by an S step. Its transpose agrees at every entry with a transposed S step followed by a transposed R step.

Proof. A reversed composite gives some y with R z y and S y x. Keep y, read the second fact as a reversed S step, and read the first as a reversed R step. Swapping the two facts back proves the converse.
-/

theorem transpose (R S : A → A → Prop) (x z : A) :
    Rev (Then R S) x z ↔ Then (Rev S) (Rev R) x z := by
  constructor <;> rintro ⟨y, h, k⟩ <;> exact ⟨y, k, h⟩

/-!
Example · An entry of a square

Tick advances a counter by one. Show that the row 6, column 8 entry of its Boolean square is true.

Solution. Choose the intermediate index 7. Both equalities reduce directly to equality of numerals. Other entries in the row need no inspection.
-/

theorem twoTicks : Then Tick Tick 6 8 := ⟨7, rfl, rfl⟩

/-!
Exercise 9.3.1 · Recovering the entire square

Determine exactly which entries of the square of Tick are true.

Hint. What state follows x after one tick, and which state follows that one?
-/

/-!
Solution 9.3.1. Both steps force their endpoints. Substitute y = x + 1 into z = y + 1 to get z = x + 2. In reverse, when that equality holds, use x + 1 as the middle state.
-/

theorem square (x z : Nat) : Then Tick Tick x z ↔ z = x + 2 := by
  unfold Then Tick
  constructor
  · rintro ⟨y, rfl, rfl⟩
    rfl
  · exact fun h => ⟨x + 1, rfl, h⟩

/-!
Exercise 9.3.2 · Regrouping three factors

Show that the two parenthesizations of three successive relations agree entry by entry.

Hint. Draw the three arrows in order. Change the grouping of the two internal witnesses.
-/

/-!
Solution 9.3.2. Trace x → u → v → z. Group the first two arrows and the outer witness is v, the inner one u. Group the last two and the outer witness becomes u, the inner one v. Retain the same three edge proofs in both directions.
-/

theorem regroup (R S T : A → A → Prop) (x z : A) :
    Then (Then R S) T x z ↔ Then R (Then S T) x z := by
  constructor
  · rintro ⟨v, ⟨u, h, k⟩, l⟩
    exact ⟨u, h, v, k, l⟩
  · rintro ⟨u, h, v, k, l⟩
    exact ⟨v, ⟨u, h, k⟩, l⟩

/-!
For a two-state relation allowing every move, the (0,1) entry of its square is (1 ∧ 1) ∨ (1 ∧ 1) = 1 in Boolean arithmetic. The ordinary sum 1·1 + 1·1 = 2 counts its two witnesses, 0 and 1.

Takeaway. Fix the row convention before composing relations. With the convention here, the factor on the left acts first. A column-vector convention can reverse the order seen on paper.
-/

end MathBooks.Discrete.S9_3

/-!
### 9.4 · Closing a relation under walks

[Lesson in print](books/Discrete.pdf#page=173)

Scope. The zero-step walk supplies reflexivity without assuming any edge.
-/

namespace MathBooks.Discrete.S9_4

/-!
Suppose R records direct transfers between stations. We want a second relation that permits any finite sequence of transfers, including a trip of length zero. Build a witness by either staying put or appending one R step to an existing trip. Lean generates an induction principle from these two constructors. To recognize the resulting relation as the reflexive transitive closure, check that it contains R, has both properties, and fits inside any competitor.

The constructors exhaust finite trips. An empty trip uses stay. From any nonempty list of consecutive edges remove its last edge, build the shorter trip and put the edge back with extend. Section 10.4 will instead expose the first edge.
-/

variable {A : Type} {R : A → A → Prop} {x y z : A}
inductive Trip (R : A → A → Prop) : A → A → Prop
  | stay (a) : Trip R a a
  | extend {a b c} : Trip R a b → R b c → Trip R a c

/-!
Lemma · Least possible enlargement

Every reflexive, transitive relation S containing R contains each Trip R pair.

Proof. Induct on the trip. A stay belongs to S by reflexivity. For an extension, the shorter trip belongs to S by induction, and the final edge belongs to S by containment. Chain these two S facts using transitivity.
-/

theorem least (S : A → A → Prop) (reflS : ∀ a, S a a)
    (chain : ∀ a b c, S a b → S b c → S a c)
    (inc : ∀ a b, R a b → S a b) (p : Trip R x y) : S x y := by
  induction p with
  | stay => exact reflS _
  | extend _ edge ih => exact chain _ _ _ ih (inc _ _ edge)

/-!
Example · A single transfer

Embed any direct edge into the closure.

Solution. A stay at the source gives a trip whose end is the source. It can therefore be extended by the specified edge. This also handles a direct loop.
-/

theorem direct (h : R x y) : Trip R x y :=
  .extend (.stay x) h

/-!
Exercise 9.4.1 · Concatenating two trips

Prove transitivity of Trip R.

Hint. Which trip contains the last edge of the concatenation? Remove it from the second trip and keep the first trip available.
-/

/-!
Solution 9.4.1. Fix p from A through B to C and let q go from C to D in one step. Removing the last edge of q leaves a stay at C. Concatenation with that stay gives p, to which we reattach C → D. In general induct on q. In the step case the induction hypothesis supplies the shorter concatenation for any compatible p. The generalization of the starting point permits this choice.
-/

theorem appendTrip (p : Trip R x y) (q : Trip R y z) :
    Trip R x z := by
  induction q generalizing x with
  | stay => exact p
  | extend _ edge ih => exact .extend (ih p) edge

/-!
Exercise 9.4.2 · A barrier to travel

Suppose there is a direct transfer from a to b exactly when a < b. Show that no trip travels from a larger station to a smaller one.

Hint. Allow equality for the trip that takes no step.
-/

/-!
Solution 9.4.2. Use the non-strict order as S. It contains every strictly increasing transfer and allows a stay. The least-enlargement theorem forces the start to be at most the end, contradicting the proposed strict drop.
-/

theorem noDrop {m n : Nat} (h : n < m) :
    ¬ Trip (fun a b : Nat => a < b) m n := by
  intro p
  exact Nat.not_le.mpr h (least (· ≤ ·) Nat.le_refl
    (fun _ _ _ => Nat.le_trans) (fun _ _ => Nat.le_of_lt) p)

/-!
What makes a closure least? Stationary trips give reflexivity, and a single extension includes each original edge. Concatenation supplies transitivity. Finally, induction shows every competing reflexive transitive relation containing the original edges contains all these trips. These four facts together characterize the closure.

Takeaway. Assign ranks 0, 1, 1 to stops A, B, C, with only A → B permitted. The rank rules out B → A. Equal ranks at B and C do not exhibit a trip between them. A monotone quantity provides a necessary condition for reachability.
-/

/-!
Theorem. A monotone rank along a trip. If a natural-valued rank never decreases on any permitted edge, no trip can end at a strictly smaller rank.

Proof. Compare two stations by their ranks. This comparison is reflexive and transitive because the natural order has both properties. The hypothesis gives containment of every direct edge. Apply the least-enlargement lemma to the resulting comparison.
-/

theorem rankBarrier (r : A → Nat)
    (step : ∀ a b, R a b → r a ≤ r b) (p : Trip R x y) :
    r x ≤ r y :=
  least (fun a b => r a ≤ r b) (fun _ => Nat.le_refl _)
    (fun _ _ _ => Nat.le_trans) step p

/-!
Theorem · A timetable with missing connections

Suppose a timetable R on natural-number stations only permits transfers to strictly higher numbers. No trip can end below its starting point.

Proof. Use the station number itself as the rank. Every permitted transfer increases it strictly and therefore preserves its non-strict order. By the rank lemma every trip preserves that order, contradicting a strict drop. The result also covers timetables missing some or all uphill transfers.
-/

theorem uphill {R : Nat → Nat → Prop} (inc : ∀ a b, R a b → a < b)
    {m n : Nat} (h : n < m) : ¬ Trip R m n := by
  intro p
  exact Nat.not_le.mpr h (rankBarrier (fun i => i)
    (fun a b e => Nat.le_of_lt (inc a b e)) p)

/-!
Example · Equal ranks need not connect two stops

Allow only the edge from 0 to 1. Give every station after 0 rank one. Ranks never fall, yet 1 and 2 have equal rank and there is no trip from 1 to 2.

Solution. The sole edge increases the rank. To rule out the desired trip, use a second comparison. If a trip starts at 1 then it ends at 1, because no edge leaves that stop. This comparison is reflexive, transitive and includes the sole edge.
-/

theorem levelGap :
    let E := fun x y : Nat => x = 0 ∧ y = 1
    let r := fun x : Nat => min x 1
    (∀ x y, E x y → r x ≤ r y) ∧ r 1 = r 2 ∧ ¬ Trip E 1 2 := by
  refine ⟨?_, rfl, ?_⟩
  · rintro x y ⟨rfl, rfl⟩
    decide
  · intro h
    have hf := least (fun i j : Nat => i = 1 → j = 1)
      (fun i a => a) (fun _ _ _ f g a => g (f a))
      (fun i j e _ => e.2) h
    exact (by decide : (2 : Nat) ≠ 1) (hf rfl)

end MathBooks.Discrete.S9_4

/-!
### 9.5 · Classifying by a shared label

[Lesson in print](books/Discrete.pdf#page=177)

Scope. A shared member forces equivalence classes to coincide. Arbitrary subsets can overlap.
-/

namespace MathBooks.Discrete.S9_5

/-!
An equivalence relation is reflexive, symmetric and transitive. Its class at x consists of all elements related to x. A familiar construction takes a labeling function f and relates two elements whenever their labels coincide. Equality supplies all three laws. To see the geometry of the classes, try drawing two that overlap in just one member. The equivalence laws force the overlap to spread through both classes.

Suppose z belongs both to the class of x and to the class of y. If the classes come from a label function, f(x) = f(z) = f(y). Try x = 5, z = 17 and y = 29 on a twelve-hour clock. For an arbitrary equivalence relation we need a similar argument without referring to a label function.
-/

variable {A B : Type} {R : A → A → Prop}
def Same (f : A → B) (x y : A) := f x = f y
def ClassOf (R : A → A → Prop) (x z : A) := R x z

/-!
Figure 9.5d. The classes of x and y both contain z. Their labels coincide, so they are one class.

Theorem · Overlapping classes coincide

For an equivalence relation R, two classes share a member exactly when they have the same members.

Proof. First connect the representatives. Call the shared point w. From x R w and y R w obtain x R y by reversing the second pair and chaining. Next transport membership. For every z, chain y R x with x R z for one implication, and x R y with y R z for the other. In the converse direction choose w = x. Reflexivity supplies the first membership and the assumed pointwise equivalence supplies the second.
-/

theorem overlap (hr : ∀ a, R a a) (hs : ∀ a b, R a b → R b a)
    (ht : ∀ a b c, R a b → R b c → R a c) (x y : A) :
    (∃ w, R x w ∧ R y w) ↔
      (∀ z, ClassOf R x z ↔ ClassOf R y z) := by
  constructor
  · rintro ⟨w, h, k⟩ z
    have e := ht x w y h (hs y w k)
    exact ⟨ht y x z (hs x y e), ht x y z e⟩
  · exact fun h => ⟨x, hr x, (h x).mp (hr x)⟩

/-!
Lemma · Equality of the class predicates

Two classes of an equivalence relation that share a member are equal as predicates.

Proof. The overlap theorem gives a logical equivalence at every argument. Propositional extensionality turns each equivalence into equality of propositions. Function extensionality then identifies the two predicates.
-/

theorem sameClass (hr : ∀ a, R a a) (hs : ∀ a b, R a b → R b a)
    (ht : ∀ a b c, R a b → R b c → R a c) (x y : A)
    (h : ∃ w, R x w ∧ R y w) : ClassOf R x = ClassOf R y := by
  funext z
  exact propext ((overlap hr hs ht x y).mp h z)

/-!
Example · Labels on a clock

With hours labeled by their remainders modulo 12, place 29 and 5 in a common class.

Solution. Both labels reduce to 5. In particular, 29 consists of two complete twelve-hour cycles and a further five hours.
-/

theorem clock : Same (fun n : Nat => n % 12) 29 5 := rfl

/-!
Exercise 9.5.1 · Checking the three laws

Show that equality of labels defines an equivalence relation for every function f.

Hint. Use reflexivity, symmetry and transitivity of equality on the labels.
-/

/-!
Solution 9.5.1. At each point its label equals itself. Reverse an equality to obtain symmetry. If two successive equalities share the middle label, compose them to obtain transitivity.
-/

theorem laws (f : A → B) :
    (∀ x, Same f x x) ∧ (∀ x y, Same f x y → Same f y x) ∧
    (∀ x y z, Same f x y → Same f y z → Same f x z) :=
  ⟨fun _ => rfl, fun _ _ h => Eq.symm h,
   fun _ _ _ h k => Eq.trans h k⟩

/-!
Exercise 9.5.2 · Forgetting information

Prove that replacing f by g after f preserves every pair already classified together.

Hint. Apply the second function to the equality of the first labels.
-/

/-!
Solution 9.5.2. If x and y have equal f-labels, applying the same function g to those labels gives equal outputs. Lean calls this operation congrArg. A constant g illustrates why a reverse implication would require more.
-/

theorem coarsen {C : Type} (f : A → B) (g : B → C)
    (x y : A) (h : Same f x y) : Same (g ∘ f) x y :=
  congrArg g h

/-!
Example · A clock loses information

Label hours by their remainder modulo twelve. Are 1 and 3 distinguishable after we retain only the parity of the label?

Solution. The original labels are 1 and 3. Both reduce to 1 modulo two.
-/

theorem mergedHours :
    let f := fun n : Nat => n % 12
    ¬ Same f 1 3 ∧ Same ((fun n => n % 2) ∘ f) 1 3 :=
  ⟨by unfold Same; decide, rfl⟩

/-!
Lemma · Recovering the old label

Suppose g takes distinct values on distinct labels in the image of f. Matching after relabeling then implies matching before it.

Proof. Apply the assumed implication directly at the original pair. The restriction to the image means that values of g at unused labels play no role.
-/

theorem recoverLabel {C : Type} (f : A → B) (g : B → C)
    (inj : ∀ u v, (∃ a, f a = u) → (∃ a, f a = v) → g u = g v → u = v)
    (x y : A)
    (h : Same (g ∘ f) x y) : Same f x y :=
  inj _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ h

/-!
Which way can we read the implication? Equal clock labels remain equal after keeping only parity. Distinct labels may merge. If the second map is injective on the labels attained, however, equality of its outputs forces equality of those labels.

Takeaway. The overlap argument gives the disjointness part of a partition. Reflexivity gives coverage, since each element belongs to its own class. Unused labels contribute no classes.
-/

end MathBooks.Discrete.S9_5

/-!
### 9.6 · Ordering resource requests

[Lesson in print](books/Discrete.pdf#page=180)

Scope. The join must accommodate either request individually and be below every upper bound.
-/

namespace MathBooks.Discrete.S9_6

/-!
A partial order is reflexive, antisymmetric and transitive. Antisymmetry says that comparisons in both directions force equality. To order requests for processors and memory, compare the two coordinates separately. A common upper bound is a machine large enough for either request considered alone. A least upper bound, or join, must also fit within every other such machine. It can combine the largest requirements from different requests.

Read the grid in Figure 9.6d with cores along the horizontal axis and memory up the vertical axis. A lexicographic comparison puts (2,9) before (6,4) by looking first at cores. It ignores the higher memory demand. In the coordinate order neither request fits the other. Repeat the test on jobs A and B in the table.
-/

/-!
Figure 9.6. A machine that can run either job individually takes the larger entry in each column.
-/

abbrev Request := Nat × Nat
def Fits (x y : Request) := x.1 ≤ y.1 ∧ x.2 ≤ y.2
def Join (x y : Request) : Request := (max x.1 y.1, max x.2 y.2)

/-!
Theorem · Coordinatewise comparison is a partial order

Verify the three partial-order laws for Fits.

Proof. Reflexivity holds coordinate by coordinate. Opposing comparisons give both inequalities for each coordinate, so both coordinates are equal. Equality of pairs follows. For transitivity chain the first-coordinate bounds and then the second-coordinate bounds.
-/

theorem orderLaws :
    (∀ x, Fits x x) ∧
    (∀ x y, Fits x y → Fits y x → x = y) ∧
    (∀ x y z, Fits x y → Fits y z → Fits x z) := by
  refine ⟨fun x => ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_, ?_⟩
  · intro x y h k
    exact Prod.ext (Nat.le_antisymm h.1 k.1) (Nat.le_antisymm h.2 k.2)
  · intro x y z h k
    exact ⟨Nat.le_trans h.1 k.1, Nat.le_trans h.2 k.2⟩

/-!
Figure 9.6d. Coordinatewise order. The highlighted corner is the least common upper bound.

Example · Incomparable jobs

Compare (6,4) and (2,9). Compute their join.

Solution. The first job needs more processors and the second more memory. The common upper bounds fill the region with at least six cores and at least nine memory units. The lower corner (6,9) is the join. The point (7,10) lies in the region too. It cannot be least because it fails to fit (6,9).
-/

theorem jobs : ¬ Fits (6,4) (2,9) ∧ ¬ Fits (2,9) (6,4) ∧
    Join (6,4) (2,9) = (6,9) := by
  unfold Fits Join
  decide

/-!
Exercise 9.6.1 · Testing a proposed machine

Show that the join fits a machine exactly when both requests fit it.

Hint. Test each coordinate of the proposed machine against both maxima.
-/

/-!
Solution 9.6.1. For each coordinate, a maximum is at most the capacity if and only if both arguments are. Regroup the resulting four inequalities by request. The proof uses arithmetic on natural numbers.
-/

theorem test (x y m : Request) :
    Fits (Join x y) m ↔ Fits x m ∧ Fits y m := by
  unfold Fits Join
  dsimp
  omega

/-!
Exercise 9.6.2 · A least upper bound

Prove that Join really is a common upper bound and lies below every common upper bound.

Hint. Try the machine given by the join itself, then allow an arbitrary common upper bound.
-/

/-!
Solution 9.6.2. Upper bound. Put J = Join x y. Use J ≤ J in the preceding test to obtain x ≤ J and y ≤ J. Leastness. For any m, start with x ≤ m and y ≤ m. The reverse direction of the test gives J ≤ m. Here each comparison means Fits.
-/

theorem isLeast (x y : Request) :
    (Fits x (Join x y) ∧ Fits y (Join x y)) ∧
    (∀ m, Fits x m → Fits y m → Fits (Join x y) m) :=
  ⟨(test x y _).mp (orderLaws.1 _),
    fun m h k => (test x y m).mpr ⟨h, k⟩⟩

/-!
Separate or simultaneous use? A machine with six processors and nine gigabytes can handle either job separately. Running both jobs at once with exclusive resources demands eight processors and thirteen gigabytes. The join solves the separate-use problem because each coordinate must dominate both individual requirements.

Takeaway. Specify the resource policy first. The same two requests suggest different operations depending on whether the jobs share a time slot.
-/

end MathBooks.Discrete.S9_6

/-!
### 9.R · From round trips to an order

[Lesson in print](books/Discrete.pdf#page=182)

Scope. Both representatives may change. Transport a route at each endpoint.
-/

namespace MathBooks.Discrete.S9_R

/-!
Imagine a road map with one-way streets. Write R x y for reachability, including zero moves. The only facts we need are reflexivity and transitivity, proved for walks in Section 9.4. Define two locations to be in the same component when each reaches the other. The goal is to compare entire components by testing representatives. We must first prove that changing those representatives cannot change the comparison.

Figure 9.Rd. Changing both representatives inserts a trip at each end. The two pictures illustrate separate examples.

On the left read A ↔ B → C. There is no return from C. A ticket lists precisely the stops that can be visited with a return trip, so A and B have the same ticket despite being distinct. Their ticket excludes C. A one-way path from B to C cannot justify replacing B by C at the start of a route.
-/

variable {A : Type} {R : A → A → Prop}
def Together (R : A → A → Prop) (x y : A) := R x y ∧ R y x
def Ticket (R : A → A → Prop) (x : A) := Together R x

/-!
Theorem · Changing both representatives

If x and u are together and y and v are together, then x reaches y exactly when u reaches v.

Proof. Mark x and u in one component and y and v in a second. Start at u, take the connection u → x, use x → y, then use y → v. In reverse, change representatives by following x → u → v → y. Each route needs an outward connection at one end and a return connection at the other.
-/

theorem stable (t : ∀ a b c, R a b → R b c → R a c)
    {x u y v : A} (h : Together R x u) (k : Together R y v) :
    R x y ↔ R u v :=
  ⟨fun e => t u y v (t u x y h.2 e) k.1,
   fun e => t x v y (t x u v h.1 e) k.2⟩

/-!
Example · Two floors of a building

Number rooms from zero, ten per floor. If travel can stay level or move up, compare rooms 16 and 19 and test whether room 20 can reach room 16.

Solution. The floors are 1, 1 and 2. The first pair can travel both ways. A trip back from room 20 would require 2 ≤ 1.
-/

theorem floors :
    let F := fun a b : Nat => a / 10 ≤ b / 10
    Together F 16 19 ∧ ¬ F 20 16 := by
  unfold Together
  decide

/-!
Exercise 9.R.1 · Chaining mutual trips

Show that being together is transitive whenever reachability is transitive.

Hint. Compose the outward trips in order and the return trips in reverse order.
-/

/-!
Solution 9.R.1. Follow the two forward routes in the given order. On the way back, begin with the return part of the second pair and end with the return part of the first.
-/

theorem link (t : ∀ a b c, R a b → R b c → R a c)
    {x y z : A} (h : Together R x y) (k : Together R y z) :
    Together R x z :=
  ⟨t x y z h.1 k.1, t z y x k.2 h.2⟩

/-!
Exercise 9.R.2 · Antisymmetry on component labels

Let the ticket of x be its entire membership predicate. Prove that mutual reachability forces equality of tickets.

Hint. Evaluate the two membership predicates on an arbitrary third vertex.
-/

/-!
Solution 9.R.2. To prove equality of functions, compare them at an arbitrary z. To prove equality of propositions, give both implications. Travel between x and y in the required direction, then chain with the given mutual trip to z. This proves antisymmetry when locations are identified by their tickets.
-/

theorem equalTickets (t : ∀ a b c, R a b → R b c → R a c)
    {x y : A} (h : R x y) (k : R y x) :
    Ticket R x = Ticket R y := by
  funext z
  exact propext ⟨link t ⟨k, h⟩, link t ⟨h, k⟩⟩

/-!
Takeaway. A ticket remembers the full set of possible round-trip companions. At each vertex x its owner belongs to the set by reflexivity. Consequently the constantly false predicate cannot be anyone’s ticket.
-/

/-!
Workshop · The order on components

For actual vertices the question was whether R x y survives a change of both representatives. Now let U and V be ticket predicates. Say U comes before V if some x carrying U reaches some y carrying V. Would every choice give the same answer?
-/

def before (R : A → A → Prop) (U V : A → Prop) :=
  ∃ x y, U = Ticket R x ∧ V = Ticket R y ∧ R x y

/-!
Lemma. Equal component labels imply mutual reachability when reachability is reflexive.

Proof. Evaluate the equality at the second representative. That vertex belongs to its own component, so it belongs to the first component as well.
-/

theorem fromTicket (r : ∀ a, R a a) {x y : A}
    (h : Ticket R x = Ticket R y) : Together R x y := by
  have e : Ticket R y y := ⟨r y, r y⟩
  rw [← h] at e
  exact e

/-!
Theorem. Comparison of two labels agrees with reachability between any two chosen representatives.

Proof. Unpack any witnesses a,b in the definition of before. Equality of tickets gives mutual connections to x,y respectively. Use stability to transfer R a b to R x y. Conversely, the vertices x,y themselves witness before as soon as R x y is known.
-/

theorem onLabels (r : ∀ a, R a a) (t : ∀ a b c, R a b → R b c → R a c)
    (x y : A) : before R (Ticket R x) (Ticket R y) ↔ R x y := by
  constructor
  · rintro ⟨a,b,h,k,e⟩
    exact (stable t (fromTicket r h) (fromTicket r k)).mpr e
  · exact fun h => ⟨x,y,rfl,rfl,h⟩

/-!
Example · A predicate outside the order

For reflexive R the empty predicate cannot equal any ticket.

Solution. Evaluate a proposed equality at its owner x. Staying put supplies the two components of membership in that ticket, whereas the empty predicate would give False.
-/

theorem noEmptyTicket (r : ∀ a, R a a) (x : A) :
    Ticket R x ≠ (fun _ => False) := by
  intro h
  have atOwner : Ticket R x x := ⟨r x, r x⟩
  rw [h] at atOwner
  exact atOwner

/-!
Return to A ↔ B → C. There are two tickets, U for A and B, and V for C alone. The edge B → C witnesses that U comes before V. Conversely, given this comparison, onLabels yields A → C for the chosen representatives A and C. That route is realized by passing through B.

Reflexivity of before needs a representative to witness the comparison. For a realized label we already have its owner. For an arbitrary predicate such as the empty one, no witness may exist.
-/

/-!
Theorem. The component comparison is reflexive, transitive and antisymmetric on all component labels.

Proof. Translate each comparison back to reachability. A zero-step trip gives reflexivity and concatenation gives transitivity. For antisymmetry the two trips show the representatives are together, so their labels are equal.
-/

theorem componentOrder (r : ∀ a, R a a)
    (t : ∀ a b c, R a b → R b c → R a c) (x y z : A) :
    before R (Ticket R x) (Ticket R x) ∧
    (before R (Ticket R x) (Ticket R y) →
     before R (Ticket R y) (Ticket R z) →
     before R (Ticket R x) (Ticket R z)) ∧
    (before R (Ticket R x) (Ticket R y) →
     before R (Ticket R y) (Ticket R x) → Ticket R x = Ticket R y) := by
  simp only [onLabels r t]
  exact ⟨r x, t x y z, equalTickets t⟩

/-!
Theorem. Tickets classify components. For reflexive and transitive reachability, two tickets are equal if and only if their owners can reach each other.

Proof. Evaluate the equality of predicates at the second owner. Reflexivity puts that owner in the second ticket, so the owner also belongs to the first ticket. Conversely, mutual travel gives equality by the preceding argument.
-/

theorem ticketCriterion (r : ∀ a, R a a)
    (t : ∀ a b c, R a b → R b c → R a c) (x y : A) :
    Ticket R x = Ticket R y ↔ Together R x y := by
  constructor
  · intro h
    change Ticket R x y
    rw [h]
    exact ⟨r y, r y⟩
  · intro h
    exact equalTickets t h.1 h.2

end MathBooks.Discrete.S9_R

/-!
## 10. Graphs

[Read in the PDF](books/Discrete.pdf#page=187)

Prerequisites. Start with relations and walks from Chapter 9. Use 6.1 for endpoint counts.

A graph can preserve a direction, forget it, or carry extra information such as a travel cost. We learn to certify a route, rule one out, and place a lower bound on its cost.

In the road map d is a proposed lower bound on cost from 0. Which route proves that seven units suffice? Which inequalities rule out every cheaper route? Keep the two tasks separate until Section 10.6. A different certificate, a closed set in Section 10.4, can rule out any route at all.

Scope. Planarity calculations assume the stated counting moves. The Euler and Hamilton example is a particular directed graph.
-/

/-!
### 10.1 · Turning reports into edges

[Lesson in print](books/Discrete.pdf#page=188)

Scope. Opposite directions are different reports until the model explicitly forgets orientation.
-/

namespace MathBooks.Discrete.S10_1

/-!
A graph records vertices and edges. A directed edge remembers its source and target. A simple undirected graph has no loops and records adjacency symmetrically, with at most one edge per unordered pair. Suppose monitoring stations report which neighbors they can hear. A report can be one-sided, a station may hear itself, and duplicate reports carry no extra information. Build the smallest simple graph that preserves every report between distinct stations.

Figure 10.1a. The inequality discards loops. The disjunction forgets orientation.
-/

variable {V : Type}
def Near (D : V → V → Prop) (x y : V) :=
  x ≠ y ∧ (D x y ∨ D y x)
def Simple (E : V → V → Prop) :=
  (∀ x, ¬ E x x) ∧ (∀ x y, E x y → E y x)
def Hears (x y : Nat) := x ≤ y ∧ y ≤ x + 1

/-!
Theorem · Forgetting direction and removing loops

Near D is simple for every directed report relation D.

Proof. A loop would require x ≠ x, which fails by reflexivity. For symmetry, reverse the inequality of the endpoints and swap the alternatives in the report. The resulting evidence has exactly the type required at the opposite orientation.
-/

theorem simpleNear (D : V → V → Prop) : Simple (Near D) := by
  constructor
  · exact fun _ h => h.1 rfl
  · exact fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩

/-!
Example · One-way hearing

Station x hears itself and its successor. Verify that 8 fails to hear 7 directly but is adjacent to 7.

Solution. The inequality 8 ≤ 7 fails. For the reverse report, 7 ≤ 8 and 8 ≤ 7 + 1 both hold. The endpoints are distinct, so the report gives an undirected edge.
-/

theorem reversed : ¬ Hears 8 7 ∧ Near Hears 8 7 := by
  unfold Near Hears
  decide

/-!
Exercise 10.1.1 · Which reports survive?

Prove that a report from x to y survives in Near D exactly when the endpoints are distinct.

Hint. Which clause of the definition still needs checking when the report is given?
-/

/-!
Solution 10.1.1. The new relation includes distinctness explicitly. Conversely, combine distinctness with the original forward report, selecting the first branch of the disjunction.
-/

theorem survives {D : V → V → Prop} {x y : V} (h : D x y) :
    Near D x y ↔ x ≠ y :=
  ⟨fun p => p.1, fun p => ⟨p, .inl h⟩⟩

/-!
Exercise 10.1.2 · Minimality of the model

Hearing 7 → 8 sufficed to join 8 to 7. Generalize this observation. On the same vertex set suppose a simple graph E keeps every report between distinct stations. Prove the inclusions (reports with loops removed) ⊆ Near D ⊆ E. Exercise 10.1.1 supplies the first inclusion. Prove the second to establish minimality by edge inclusion.

Hint. If the existing report points backwards, use the symmetry of the proposed simple graph.
-/

/-!
Solution 10.1.2. Unpack an edge. A forward report goes into E by the containment assumption. A reverse report goes into E with its endpoints reversed, using symmetry of distinctness. Symmetry of E then supplies the desired orientation.
-/

theorem minimal (D E : V → V → Prop) (s : Simple E)
    (keep : ∀ a b, a ≠ b → D a b → E a b) (x y : V)
    (h : Near D x y) : E x y := by
  rcases h with ⟨ne, direct | back⟩
  · exact keep x y ne direct
  · exact s.2 y x (keep y x (Ne.symm ne) back)

/-!
Takeaway. When a question asks about both directions of communication, the disjunction used here loses essential data. Requiring both reports gives a different graph on the same vertices.
-/

end MathBooks.Discrete.S10_1

/-!
### 10.2 · Bipartite graphs and forbidden triangles

[Lesson in print](books/Discrete.pdf#page=190)

Scope. An edge in a bipartite graph changes side. A closed walk must return to its first side.
-/

namespace MathBooks.Discrete.S10_2

/-!
A neighbor of a vertex shares an edge with it. Its degree in a finite simple graph is the number of such neighbors. A graph is bipartite when the vertices can be split into two parts so that every edge crosses between them. Encode the parts by a Boolean function side. A complete bipartite graph includes every possible crossing edge. Within this model we can detect an obstruction without counting any degrees.

On a four-cycle the signs +, −, +, − satisfy even the last edge. Try this on the five-cycle. Each vertex has two neighbors, and those neighbors are never joined. Thus there is no triangle. Will two signs suffice?
-/

/-!
Figure 10.2. Alternate sides on a five-cycle. The return would put the start on both sides.
-/

variable {V : Type}
def Across (side : V → Bool) (x y : V) := side x ≠ side y
def SplitBy (E : V → V → Prop) (side : V → Bool) :=
  ∀ x y, E x y → Across side x y
def Bank (x : Nat) := decide (x < 3)

/-!
Lemma · Two moves return to the same part

If side splits E and x is adjacent to y and y to z, then x and z have the same side.

Proof. Each endpoint has a bit different from the middle bit. There is only one possible alternative to that bit. Formally, establish the Boolean fact by a finite truth table and instantiate it with the two edges.
-/

theorem twoMoves {E : V → V → Prop} {side : V → Bool}
    (h : SplitBy E side) {x y z : V} (a : E x y) (b : E y z) :
    side x = side z := by
  have bits : ∀ i j k : Bool, i ≠ j → j ≠ k → i = k := by decide
  exact bits _ _ _ (h x y a) (h y z b)

/-!
Example · Two banks of terminals

Put terminals 0, 1, 2 on the first bank and 3, 4, 5, … on the other. An edge in the complete bipartite graph must have exactly one endpoint below 3. Compare 1 to 5 and 1 to 2.

Solution. The bit for 1 is true and the bit for 5 is false, so they are adjacent. Terminal 2 has the same bit as 1, so that pair is absent.
-/

theorem terminals : Across Bank 1 5 ∧ ¬ Across Bank 1 2 := by
  unfold Across Bank
  decide

/-!
Exercise 10.2.1 · Bipartition of a subgraph

Show that deleting any collection of edges preserves a given bipartition.

Hint. Feed each surviving edge to the original splitting rule.
-/

/-!
Solution 10.2.1. Each surviving edge was already present and so already crosses. No vertex changes sides. Adding an edge within one side defeats this particular coloring. A different coloring might succeed. For example, two isolated points of the same color can be joined by recoloring one of them.
-/

theorem deletion (D E : V → V → Prop) (side : V → Bool)
    (inc : ∀ a b, D a b → E a b) (h : SplitBy E side) :
    SplitBy D side :=
  fun a b edge => h a b (inc a b edge)

/-!
Exercise 10.2.2 · A local obstruction

Prove that three edges forming a triangle exclude every possible bipartition.

Hint. Follow two sides of the triangle and then test the closing edge.
-/

/-!
Solution 10.2.2. Assume a side assignment exists. Follow the first two edges and conclude that the first and third vertices have the same side. The closing edge requires those very sides to differ. The contradiction disqualifies the assignment regardless of other vertices.
-/

theorem triangle {E : V → V → Prop} {x y z : V}
    (a : E x y) (b : E y z) (c : E z x) :
    ¬ ∃ side, SplitBy E side := by
  rintro ⟨side, h⟩
  exact h z x c (twoMoves h a b).symm

/-!
Takeaway. Traverse A, B, C, D, E, A. Starting at + forces the successive signs −, +, −, +, −. The last sign disagrees with the first at the same vertex. A pair of edges restores the sign, so the same argument applies to any odd number of steps.
-/

/-!
Workshop · A longer obstruction

Theorem. Five consecutive edges closing a walk forbid a two-coloring.

Proof. The first two steps return to the original side. So do the next two. The last edge would then have to cross between two equal sides. The argument does not require the five vertices to be distinct.
-/

theorem fiveSteps {E : V → V → Prop} {a b c d e : V}
    (ab : E a b) (bc : E b c) (cd : E c d) (de : E d e) (ea : E e a) :
    ¬ ∃ side, SplitBy E side := by
  rintro ⟨s,h⟩
  exact h e a ea ((twoMoves h cd de).symm.trans (twoMoves h ab bc).symm)

/-!
Number the vertices 0 through 4. Join consecutive numbers and close the cycle at 4 and 0. Does the absence of a triangle guarantee a bipartition?

Each vertex’s two neighbors have no edge between them. Checking triples therefore finds no triangle. The five edges in cyclic order still give the five-step obstruction.
-/

def Ring5 (i j : Fin 5) :=
  (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

/-!
Theorem · The two tests disagree

The five-cycle has neither a triangle nor a bipartition.

Proof. The first test ranges over all ordered triples of the five vertices. For the second, use the five consecutive edges starting at 0.
-/

theorem cycleWitness :
    (∀ i j k, Ring5 i j → Ring5 j k → ¬ Ring5 k i) ∧
    ¬ ∃ side, SplitBy Ring5 side := by
  constructor
  · unfold Ring5
    decide
  · apply fiveSteps (a := 0) (b := 1) (c := 2) (d := 3) (e := 4)
    all_goals exact .inl rfl

/-!
Count the steps as you walk. A stationary walk has length zero. Prepending an edge increases the length by one.
-/

inductive Steps (E : V → V → Prop) : Nat → V → V → Prop
  | stop (x) : Steps E 0 x x
  | step {x y z n} : E x y → Steps E n y z → Steps E (n+1) x z

/-!
Lemma · The parity of a walk

In a graph split by a Boolean side function, the ends of a walk have equal sides exactly when its length is even.

Proof. A stationary walk starts and ends on one side. Prepending an edge flips the side of the starting point and reverses parity. Since there are just two sides, agreement becomes disagreement and conversely.
-/

theorem sideParity {E : V → V → Prop} {s : V → Bool} {n : Nat}
    {x z : V} (hs : SplitBy E s) (w : Steps E n x z) :
    s x = s z ↔ n % 2 = 0 := by
  induction w with
  | stop => simp
  | @step x y z n e _ ih =>
    have flip : ∀ a b c : Bool, a ≠ b → (a = c ↔ ¬ b = c) := by decide
    rw [flip _ _ _ (hs x y e), ih]
    omega

/-!
Theorem · No closed odd walk

A walk of length 2k + 1 returning to its starting vertex rules out every bipartition.

Proof. The two endpoint labels coincide because the endpoints coincide. The parity lemma would force 2k + 1 to be even.
-/

theorem oddClosed {E : V → V → Prop} {k : Nat} {x : V}
    (w : Steps E (2*k + 1) x x) : ¬ ∃ s, SplitBy E s := by
  rintro ⟨s, hs⟩
  have h := (sideParity hs w).mp rfl
  omega

end MathBooks.Discrete.S10_2

/-!
### 10.3 · Relabeling an adjacency matrix

[Lesson in print](books/Discrete.pdf#page=193)

Scope. A relabeling uses the same bijection on both indices of the adjacency matrix.
-/

namespace MathBooks.Discrete.S10_3

/-!
A graph isomorphism is a bijection of vertices preserving adjacency in both directions. Its effect on an adjacency matrix is to apply the same relabeling to the rows and columns. To certify a bijection, supply an inverse and prove that both compositions are identities. A forward and backward adjacency test prevents edges from appearing or disappearing. The definition works for directed graphs too.

Read a matrix entry as the presence of an arrow from its row to its column. Change a vertex name on both axes. Changing only its row changes just the source of each affected arrow.
-/

variable {U V W : Type}
def Iso (E : U → U → Prop) (F : V → V → Prop)
    (f : U → V) (g : V → U) :=
  (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
  (∀ x y, E x y ↔ F (f x) (f y))
def Up (x y : Bool) := x = false ∧ y = true
def Down (x y : Bool) := x = true ∧ y = false

/-!
Theorem · Undoing a relabeling

If f with inverse g is an isomorphism from E to F, then g with inverse f is an isomorphism from F to E.

Proof. Exchange the two inverse laws. For the edge test at u and v, invoke the given test at their preimages g u and g v. Both images simplify by the inverse law. Reverse the resulting equivalence to put F on the left.
-/

theorem backward {E : U → U → Prop} {F : V → V → Prop}
    {f : U → V} {g : V → U} (h : Iso E F f g) : Iso F E g f := by
  refine ⟨h.2.1, h.1, ?_⟩
  intro u v
  have test := h.2.2 (g u) (g v)
  rw [h.2.1 u, h.2.1 v] at test
  exact test.symm

/-!
Example · Reflecting a single arrow

The graph Up has one arrow from false to true. Down has the opposite arrow. Give an isomorphism.

Solution. Negate both names. The source becomes true and the target false. Negation undoes itself. Here relabeling happens to look like reversing the arrow. In general transporting both endpoints through the inverse map says nothing about a reversed edge on the original vertices.

Figure 10.3a. Use row and column order false, true. Swapping rows alone creates a loop.
-/

theorem reflection : Iso Up Down Bool.not Bool.not := by
  unfold Iso Up Down
  decide

/-!
Exercise 10.3.1 · An invariant at a vertex

Prove that an isomorphism sends a loop to a loop and reflects its absence.

Hint. Apply the equivalence of adjacencies with both arguments equal.
-/

/-!
Solution 10.3.1. Specialize the two-variable adjacency test to the diagonal pair (x,x). Its equivalence covers presence in both directions and therefore absence as well.
-/

theorem loops {E : U → U → Prop} {F : V → V → Prop}
    {f : U → V} {g : V → U} (h : Iso E F f g) (x : U) :
    E x x ↔ F (f x) (f x) := h.2.2 x x

/-!
Exercise 10.3.2 · Composing two isomorphisms

Compose f followed by p and determine the order in which the inverse maps must act.

Hint. Write the types of the two inverse maps and follow a vertex from the last graph back to the first.
-/

/-!
Solution 10.3.2. Outward, use f from U to V and p from V to W. Returning, use q from W to V and g from V to U. On U cancel q after p, then g after f. On W cancel f after g, then p after q. For adjacency use the first equivalence at x,y and the second at f x,f y. This yields the test for the composite in both directions.
-/

theorem compose {E : U → U → Prop} {F : V → V → Prop}
    {G : W → W → Prop} {f : U → V} {g : V → U}
    {p : V → W} {q : W → V} (a : Iso E F f g) (b : Iso F G p q) :
    Iso E G (p ∘ f) (g ∘ q) := by
  refine ⟨?_, ?_, fun x y => (a.2.2 x y).trans (b.2.2 _ _)⟩
  · intro x
    simp only [Function.comp_apply, b.1, a.1]
  · intro y
    simp only [Function.comp_apply, a.2.1, b.2.1]

/-!
Takeaway. Matching a few invariants can narrow the candidate relabelings. A single failed candidate rules out only that map. An explicit two-sided inverse and all-pairs test certify the entire isomorphism.
-/

end MathBooks.Discrete.S10_3

/-!
### 10.4 · Cuts that rule out a route

[Lesson in print](books/Discrete.pdf#page=196)

Scope. A cut certifies nonreachability only if no forward edge leaves its source side.
-/

namespace MathBooks.Discrete.S10_4

/-!
A walk is a finite sequence of consecutive edges. Vertices may repeat. In an undirected graph, connectedness means that every two vertices are joined by a walk. To disprove connectedness one can choose a set S with a vertex inside and a vertex outside and show that no edge leaves S. In a directed graph the same test forbids travel from inside to outside, even if return travel is possible.

Draw a single arrow y → x and an isolated point z. The set containing only x admits an incoming edge and has no outgoing edge. It therefore traps walks starting at x. For the proof, notice which part of a walk we can remove. Trip.extend in Section 9.4 exposed the last edge. Walk.step below exposes the first.
-/

variable {V : Type} {E : V → V → Prop}
inductive Walk (E : V → V → Prop) : V → V → Prop
  | stop (v) : Walk E v v
  | step {u v w} : E u v → Walk E v w → Walk E u w
def Closed (E : V → V → Prop) (S : V → Prop) :=
  ∀ u v, S u → E u v → S v
def Rail (u v : Nat) := u + 2 = v ∨ v + 2 = u

/-!
Theorem · Closed sets trap walks

If S is closed under the edges of E and a walk starts in S, its endpoint also belongs to S.

Proof. Induct on the walk. A stationary walk ends at its start. For a first edge u to v, closure carries the membership fact from u to v. The induction hypothesis on the remaining walk now applies at v.
-/

theorem trapped {S : V → Prop} (h : Closed E S)
    {x y : V} (w : Walk E x y) (hx : S x) : S y := by
  induction w with
  | stop => exact hx
  | step edge _ ih => exact ih (h _ _ hx edge)

/-!
Example · A positive certificate

Rail links natural-number stations at distance two. Exhibit a walk from 1 to 5.

Solution. Insert station 3. Both increases have size two, so each uses the first alternative of Rail. Stop at 5 to finish the recursively built witness.
-/

theorem railTrip : Walk Rail 1 5 :=
  .step (.inl rfl) (.step (.inl rfl) (.stop 5))

/-!
Exercise 10.4.1 · An invisible wall

Prove that no Rail walk travels from station 1 to station 4.

Hint. Look for a set of stations containing 1 and closed under every permitted move.
-/

/-!
Solution 10.4.1. Both directions of a Rail edge preserve the remainder modulo two. Hence the set of odd stations is closed and contains station 1. The endpoint would have to be odd, contradicting the even remainder of 4.
-/

theorem separated : ¬ Walk Rail 1 4 := by
  have closed : Closed Rail (fun v => v % 2 = 1) := by
    unfold Closed Rail
    intros
    omega
  intro w
  have impossible : 4 % 2 = 1 := trapped closed w rfl
  contradiction

/-!
Exercise 10.4.2 · Every failed route has a cut

Given that x cannot reach y, construct a closed set containing x and excluding y.

Hint. Try the set of vertices from which y is unreachable. If an edge led outside it, what walk could you build by prepending that edge?
-/

/-!
Solution 10.4.2. Take S to consist of the vertices unable to reach y. The hypothesis includes x. Exclusion. The empty walk at y keeps y outside S. Closure. If u lies in S and u → v, a walk from v to y would give a walk from u by prepending u → v. Hence v belongs to S as well.
-/

theorem cut {x y : V} (h : ¬ Walk E x y) :
    ∃ S, Closed E S ∧ S x ∧ ¬ S y :=
  ⟨fun u => ¬ Walk E u y,
   fun _ _ hu edge trip => hu (.step edge trip),
   h, fun hy => hy (.stop y)⟩

/-!
Takeaway. The cut existence proof uses a set defined by unreachability itself. A parity cut is often better for verification because membership can be computed without solving the original route problem.
-/

/-!
Workshop · Two ways to draw the boundary

For the target cut we prepended u → v to a walk from v to y with step. To build a second cut, collect everything reachable from x. This time append u → v to a walk from x to u. The new edge is at the far end. We need a lemma for this operation.
-/

/-!
Lemma · Append a final edge

If x reaches u and u has an edge to v, then x reaches v.

Proof. Induct on the walk from x to u. If it is stationary, take the new edge and stop. Otherwise remove the first edge, append the new edge to the shorter walk, then restore the first edge.
-/

theorem appendEdge {x u v : V} (w : Walk E x u) (e : E u v) : Walk E x v := by
  induction w with
  | stop => exact .step e (.stop v)
  | step edge _ ih => exact .step edge (ih e)

/-!
Theorem · The reachable set is a certificate

If x cannot reach y, the set of vertices reachable from x is closed under outgoing edges, contains x and excludes y.

Proof. Appending a final edge proves closure. The walk of length zero puts x in the set. The hypothesis excludes y.
-/

theorem reachableCut {x y : V} (h : ¬ Walk E x y) :
    Closed E (Walk E x) ∧ Walk E x x ∧ ¬ Walk E x y :=
  ⟨fun _ _ w e => appendEdge w e, .stop x, h⟩

/-!
Theorem · The full cut criterion

There is no walk from x to y exactly when a closed set contains x and excludes y.

Proof. Use the target cut in one direction. In the other, carry membership of x along a proposed walk. Its endpoint would be both inside and outside the given set.
-/

theorem cutIff {x y : V} :
    (¬ Walk E x y) ↔ ∃ S, Closed E S ∧ S x ∧ ¬ S y := by
  refine ⟨cut, ?_⟩
  rintro ⟨S, hc, hx, hy⟩ w
  exact hy (trapped hc w hx)

/-!
Lemma · Comparing the two cuts

When x cannot reach y, every vertex reachable from x is unable to reach y.

Proof. The cut at y is closed and contains x. Apply the trapping theorem to a walk from x.
-/

theorem cutInclusion {x y z : V} (h : ¬ Walk E x y)
    (w : Walk E x z) : ¬ Walk E z y :=
  trapped (S := fun u => ¬ Walk E u y)
    (fun _ _ hu e t => hu (.step e t)) w h

/-!
Figure 10.4d. The short line marks the reachable set. The long line also includes z, which cannot reach y.

Figure 10.4a. With only y → x, the isolated vertex z separates the two cuts.
-/

inductive Stop where
  | x | y | z
def Inward (a b : Stop) := a = .y ∧ b = .x

/-!
Example · Strict containment

In the three-vertex network with only y → x, show that z is outside the reachable cut but inside the target cut.

Solution. A walk starting at x or z must be stationary. The first edge of any longer walk would have to start at y.
-/

theorem strictCuts :
    ¬ Walk Inward .x .y ∧ ¬ Walk Inward .x .z ∧ ¬ Walk Inward .z .y := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro w
    cases w with
    | step e _ => cases e.1

end MathBooks.Discrete.S10_4

/-!
### 10.5 · Comparing trails and paths on four arrows

[Lesson in print](books/Discrete.pdf#page=200)

Scope. A trail restricts repeated edges. A simple path restricts repeated vertices.
-/

namespace MathBooks.Discrete.S10_5

/-!
An Euler trail uses every edge exactly once. A Hamilton path visits every vertex exactly once. To distinguish these tests, use a small directed graph with vertex list \[0,1,2\] and an arrow each way between the center 0 and each leaf. Represent a route by its start x and the list of later vertices. The function arcs emits each consecutive pair. List.Perm checks equality up to reordering while preserving multiplicities.

Figure 10.5a. Include the start in the vertex list. Only the four later visits emit edges.
-/

def arcs (x : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | y :: ys => (x,y) :: arcs y ys
def E : List (Nat × Nat) := [(0,1),(1,0),(0,2),(2,0)]
def V : List Nat := [0,1,2]
def Valid (x : Nat) (xs : List Nat) :=
  ∀ e ∈ arcs x xs, e ∈ E

/-!
Lemma · Length of a route certificate

For every starting vertex x, the number of emitted edges equals the length of the list of later vertices.

Proof. An empty list emits nothing. With first destination y, one edge is emitted and the rest of the computation starts from y. Generalize the starting vertex before induction so the shorter statement can be used at that new starting point.
-/

theorem arcCount (x : Nat) (xs : List Nat) :
    (arcs x xs).length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [arcs, List.length_cons, ih]

/-!
Example · A closed Euler trail

Certify the route 0,1,0,2,0 as an Euler trail and show that its vertex list fails the Hamilton test.

Solution. The consecutive pairs come out in the exact order stored in E. The vertex list has length five, whereas V has length three. A permutation cannot change length.
-/

theorem euler : (arcs 0 [1,0,2,0]).Perm E ∧
    ¬ [0,1,0,2,0].Perm V := by
  refine ⟨List.Perm.refl _, ?_⟩
  intro h
  have bad : 5 = 3 := h.length_eq
  contradiction

/-!
Exercise 10.5.1 · A short Hamilton path

Verify the route 1,0,2 by checking its arrows and its vertices.

Hint. Write both consecutive arrows and then sort the three vertex labels.
-/

/-!
Solution 10.5.1. Its arrows are 1 → 0 and 0 → 2. The arrows 0 → 1 and 2 → 0 are unused. Swapping the first two entries of V gives the route, so every vertex occurs once. The Euler trail instead visits 0 three times.
-/

theorem hamilton : Valid 1 [0,2] ∧ [1,0,2].Perm V := by
  constructor
  · simp [Valid, arcs, E]
  · exact List.Perm.swap _ _ _

/-!
Exercise 10.5.2 · Can one route pass both tests?

Prove that no route in this graph can satisfy both the Euler and Hamilton coverage conditions.

Hint. Compare the lengths forced on the route by each permutation requirement.
-/

/-!
Solution 10.5.2. By arcCount the list of later vertices must have four entries to emit all four edges. Visiting three vertices once each requires precisely two later entries after the starting point. A list cannot have both lengths.
-/

theorem incompatible (x : Nat) (xs : List Nat)
    (a : (arcs x xs).Perm E) (b : (x :: xs).Perm V) : False := by
  have h : (arcs x xs).length = 4 := a.length_eq
  have k : xs.length + 1 = 3 := b.length_eq
  rw [arcCount] at h
  omega

/-!
A boundary case. A walk of length zero satisfies the edge test vacuously. Without a vertex test this would admit a starting label outside the graph.

Takeaway. A Hamilton cycle is often written with the starting vertex repeated at the end. Remove that final copy for the vertex permutation test and check its closing edge separately.
-/

end MathBooks.Discrete.S10_5

/-!
### 10.6 · Lower bounds for shortest paths

[Lesson in print](books/Discrete.pdf#page=202)

Scope. Edge inequalities bound every route. Equality needs a route attaining the proposed cost.
-/

namespace MathBooks.Discrete.S10_6

/-!
One inexpensive route gives an upper bound on the shortest distance. To prove optimality we need a lower bound for all possible routes, including those with repeated vertices. Assign a potential d to each vertex. Check each edge u to v of weight w against d(v) ≤ d(u) + w. A route is a sequence of weighted edges, with cost obtained by adding their weights. Here weights and potentials are natural numbers.

For the two roads through 1, add d(1) ≤ d(0) + 3 and d(2) ≤ d(1) + 4. Cancel the common d(1) to get d(2) ≤ d(0) + 7. Each interior visit cancels once, even for repeated vertices. This additive form never subtracts natural numbers.
-/

variable {V : Type} {E : V → V → Nat → Prop}
inductive Route (E : V → V → Nat → Prop) : V → V → Nat → Prop
  | stop (x) : Route E x x 0
  | step {x y z w c} : E x y w → Route E y z c → Route E x z (w+c)
def Road (u v w : Nat) :=
  (u = 0 ∧ v = 1 ∧ w = 3) ∨ (u = 1 ∧ v = 2 ∧ w = 4) ∨
  (u = 0 ∧ v = 2 ∧ w = 9)
def d (u : Nat) := if u = 0 then 0 else if u = 1 then 3 else 7

/-!
Lemma · Telescoping edge inequalities

If the potential passes every edge test, then each route from x to y of cost c satisfies d(y) ≤ d(x) + c.

Proof. At a stop, both potentials coincide and the cost is zero. For a first edge x to u, the induction hypothesis bounds the destination by d(u) plus the remaining cost. Substitute the edge bound for d(u) and regroup the addition.
-/

theorem bound (p : V → Nat)
    (ok : ∀ u v w, E u v w → p v ≤ p u + w)
    {x y c} (r : Route E x y c) : p y ≤ p x + c := by
  induction r with
  | stop => exact Nat.le_refl _
  | step edge _ ih =>
    have h := ok _ _ _ edge
    omega

/-!
Example · Taking a detour

Road charges 9 from 0 to 2, or 3 from 0 to 1 and 4 from 1 to 2. Exhibit a route costing 7.

Solution. Take the two edges through 1 and finish with a zero-cost stop. Their combined cost is 3 + (4 + 0).
-/

theorem detour : Route Road 0 2 7 := by
  have a : Road 0 1 3 := .inl ⟨rfl,rfl,rfl⟩
  have b : Road 1 2 4 := .inr (.inl ⟨rfl,rfl,rfl⟩)
  exact Route.step a (Route.step b (.stop 2))

/-!
Exercise 10.6.1 · Verifying the potential

Check d with values 0, 3 and 7 at the three road vertices.

Hint. Find a nonnegative slack s with d(v) + s = d(u) + w for each edge u → v of cost w.
-/

/-!
Solution 10.6.1. On 0 → 1 the equality is 3 + 0 = 0 + 3. On 1 → 2 it is 7 + 0 = 3 + 4. Both slacks vanish. The direct edge has slack two because 7 + 2 = 0 + 9. These three cases exhaust Road.
-/

theorem feasible (u v w : Nat) (h : Road u v w) : d v ≤ d u + w := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    decide

/-!
Exercise 10.6.2 · Sealing the optimum

Prove that the minimum cost of a route from 0 to 2 is exactly 7.

Hint. Pair a concrete route with the bound that applies to all routes.
-/

/-!
Solution 10.6.2. Use the detour for attainability. For any competing route the bound reads 7 ≤ 0 + c. Removing the zero leaves the desired lower bound.
-/

theorem optimum : Route Road 0 2 7 ∧
    ∀ c, Route Road 0 2 c → 7 ≤ c := by
  refine ⟨detour, ?_⟩
  intro c r
  have h : 7 ≤ 0 + c := bound d feasible r
  omega

/-!
Figure 10.6a. Together the two certificates pin the optimum at seven.

Why eight is too ambitious. Keeping d(0) = 0 and d(1) = 3 but increasing d(2) to 8 violates the edge from 1 to 2, which would require 8 ≤ 7. The feasible potential certifies a lower bound of seven. The detour attains it and thereby proves optimality.

Takeaway. The potential certificate is independent of the method that found the route. All edges must pass the test, including those omitted from the proposed optimum.
-/

end MathBooks.Discrete.S10_6

/-!
### 10.7 · Euler counts under two plane moves

[Lesson in print](books/Discrete.pdf#page=204)

Scope. The arithmetic assumes the specified plane moves and face bounds.
-/

namespace MathBooks.Discrete.S10_7

/-!
In a plane drawing with no crossings, count vertices v, edges e and faces f, including the unbounded face. Start with one vertex. Attaching a leaf adds one vertex and one edge. Drawing a new edge that splits a face adds one edge and one face. We formalize the count changes as a derivation. This arithmetic model assumes the geometric moves are legitimate. It gives necessary numerical tests, without constructing an embedding.

Figure 10.7a. At the starting point 1 + 1 = 0 + 2. Each move raises both sides by one.
-/

/-!
Figure 10.7. Each permitted move preserves vertices plus faces minus edges.
-/

inductive Counts : Nat → Nat → Nat → Prop
  | point : Counts 1 0 1
  | leaf {v e f} : Counts v e f → Counts (v+1) (e+1) f
  | split {v e f} : Counts v e f → Counts v (e+1) (f+1)

/-!
Theorem · Euler invariant for the two moves

Every triple derived by these rules satisfies v + f = e + 2.

Proof. At the initial point both sides equal two. A leaf increments v and e together. A face split increments f and e together. In either case both sides rise by one, so induction on the derivation preserves the equality.
-/

theorem eulerCount {v e f : Nat} (h : Counts v e f) :
    v + f = e + 2 := by
  induction h with
  | point => rfl
  | leaf _ ih => omega
  | split _ ih => omega

/-!
Example · Closing a triangle

Build the count triple for three vertices joined in a triangle.

Solution. Begin with one vertex in the outside region. Two leaves create a path and leave the unbounded region as the only face. Closing the triangle gives one inside face and one outside face, raising the total from one to two.
-/

theorem cycleThree : Counts 3 3 2 :=
  .split (.leaf (.leaf .point))

/-!
Example · One edge and the outside face

Does every derived count satisfy the three-side bound?

Solution. One leaf attached to the initial vertex gives two vertices and one edge. The outside face meets both sides of the same edge, giving just two incidences.
-/

theorem oneEdge : Counts 2 1 1 ∧ ¬ (3*1 ≤ 2*1) :=
  ⟨.leaf .point, by decide⟩

/-!
Lemma · Four sides per face

A derived count with 4f ≤ 2e satisfies e + 4 ≤ 2v.

Proof. Double Euler’s equation and bound 2f by e. Cancel e from both sides of the resulting inequality.
-/

theorem fourSideLimit {v e f} (h : Counts v e f) (sides : 4*f ≤ 2*e) :
    e + 4 ≤ 2*v := by
  have eq := eulerCount h
  omega

/-!
Exercise 10.7.1 · A bound from face lengths

Assume the triple is derived by the two moves. Separately assume the face-incidence bound 3f ≤ 2e. Deduce e + 6 ≤ 3v.

Hint. Replace v + f with e + 2 and eliminate f from the face inequality.
-/

/-!
Solution 10.7.1. Euler’s invariant relates the three counts. The separate incidence bound limits f when each face has at least three sides and each edge contributes two sides overall. Multiply the invariant by three and use 3f ≤ 2e to get 3e + 6 ≤ 3v + 2e. Cancel 2e.
-/

theorem edgeLimit {v e f} (h : Counts v e f) (sides : 3*f ≤ 2*e) :
    e + 6 ≤ 3*v := by
  have eqn := eulerCount h
  omega

/-!
Exercise 10.7.2 · Testing two dense candidates

Exclude the counts (v,e) = (5,10) under the three-side bound and (6,9) under the stronger four-side bound.

Hint. For each proposed pair first compute the only possible value of f.
-/

/-!
Solution 10.7.2. The first case requires 16 ≤ 15. In the second, Euler’s equation forces five faces. Four sides per face would require at least twenty edge sides, but only eighteen are available. These are the numerical obstructions associated with the complete graph on five vertices and the complete bipartite graph with parts of size three.
-/

theorem obstructions :
    (¬ ∃ f, Counts 5 10 f ∧ 3*f ≤ 2*10) ∧
    (¬ ∃ f, Counts 6 9 f ∧ 4*f ≤ 2*9) := by
  constructor
  · rintro ⟨f, h, k⟩
    have := edgeLimit h k
    omega
  · rintro ⟨f, h, k⟩
    have := eulerCount h
    omega

/-!
Figure 10.7b. Each candidate exceeds its applicable edge limit by one.

A disconnected drawing of two isolated points has just the outside face and violates the starting invariant. Both allowed moves preserve connectedness.

Where face bounds enter. In a hypothetical plane drawing of either candidate, each edge belongs to a cycle, ruling out bridges. Simplicity excludes loops and parallel edges. Thus every face has at least three boundary sides. In the bipartite candidate each closed boundary walk has even length, raising that lower bound to four.

Takeaway. To apply this obstruction to a connected plane drawing one still needs a construction by the permitted moves, or an independent proof of Euler’s formula, and the appropriate face bound. Exceeding a necessary limit rules the drawing out. Passing the test supplies no drawing or proof of sufficiency.
-/

end MathBooks.Discrete.S10_7

/-!
### 10.8 · Coloring a conflict graph

[Lesson in print](books/Discrete.pdf#page=208)

Scope. A conflict forces unequal colors. A single triangle already rules out two colors.
-/

namespace MathBooks.Discrete.S10_8

/-!
Jobs that need the same tool cannot occupy the same time slot. Give each job a vertex and join conflicting pairs. A proper coloring assigns different colors to adjacent vertices, and the chromatic number is the smallest palette size that works. To establish an exact answer, construct a coloring and rule out smaller palettes. A triangle of conflicts provides a useful lower bound even inside a much larger scheduling problem.

Consider the triangle of conflicts with edges 0–1, 1–2 and 2–0. Give 0 the early slot and 1 the late slot. Which slot remains for 2? The answer gives a lower bound on the entire schedule. To prove sufficiency, we must still assign slots to every job.
-/

variable {V C : Type}
def Proper (E : V → V → Prop) (paint : V → C) :=
  ∀ x y, E x y → paint x ≠ paint y
def Conflict (x y : Nat) :=
  x < y ∧ y ≤ x + 2 ∨ y < x ∧ x ≤ y + 2
def Slot (x : Nat) : Fin 3 := ⟨x % 3, Nat.mod_lt _ (by decide)⟩

/-!
Figure 10.8d. The three conflicts on 0, 1 and 2 forbid two slots. The thick edge has equal endpoint colors.

Theorem · An obstruction to a two-slot schedule

If three vertices form a triangle of conflicts, then no Boolean coloring is proper.

Proof. The first edge forces different bits. To differ from the second bit, the third must equal the first. The closing edge forbids this. Lean checks the eight possible bit triples once and applies the result to the three color values.
-/

theorem needThree {E : V → V → Prop} {x y z : V}
    (a : E x y) (b : E y z) (c : E z x) (p : V → Bool) :
    ¬ Proper E p := by
  intro h
  have bits : ∀ i j k : Bool, i ≠ j → j ≠ k → k ≠ i → False := by
    decide
  exact bits _ _ _ (h x y a) (h y z b) (h z x c)

/-!
Example · The first three jobs

Job numbers differing by one or two conflict. Show that two time slots cannot suffice.

Solution. Jobs 0, 1 and 2 have pairwise distances 1, 1 and 2. They form a triangle, so the obstruction applies to every proposed two-slot schedule.
-/

theorem noTwo (p : Nat → Bool) : ¬ Proper Conflict p := by
  apply needThree (x := 0) (y := 1) (z := 2) _ _ _ p <;>
    unfold Conflict <;> decide

/-!
Exercise 10.8.1 · A repeating schedule

Prove that assigning each natural-numbered job its remainder modulo three yields a proper three-slot coloring.

Hint. Equal slots would require a positive job distance of one or two to be divisible by three.
-/

/-!
Solution 10.8.1. Two distinct numbers with equal remainders differ by at least three. Each alternative of Conflict requires a positive difference at most two. Apply the projection from a finite slot to its natural value to expose the incompatible remainder equality.
-/

theorem schedule : Proper Conflict Slot := by
  intro x y h eq
  have rem : x % 3 = y % 3 := congrArg Fin.val eq
  unfold Conflict at h
  omega

/-!
Exercise 10.8.2 · Renaming slots

Show that any injective relabeling of a proper coloring preserves properness.

Hint. Assume the new colors agree and use injectivity before applying properness.
-/

/-!
Solution 10.8.2. Consider an edge whose newly assigned labels agree. Injectivity forces its old labels to agree. Properness of the original coloring already excludes that equality.
-/

theorem rename {D : Type} {E : V → V → Prop} {p : V → C}
    (h : Proper E p) (f : C → D) (inj : ∀ a b, f a = f b → a = b) :
    Proper E (f ∘ p) :=
  fun x y edge eq => h x y edge (inj _ _ eq)

/-!
A periodic solution. Jobs 0 through 5 occupy slots 0, 1, 2, 0, 1, 2. Equal slots recur at least three positions apart, beyond the conflict range.

Takeaway. All infinitely many jobs fit the same repeating rule. The lower bound needs just three vertices, since a coloring of the whole graph would restrict to a coloring of that triangle.
-/

/-!
Example · Merging slot names

Rename every slot early. What happens to the edge joining jobs 0 and 1?

Solution. The original slots are distinct, but both new names coincide. This edge refutes properness.
-/

theorem collapsed : ¬ Proper Conflict ((fun _ : Fin 3 => false) ∘ Slot) := by
  intro h
  exact h 0 1 (by unfold Conflict; decide) rfl

/-!
Theorem · The exact palette size

A proper schedule exists with three slots, and any proper schedule with a finite numbered palette has at least three slots.

Proof. Use the periodic schedule for existence. For necessity, the three pairwise conflicts force the values at 0, 1 and 2 to be distinct natural numbers below the palette size. Fewer than three numbers cannot accommodate them.
-/

theorem minimumSlots :
    Proper Conflict Slot ∧ ∀ n, ∀ p : Nat → Fin n, Proper Conflict p → 3 ≤ n := by
  refine ⟨schedule, ?_⟩
  intro n p h
  have a := h 0 1 (by unfold Conflict; decide)
  have b := h 1 2 (by unfold Conflict; decide)
  have c := h 2 0 (by unfold Conflict; decide)
  omega

end MathBooks.Discrete.S10_8

/-!
### 10.R · Counting every handshake twice

[Lesson in print](books/Discrete.pdf#page=210)

Scope. Each edge contributes two incidences, even when both ends coincide.
-/

namespace MathBooks.Discrete.S10_R

/-!
For counting, change conventions. An undirected multigraph is a list of endpoint pairs, so loops and repeated edges count. Flatten the pairs to obtain the endpoint list. A vertex’s degree is its number of occurrences. The roster lists the vertices whose degrees we sum.

Two requirements. Include each endpoint at least once, or its occurrences go uncounted. Include it at most once, or its occurrences are counted repeatedly. The condition says nothing about isolated vertices. Repeating an isolated vertex adds only a zero.
-/

abbrev Edges := List (Nat × Nat)
def ends : Edges → List Nat
  | [] => []
  | (u,v) :: es => u :: v :: ends es
def degrees (vs xs : List Nat) := vs.map (fun v => xs.count v)
def total (vs xs : List Nat) := (degrees vs xs).sum
def Roster (vs : List Nat) (es : Edges) :=
  ∀ e ∈ es, vs.count e.1 = 1 ∧ vs.count e.2 = 1

/-!
Lemma · Effect of one endpoint

Prepending x to the endpoint list increases the degree sum by the number of copies of x on the roster.

Proof. Induct on the roster. For an empty roster both sums vanish. At the head v, the count increases by one exactly when v = x. The remaining vertices contribute the increase given by induction. These two contributions reconstruct the count of x in the entire roster.
-/

theorem bump (vs xs : List Nat) (x : Nat) :
    total vs (x :: xs) = total vs xs + vs.count x := by
  unfold total degrees
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, List.count_cons, List.count_cons]
    by_cases h : v = x
    · subst v
      simp
      omega
    · simp [h, Ne.symm h]
      omega

/-!
Figure 10.Rd. A loop contributes twice at 0. The parallel edges each contribute once at either end.

Example · A loop and a double edge

Compute the degree list for roster \[0,1,2\], with one loop at 0 and two parallel edges between 0 and 1.

Solution. Write the loop as (0,0) and the parallel edges as two copies of (0,1). The endpoint list is 0,0,0,1,0,1. Against roster 0,1,2 the counts are 4,2,0. Omitting vertex 1 reduces the sum to four. Repeating vertex 0 raises the sum to ten.
-/

theorem sample :
    degrees [0,1,2] (ends [(0,0),(0,1),(0,1)]) = [4,2,0] := by
  decide

/-!
Exercise 10.R.1 · The handshaking lemma

For every valid roster, show that the sum of degrees is twice the edge count.

Hint. Remove the first edge and apply the endpoint increment twice, even if the endpoints coincide.
-/

/-!
Solution 10.R.1. Remove a first pair (u,v). Each edge of the tail was in the full list, so roster validity passes to the tail. Apply induction there. Restoring v adds its roster count, one. Restoring u adds its roster count, also one. For a loop u = v the same count is used twice. Thus a list with one extra edge adds two to the sum.
-/

theorem handshake (vs : List Nat) (es : Edges) (h : Roster vs es) :
    total vs (ends es) = 2 * es.length := by
  induction es with
  | nil =>
    clear h
    unfold total degrees
    induction vs <;> simp_all [ends]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have hu := h (u,v) (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [ends, bump, bump, hu.1, hu.2, ht, List.length_cons]
    omega

/-!
Exercise 10.R.2 · An impossible degree list

Rule out a graph with a valid roster and degrees \[3,3,3,2,2\].

Hint. Sum the proposed degrees before attempting any drawing.
-/

/-!
Solution 10.R.2. The proposed sum is thirteen. Every graph with a valid roster would instead have degree sum equal to twice a natural number. The parity contradiction applies even if loops and repeated edges are allowed.
-/

theorem impossible (vs : List Nat) (es : Edges) (h : Roster vs es) :
    degrees vs (ends es) ≠ [3,3,3,2,2] := by
  intro eq
  have t := handshake vs es h
  unfold total at t
  rw [eq] at t
  change 13 = 2 * es.length at t
  omega

/-!
Read the implication in contrapositive form. An odd total excludes every graph with a valid roster. An even total cannot certify a simple graph. For two vertices the list 2,2 sums to four, yet either vertex has at most one possible neighbor. Two parallel edges would realize it under our multigraph convention.

Takeaway. The roster condition prevents both omission and double counting of a nonisolated vertex. It deliberately permits repeated isolated vertices, since each corresponding summand is zero.
-/

/-!
Example · An even list in two models

For the two Boolean vertices, a loop-free adjacency cannot give false two distinct neighbors. By contrast two parallel copies of (0,1) realize degrees 2,2 in a multigraph.

Solution. Only true can neighbor false without a loop. In the endpoint list for the multigraph each label occurs twice.
-/

theorem evenExample :
    (∀ E : Bool → Bool → Prop, (∀ x, ¬ E x x) →
      ∀ a b, E false a → E false b → a = b) ∧
    degrees [0,1] (ends [(0,1),(0,1)]) = [2,2] := by
  refine ⟨?_, rfl⟩
  intro E h a b ha hb
  cases a <;> cases b <;> first | rfl | exact (h false ha).elim | exact (h false hb).elim

/-!
Lemma · Counting odd entries

The sum of a list of natural numbers and its number of odd entries have the same parity.

Proof. Start at zero. An even head preserves both parities. An odd head flips each parity. Induction handles the remaining entries.
-/

theorem oddEntries (ds : List Nat) :
    ds.sum % 2 = (ds.filter (fun n => n % 2 == 1)).length % 2 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d % 2 = 1
    · simp only [List.sum_cons, List.filter_cons, beq_iff_eq.mpr h,
        ite_true, List.length_cons]
      omega
    · have hz : d % 2 = 0 := by omega
      simp only [List.sum_cons, List.filter_cons, hz, reduceCtorEq,
        ite_false]
      omega

/-!
Theorem · Odd degrees occur in pairs

Every valid roster has an even number of entries of odd degree.

Proof. Handshaking makes the degree sum twice the number of edges. Apply the parity identity to that degree list.
-/

theorem evenOddDegreeCount (vs : List Nat) (es : Edges) (h : Roster vs es) :
    ((degrees vs (ends es)).filter (fun n => n % 2 == 1)).length % 2 = 0 := by
  rw [← oddEntries]
  have hsum := handshake vs es h
  unfold total at hsum
  omega

end MathBooks.Discrete.S10_R

/-!
## 11. Trees

[Read in the PDF](books/Discrete.pdf#page=215)

Prerequisites. Use structural induction from 5.3, graph terminology from Chapter 10 and powers from Appendix B.

In a rooted tree, the route to a vertex determines a sequence of decisions. That observation links structural identities, traversal algorithms, spanning trees and binary codes.

The root has depth zero. With N = 0 and Y = 1, the four leaves at depth two encode 00, 01, 10 and 11. End the yes branch at depth one. Which strings disappear? Both 10 and 11 give way to the single word 1. We will count available outcomes in Section 11.2.

Scope. The parent argument proves termination. Edge membership is a separate requirement. The optimization proof concerns three stations.
-/

/-!
### 11.1 · How many leaves can a tree have?

[Lesson in print](books/Discrete.pdf#page=215)

Scope. In a rooted tree the root has no parent. Every other vertex contributes one child edge.
-/

namespace MathBooks.Discrete.S11_1

/-!
A tree is a connected undirected graph without cycles. Choosing a root gives each other vertex a parent, the neighbor on the unique simple path toward that root. In this section each node has zero, one or two children. Call these nodes leaves, links and forks respectively. Section 5.3 treated the full binary case. Do long chains of links disturb its formula relating leaves and forks?

Figure 11.1a. The new link contributes one child edge but leaves the excess of leaves over forks unchanged.
-/

inductive Tree where
  | leaf
  | link (child : Tree)
  | fork (left right : Tree)
open Tree
def tips : Tree → Nat
  | leaf => 1
  | link t => tips t
  | fork l r => tips l + tips r
def forks : Tree → Nat
  | leaf => 0
  | link t => forks t
  | fork l r => forks l + forks r + 1
def links : Tree → Nat
  | leaf => 0
  | link t => links t + 1
  | fork l r => links l + links r
def edges : Tree → Nat
  | leaf => 0
  | link t => edges t + 1
  | fork l r => edges l + edges r + 2

/-!
Theorem · One extra leaf even with unary nodes

Every finite tree built from these three constructors has exactly one more leaf than it has forks.

Proof. A leaf gives one and zero. Placing a link above a subtree changes neither count. At a fork, apply the formula separately to the two subtrees. Together their leaves exceed their forks by two. The new root adds a fork and no leaf, reducing the difference to one.
-/

theorem excess (t : Tree) : tips t = forks t + 1 := by
  induction t with
  | leaf => rfl
  | link t ih => exact ih
  | fork l r il ir =>
    rw [tips, forks, il, ir]
    omega

/-!
Example · An uneven split

Compute the numbers of leaves, forks and links when the root has a left leaf and a right child bearing a single leaf.

Solution. The left leaf contributes no outgoing edges. The right link has one child edge and its leaf has none. The root contributes two. Thus the four vertices comprise two leaves, one link and one fork, with three edges.
-/

theorem small :
    let t := fork leaf (link leaf)
    tips t = 2 ∧ forks t = 1 ∧ links t = 1 := ⟨rfl, rfl, rfl⟩

/-!
Exercise 11.1.1 · Counting edges by parents

Prove that the number of edges is twice the number of forks plus the number of links.

Hint. Count new edges supplied by a link and by a fork separately.
-/

/-!
Solution 11.1.1. A leaf has no edges. A link contributes one new edge to the count for its child, exactly matching its coefficient. A fork combines two subtrees and creates two additional edges. By induction the existing edges count the old links once and the old forks twice, leaving the two new edges to account for the new fork.
-/

theorem outgoing (t : Tree) : edges t = 2 * forks t + links t := by
  induction t with
  | leaf => rfl
  | link t ih =>
    rw [edges, forks, links]
    omega
  | fork l r il ir =>
    rw [edges, forks, links]
    omega

/-!
Exercise 11.1.2 · A tree identity

Show that the edge count plus one is the total vertex count for this class of trees.

Hint. Express the total number of vertices as the sum of the three constructor counts.
-/

/-!
Solution 11.1.2. Each nonroot vertex has exactly one parent. Counting child edges should therefore count every vertex except the root once. Check this from the constructors. The vertex count is tips + links + forks. Substitute tips = forks + 1 and use outgoing. This gives edges + 1.
-/

theorem treeCount (t : Tree) :
    edges t + 1 = tips t + forks t + links t := by
  rw [excess, outgoing]
  omega

/-!
Why the parent is unique. Connectivity supplies a path to the root, and repeated portions can be deleted to obtain a simple path. Two different simple paths would diverge and meet again, forming a cycle. Thus the neighbor toward the root is uniquely determined at each nonroot vertex.

Takeaway. A chain of links can add an arbitrary number of vertices without changing the leaf count. Only the forks create additional paths that end at different leaves.
-/

end MathBooks.Discrete.S11_1

/-!
### 11.2 · What can binary questions distinguish?

[Lesson in print](books/Discrete.pdf#page=218)

Scope. A binary question splits into at most two branches. Restricted tests can limit capacity.
-/

namespace MathBooks.Discrete.S11_2

/-!
The link in Section 11.1 has one continuation. A yes-or-no question has two. An interview tree therefore uses only a verdict or a question with two subtrees. The number to track is the largest number of questions encountered along one route. A verdict alone has depth zero. Different candidates must reach different leaves if the final verdict is to identify each one.

Suppose “yes” gives a verdict immediately and “no” triggers one more question. The child depths are zero and one. The larger child depth gives both branches a common budget of one, allowing at most two leaves apiece. Adding the actual leaf counts gives three, below the four available places. Section 3.R needed to distinguish five cuts. This bound explains why any two-question plan must fail there.
-/

/-!
Figure 11.2. Two yes-or-no questions give at most four terminal answers.
-/

inductive Quiz where
  | done
  | ask (yes no : Quiz)
open Quiz
def answers : Quiz → Nat
  | done => 1
  | ask l r => answers l + answers r
def depth : Quiz → Nat
  | done => 0
  | ask l r => max (depth l) (depth r) + 1
def complete : Nat → Quiz
  | 0 => done
  | n+1 => ask (complete n) (complete n)

/-!
Example · Three possible verdicts

Build a quiz with three leaves and depth two.

Solution. Allow an immediate verdict on the yes branch. On the no branch ask a second question with two terminal answers. The longest path contains two questions.
-/

theorem three :
    let q := ask done (ask done done)
    answers q = 3 ∧ depth q = 2 := ⟨rfl, rfl⟩

/-!
Theorem · Capacity of a bounded interview

If a quiz has depth at most n, it has at most 2ⁿ terminal leaves.

Proof. Induct on the quiz with the budget n free to vary. A verdict fits any budget and 2ⁿ is positive. A question rules out budget zero. With budget k + 1 each child has budget k, hence at most 2ᵏ leaves. Adding these two bounds gives 2ᵏ⁺¹.
-/

theorem capacity (q : Quiz) (n : Nat) (h : depth q ≤ n) :
    answers q ≤ 2^n := by
  induction q generalizing n with
  | done => exact Nat.pow_pos (by decide)
  | ask l r il ir =>
    rw [depth] at h
    cases n with
    | zero => omega
    | succ k =>
      have a := il k (by omega)
      have b := ir k (by omega)
      rw [answers, Nat.pow_succ]
      omega

/-!
Workshop · Can a better choice of probes rescue two rounds?

Section 3.R exhibits one failure. Now allow the second question to depend on the first answer. A deterministic procedure still has at most the four transcripts 00, 01, 10 and 11. If a procedure stops early, pad unused answers with zero. No other run can extend an already terminal prefix.

Theorem · Five possible cuts

Any binary decision tree with at least five leaves has depth at least three.

Proof. At depth at most two the capacity theorem gives at most four leaves. This contradicts the required five.
-/

theorem fiveCuts (q : Quiz) (h : 5 ≤ answers q) : 3 ≤ depth q := by
  apply Nat.le_of_not_lt
  intro small
  have := capacity q 2 (by omega)
  omega

/-!
Theorem · Two answers cannot identify every cut

Number the transcripts from 0 to 3. No encoding of five cuts by these transcripts admits a decoder recovering every cut.

Proof. A decoder would force different cuts to have different codes. Apply this to the ten pairs of distinct indices among 0, 1, 2, 3 and 4. Five distinct integers in the range from zero through three are impossible. This argument uses only the output of the adaptive procedure, so it applies regardless of which questions were asked.
-/

theorem noTwoQuestions (code : Fin 5 → Fin 4) (read : Fin 4 → Fin 5) :
    ¬ ∀ i, read (code i) = i := by
  intro recovers
  have diff (i j : Fin 5) (h : i ≠ j) : (code i).val ≠ (code j).val := by
    intro e
    exact h ((recovers i).symm.trans
      ((congrArg read (Fin.ext e)).trans (recovers j)))
  have h01 := diff 0 1 (by decide)
  have h02 := diff 0 2 (by decide)
  have h03 := diff 0 3 (by decide)
  have h04 := diff 0 4 (by decide)
  have h12 := diff 1 2 (by decide)
  have h13 := diff 1 3 (by decide)
  have h14 := diff 1 4 (by decide)
  have h23 := diff 2 3 (by decide)
  have h24 := diff 2 4 (by decide)
  have h34 := diff 3 4 (by decide)
  omega

/-!
Exercise 11.2.1 · A lower bound for twenty cases

Prove that any quiz with at least twenty leaves has depth at least five.

Hint. Place 16 < 20 ≤ 32 beside 2⁴ and 2⁵. Which inequality supplies a lower bound?
-/

/-!
Solution 11.2.1. A budget of four permits at most sixteen leaves by the capacity theorem. If the depth were below five, it would meet this budget and contradict the required twenty.
-/

theorem twenty (q : Quiz) (h : 20 ≤ answers q) : 5 ≤ depth q := by
  by_cases k : depth q ≤ 4
  · have a : answers q ≤ 16 := capacity q 4 k
    omega
  · omega

/-!
Exercise 11.2.2 · Sharpness for every budget

Prove that the complete quiz built by repeating the same shape on both branches has depth n and exactly 2ⁿ leaves.

Hint. Track the height and leaf count of the two identical subtrees together.
-/

/-!
Solution 11.2.2. At zero the depth is zero and there is one leaf. At the next level both subtrees have depth n, so the maximum is n. Their leaf counts add to twice 2ⁿ. This achieves the capacity bound.
-/

theorem sharp (n : Nat) :
    depth (complete n) = n ∧ answers (complete n) = 2^n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [complete, depth, answers, ih.1, ih.2, Nat.pow_succ]
    omega

/-!
Takeaway. Capacity imposes a necessary condition on a decision procedure. If questions are restricted, even a tree with enough leaves might be impossible to realize using the permitted tests.
-/

/-!
Workshop · Assigning the twenty outcomes

Give the cases the numbers 0 through 19. At each level ask for one binary digit, in order of weights 16, 8, 4, 2, 1. Case 0 reaches 00000. Case 19 reaches 10011 because 19 = 16 + 2 + 1. No case needs leaves 10100 through 11111. These questions are permitted when any yes-or-no test on the case may be used.
-/

def digit (n w : Nat) := n / w % 2
def transcript (i : Fin 20) : List Nat :=
  [digit i.val 16, digit i.val 8, digit i.val 4, digit i.val 2, digit i.val 1]

def score : List Nat → Nat
  | [a, b, c, d, e] => 16*a + 8*b + 4*c + 2*d + e
  | _ => 0

/-!
Lemma · Reading back the five answers

Each transcript consists of five bits and its weighted sum recovers the case number.

Proof. Every remainder modulo two is either zero or one. Integer division by the successive weights exposes the five places of the input. Since all twenty inputs are below 32 there are no higher places. Expanding the five quotients and remainders gives a linear arithmetic check on the whole range.
-/

theorem readBack :
    ∀ i : Fin 20, (transcript i).length = 5 ∧
      (∀ b ∈ transcript i, b < 2) ∧ score (transcript i) = i.val := by
  intro i
  refine ⟨rfl, ?_, ?_⟩
  · intro b hb
    simp only [transcript, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact Nat.mod_lt _ (by decide)
  · simp only [score, transcript, digit]
    omega

/-!
Theorem · No two cases share a leaf

An equal transcript of five answers forces equal case numbers.

Proof. Evaluate the two transcripts with score. Recovery gives equal underlying natural numbers, which determines equality in Fin 20.
-/

theorem distinguish (i j : Fin 20) (h : transcript i = transcript j) : i = j := by
  apply Fin.ext
  exact (readBack i).2.2.symm.trans ((congrArg score h).trans (readBack j).2.2)

end MathBooks.Discrete.S11_2

/-!
### 11.3 · Traversal and reflection

[Lesson in print](books/Discrete.pdf#page=223)

Scope. A traversal can lose shape information. Reflection acts on the entire labeled tree.
-/

namespace MathBooks.Discrete.S11_3

/-!
Choose an order in which to visit the root and its subtrees. Preorder emits the root before descending left and right. Postorder emits it after both children. Inorder inserts it between them. Here an empty subtree contributes an empty list and each node carries a natural-number label. Reflect a tree by swapping children everywhere. How does changing the tree alter the list emitted by a traversal?

For an asymmetric example take root 4 with only a left child 1. Preorder visits 4 then 1. Both other traversals visit 1 then 4. Mirror the tree and take preorder, getting 4 then 1. This is the reverse of the original postorder.
-/

inductive Tree where
  | nil
  | node (l : Tree) (a : Nat) (r : Tree)
open Tree
def mirror : Tree → Tree
  | nil => nil
  | node l a r => node (mirror r) a (mirror l)
def pre : Tree → List Nat
  | nil => []
  | node l a r => a :: (pre l ++ pre r)
def post : Tree → List Nat
  | nil => []
  | node l a r => post l ++ post r ++ [a]
def mid : Tree → List Nat
  | nil => []
  | node l a r => mid l ++ [a] ++ mid r

/-!
Theorem · Exchanging preorder and postorder

The preorder of a reflected tree equals the reverse of the original postorder.

Proof. The empty case gives two empty lists. At a node labeled a, reverse the original postorder. Its final a moves to the front. The identity reverse(L ++ R) = reverse(R) ++ reverse(L) puts the reversed right traversal before the reversed left one. Apply induction to each to obtain preorder of the reflected children.
-/

theorem swapOrder (t : Tree) : pre (mirror t) = (post t).reverse := by
  induction t with
  | nil => rfl
  | node l a r il ir =>
    simp [mirror, pre, post, il, ir, List.reverse_append]

/-!
Example · Three orders for one tree

Take root 4 with leaf children 1 and 9. Find the three traversals.

Solution. In all three traversals visit 1 before 9. Number the visits and locate the root 4.

Figure 11.3a. The root moves from the first position to the middle and then to the end.
-/

theorem trace :
    let t := node (node nil 1 nil) 4 (node nil 9 nil)
    pre t = [4,1,9] ∧ mid t = [1,4,9] ∧ post t = [1,9,4] :=
  ⟨rfl, rfl, rfl⟩

/-!
Exercise 11.3.1 · Recovering the original shape

Prove that reflecting twice returns the entire original labeled tree.

Hint. Apply the induction hypothesis to both children after the second exchange.
-/

/-!
Solution 11.3.1. At a node the first reflection exchanges the children and the second puts them back in place. Each child has been reflected twice, so both reduce by induction. The labels were untouched.
-/

theorem twice (t : Tree) : mirror (mirror t) = t := by
  induction t with
  | nil => rfl
  | node l a r il ir => simp [mirror, il, ir]

/-!
Exercise 11.3.2 · Reflection of inorder

Prove that reflection reverses the inorder traversal.

Hint. Reverse the concatenation of the left list, the singleton root and the right list.
-/

/-!
Solution 11.3.2. Write L and R for the child inorder lists. Reversing L ++ ⟨a⟩ ++ R gives reverse(R) ++ ⟨a⟩ ++ reverse(L), where ⟨a⟩ denotes the singleton list. Replace the reversed lists by the inorder lists of the mirrored children, using the two induction hypotheses.
-/

theorem reflectedMid (t : Tree) : mid (mirror t) = (mid t).reverse := by
  induction t with
  | nil => rfl
  | node l a r il ir =>
    simp [mirror, mid, il, ir, List.reverse_append, List.append_assoc]

/-!
Takeaway. The proofs compare complete lists. Even repeated labels are safe because the argument follows the recursive structure, without trying to recover tree shape from a sequence of values.
-/

/-!
Example · A traversal that loses structure

Does reversing a traversal twice, thereby recovering the original list, suffice to reconstruct the tree?

Solution. Give the root 4 a single child 1. Placing it on the left yields inorder 1,4. A root 1 with a right child 4 has the same inorder. The two roots differ. By contrast the theorem about reflecting twice proves equality of labeled trees.
-/

theorem lostShape :
    let t := node (node nil 1 nil) 4 nil
    let u := node nil 1 (node nil 4 nil)
    pre t = [4,1] ∧ post t = [1,4] ∧ mid t = mid u ∧ t ≠ u := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro bad
  cases bad

end MathBooks.Discrete.S11_3

/-!
### 11.4 · Why parent chains reach the root

[Lesson in print](books/Discrete.pdf#page=225)

Scope. Decreasing ranks force termination. Adjacency in a chosen graph is a separate condition.
-/

namespace MathBooks.Discrete.S11_4

/-!
A spanning tree uses all the vertices of a connected graph and selects just enough edges to connect them without a cycle. Choose a root r and let every other vertex select one adjacent parent p(v). Assign each vertex a natural rank d(v) strictly larger than its parent’s. We verify the central connectivity property by tracing parent pointers. The root needs no outgoing edge, even if its parent field stores the root itself.

Here x → p(x) means a parent choice. The number d(x) must strictly decrease along this arrow. On reaching the root, stop without consulting its stored pointer. Even at rank zero this works, whereas a nonroot of rank zero would have no smaller natural rank available. Checking whether the chosen edges belong to the original graph is a separate obligation.
-/

variable {V : Type}
def Falls (r : V) (p : V → V) (d : V → Nat) :=
  ∀ x, x ≠ r → d (p x) < d x
inductive Climbs (p : V → V) (r : V) : V → Prop
  | root : Climbs p r r
  | up {x} : x ≠ r → Climbs p r (p x) → Climbs p r x
def Link (x y : Nat) := x = y + 1 ∨ y = x + 1

/-!
Lemma · Every parent chain reaches the root

Whenever the rank falls on every nonroot parent step, every vertex has a finite chain of parent steps to r.

Proof. Prove the claim for vertices of rank at most n by induction on n. The root always works. A nonroot of rank zero would require a negative parent rank. With bound n + 1, any nonroot parent has rank at most n. Prepend the selected parent step to the chain given by induction.
-/

theorem reaches (r : V) (p : V → V) (d : V → Nat)
    (h : Falls r p d) (x : V) : Climbs p r x := by
  suffices ∀ n y, d y ≤ n → Climbs p r y from this (d x) x (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro y hy
    by_cases e : y = r
    · exact e.symm ▸ Climbs.root
    · have := h y e
      omega
  | succ n ih =>
    intro y hy
    by_cases e : y = r
    · exact e.symm ▸ Climbs.root
    · have := h y e
      exact .up e (ih (p y) (by omega))

/-!
Example · Selecting the predecessor

On the natural-number line, verify that each nonzero vertex is linked to its predecessor and that the vertex number gives a decreasing rank.

Solution. Trace 3 → 2 → 1 → 0 with ranks 3, 2, 1, 0. At positive x, the predecessor plus one equals x. This supplies the first branch of Link, and x − 1 < x supplies the rank comparison. At zero we stop.
-/

theorem line : (∀ x, x ≠ 0 → Link x (x-1)) ∧
    Falls 0 (fun x => x-1) id := by
  simp only [Falls, Link, id]
  constructor <;> intros <;> omega

/-!
Exercise 11.4.1 · Applying the certificate

How many steps does the displayed chain from 3 need? Show that every natural-numbered vertex reaches zero using only predecessor selections.

Hint. Give each natural vertex its own value as rank and check the positive case.
-/

/-!
Solution 11.4.1. Three selections take 3 to 0. A start at 0 needs none. At any start x the second half of the line certificate permits the general theorem with bound x. The bound may vary with the starting vertex.
-/

theorem lineClimb (x : Nat) : Climbs (fun y => y-1) 0 x :=
  reaches 0 _ id line.2 x

/-!
Exercise 11.4.2 · Ruling out a two-cycle

Show that two nonroot vertices cannot select each other as parents when the rank falls.

Hint. Combine the two strict rank decreases along the alleged return.
-/

/-!
Solution 11.4.2. If p(x) = y and p(y) = x, the required drops are d(y) < d(x) and d(x) < d(y). Composing them gives d(x) < d(x). To exclude longer returns we must keep track of an arbitrary number of steps.
-/

theorem noPair (r : V) (p : V → V) (d : V → Nat)
    (h : Falls r p d) (x y : V) (a : x ≠ r) (b : y ≠ r)
    (u : p x = y) (v : p y = x) : False := by
  have i := h x a
  have j := h y b
  rw [u] at i
  rw [v] at j
  omega

/-!
For an undirected simple cycle of selected edges, choose a vertex of maximum rank on it. Both its cycle neighbors must have strictly lower rank because selected edges join unequal ranks. It would therefore have to select both of them as parents, contradicting its single choice. The next proof treats directed parent chains directly.

Takeaway. For a finite graph each nonroot contributes one selection. Excluding mutual selections ensures these are distinct undirected edges. Verifying adjacency in the original graph remains a separate obligation.
-/

/-!
Workshop · How long can a parent chain be?

Allow a chain to stop early at any vertex. For a nonempty chain record the first nonroot vertex, then continue from its parent. This counts only selections made before reaching the root.
-/

inductive Chain (r : V) (p : V → V) : Nat → V → V → Prop
  | stop (x) : Chain r p 0 x x
  | step {x y k} : x ≠ r → Chain r p k (p x) y → Chain r p (k+1) x y

/-!
Theorem · A budget for every chain

After k parent steps from x to y, the remaining rank d(y) plus k is at most d(x).

Proof. With no step the endpoints agree. Otherwise apply the induction hypothesis to the chain from p(x) and use d(p(x)) + 1 ≤ d(x). This pays for the first step.
-/

theorem rankBudget {r : V} {p : V → V} {d : V → Nat} {x y k}
    (h : Falls r p d) (c : Chain r p k x y) : d y + k ≤ d x := by
  induction c with
  | stop => exact Nat.le_refl _
  | step hx _ ih =>
    have := h _ hx
    omega

/-!
Theorem · No positive-length return

A chain of parent choices that ends at its own start has length zero.

Proof. Put y = x in the budget. Cancel d(x) to get k ≤ 0.
-/

theorem noReturn {r : V} {p : V → V} {d : V → Nat} {x k}
    (h : Falls r p d) (c : Chain r p k x x) : k = 0 := by
  have := rankBudget h c
  omega

/-!
Example · The missing edge

Does a decreasing rank alone ensure that each chosen step is an edge of the host graph?

Solution. Take the line of natural numbers with an edge between consecutive integers. Send every vertex directly to zero and use its own number as rank. All positive ranks fall, but 2 and 0 differ by two. The certificate must check adjacency separately from termination.
-/

theorem missingEdge :
    Falls 0 (fun _ : Nat => 0) id ∧ ¬ Link 2 0 := by
  constructor
  · intro x hx
    exact Nat.pos_of_ne_zero hx
  · unfold Link
    decide

/-!
Example · An exact predecessor count

From a natural-numbered station x there is a predecessor chain of length x to zero.

Solution. Zero needs no selection. At a successor, take one step down to its predecessor and use the chain constructed by induction there.
-/

theorem predecessorLength (x : Nat) : Chain 0 (fun y => y-1) x x 0 := by
  induction x with
  | zero => exact .stop 0
  | succ x ih => exact .step (Nat.succ_ne_zero _) ih

end MathBooks.Discrete.S11_4

/-!
### 11.5 · Optimizing a three-station network

[Lesson in print](books/Discrete.pdf#page=230)

Scope. The cost comparison concerns three stations. Equal costs can produce distinct optima.
-/

namespace MathBooks.Discrete.S11_5

/-!
Three stations are linked in a triangle, with edge costs a, b and c. A minimum spanning tree connects all stations at the lowest total cost among spanning trees. Here a single edge leaves one station isolated, any two edges connect all stations without a cycle, and all three form a cycle. Thus every candidate is specified by its one omitted edge. This small setting lets us prove an exchange criterion in both directions.

Label the stations A, B and C. Write a for the cost of AB, b for AC and c for BC. The constructors first, second and third omit those edges in that order. Why does a maximum-cost edge always admit safe deletion here? The other two still connect all three vertices. An edge joining otherwise disconnected regions of a larger network lacks this guarantee.
-/

/-!
Figure 11.5. The same optimal cost can come from two different trees.
-/

inductive Omit where
  | first | second | third
open Omit
def cost (a b c : Nat) : Omit → Nat
  | first => b + c
  | second => a + c
  | third => a + b
def Best (a b c : Nat) (t : Omit) :=
  ∀ s, cost a b c t ≤ cost a b c s

/-!
Theorem · Dropping a maximum-cost edge

Omitting the third edge is optimal exactly when its cost c is at least both a and b.

Proof. Necessity. If omitting c is optimal, a + b ≤ b + c gives a ≤ c by cancellation of b. Likewise a + b ≤ a + c gives b ≤ c by cancellation of a. Sufficiency. Add b to a ≤ c and a to b ≤ c. These comparisons handle the two competing trees. The remaining comparison is reflexive.
-/

theorem criterion (a b c : Nat) :
    Best a b c third ↔ a ≤ c ∧ b ≤ c := by
  constructor
  · intro h
    have u := h first
    have v := h second
    simp only [cost] at u v
    omega
  · intro h s
    cases s <;> simp only [cost] <;> omega

/-!
Example · A small budget

For costs 5, 2 and 8, certify a tree of minimum cost 7.

Solution. The third edge is at least as expensive as either alternative. Omit it and add the two retained costs, giving 5 + 2 = 7.
-/

theorem budget : Best 5 2 8 third ∧ cost 5 2 8 third = 7 :=
  ⟨(criterion 5 2 8).mpr (by decide), rfl⟩

/-!
Exercise 11.5.1 · A tie for the maximum

Find two distinct optimal choices for costs 3, 7 and 7.

Hint. List all three costs according to which edge was removed.
-/

/-!
Solution 11.5.1. Record 14, 10, 10 and circle the last two. Since b = c = 7, the sums a + c and a + b tie. Both are below b + c = 14. Deleting AC and deleting BC produce different edge sets.
-/

theorem tie : Best 3 7 7 second ∧ Best 3 7 7 third ∧ second ≠ third := by
  refine ⟨?_, (criterion _ _ _).mpr (by decide), by intro h; cases h⟩
  intro s
  cases s <;> decide

/-!
Exercise 11.5.2 · When the optimum is unique

If a and b are strictly smaller than c, prove that every optimal tree omits the third edge.

Hint. Compare the cost of omitting the largest edge with both competing costs.
-/

/-!
Solution 11.5.2. Compare a proposed optimum with the tree omitting c. Omitting a would require b + c ≤ a + b, contradicting a < c. Omitting b gives the other contradiction. The remaining choice is exactly the claimed tree.
-/

theorem unique (a b c : Nat) (ha : a < c) (hb : b < c)
    (t : Omit) (h : Best a b c t) : t = third := by
  have cmp := h third
  cases t <;> simp only [cost] at cmp <;> first | rfl | omega

/-!
Three candidates. With edge costs 5,2,8, the costs obtained by omitting the first, second or third edge are 10,13,7 respectively. The three checks exhaust the triangle because every pair of its edges connects the three stations and contains no cycle.

Takeaway. For a graph with more edges, an exchange must preserve both connectivity and acyclicity. On a triangle every exchange between retained and omitted edges has this property automatically.
-/

end MathBooks.Discrete.S11_5

/-!
### 11.R · A capacity law for binary codes

[Lesson in print](books/Discrete.pdf#page=232)

Scope. A prefix code has disjoint sets of extensions at any common sufficient depth.
-/

namespace MathBooks.Discrete.S11_R

/-!
Label a left branch 0 and a right branch 1. The path to a leaf spells a codeword. No codeword can be a proper prefix of another because leaves have no children. Distinguish the depth k of this leaf from the maximum leaf depth, called height. The counting budget n specifies one common string length at which we compare all leaves.

A codeword at depth k ≤ n fixes k of the n bits. Its remaining n − k bits vary freely. For instance 10 covers 100 and 101 at length three. The function slots counts the strings that reach some leaf by the time their n bits are consumed.
-/

inductive Code where
  | word
  | branch (l r : Code)
open Code
def height : Code → Nat
  | word => 0
  | branch l r => max (height l) (height r) + 1
def slots : Code → Nat → Nat
  | word, n => 2^n
  | branch _ _, 0 => 0
  | branch l r, n+1 => slots l n + slots r n

/-!
Theorem · Exact filling of a binary code tree

If height t ≤ n, then slots t n = 2ⁿ.

Proof. A leaf permits all strings of the remaining length. At a branch one bit chooses a child. The height bound guarantees a positive remaining budget, so write it as m + 1. Each subtree has height at most m and contributes 2ᵐ by induction. The two choices of first bit separate the sets of extensions. Their combined count is 2ᵐ⁺¹.
-/

theorem kraft (t : Code) (n : Nat) (h : height t ≤ n) :
    slots t n = 2^n := by
  induction t generalizing n with
  | word => rfl
  | branch l r il ir =>
    rw [height] at h
    cases n with
    | zero => omega
    | succ m =>
      rw [slots, il m (by omega), ir m (by omega), Nat.pow_succ]
      omega

/-!
Figure 11.Rd. The upper row names the first leaf reached by each three-bit string below.

Example · A variable-length code

For words 0, 10 and 11, calculate each branch contribution and the total at budget three.

Solution. The three leaves divide the eight strings by their first completed codeword. In the table a dash means the budget ends before the codeword is complete.

Figure 11.Ra. Read each column down to count strings of a common length. The tree height is two.
-/

theorem sample : slots word 2 = 4 ∧ slots (branch word word) 2 = 4 ∧
    slots (branch word (branch word word)) 3 = 8 :=
  ⟨rfl, rfl, rfl⟩

/-!
Exercise 11.R.1 · An insufficient budget

Show that the same tree occupies only one slot at budget one.

Hint. At depth one, which leaf is already reached? A branch with no remaining budget contributes zero.
-/

/-!
Solution 11.R.1. The left codeword fits exactly, so the leaf contributes one. The right subtree still requires a branch with zero remaining bits and contributes zero. This demonstrates the role of the height hypothesis.
-/

theorem short : slots (branch word (branch word word)) 1 = 1 := rfl

/-!
Exercise 11.R.2 · Bounding incomplete counts

Prove slots t n ≤ 2ⁿ for every budget, including those below the tree height.

Hint. Split on the tree first and handle a branch at budget zero separately.
-/

/-!
Solution 11.R.2. Use structural induction again. The leaf case is unchanged. With no remaining bits a branch contributes zero. With positive budget each subtree contributes at most half the total by induction. Adding the two inequalities proves the bound.
-/

theorem upper (t : Code) (n : Nat) : slots t n ≤ 2^n := by
  induction t generalizing n with
  | word => exact Nat.le_refl _
  | branch l r il ir =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ m =>
      have a := il m
      have b := ir m
      rw [slots, Nat.pow_succ]
      omega

/-!
An incomplete code. Delete the last codeword 11. At budget two the remaining words 0 and 10 cover 00, 01 and 10 only. This prefix-free set has no full tree of the displayed type with precisely those leaves. A binary node in that type must contain both children.

Takeaway. To recover the familiar fractional form, divide the equality by 2ⁿ. Each leaf at depth k contributes a share of 1/2ᵏ, and all those shares sum to one.
-/

/-!
Theorem · When the budget is exact

A full binary code tree fills all slots at depth n exactly when n reaches the height of the tree.

Proof. The forward implication is the missing part. A branch cannot fill its one slot at budget zero. At positive budget each child contributes at most half of the available slots. If their sum fills all slots, both reach their own bounds. By induction each child’s height fits the smaller budget. The parent therefore fits the original budget. The earlier filling theorem gives the reverse implication.
-/

theorem fullIff (t : Code) (n : Nat) : slots t n = 2^n ↔ height t ≤ n := by
  refine ⟨?_, kraft t n⟩
  induction t generalizing n with
  | word => intro; exact Nat.zero_le _
  | branch l r il ir =>
    intro h
    cases n with
    | zero => simp [slots] at h
    | succ k =>
      rw [slots, Nat.pow_succ] at h
      have le := upper l k
      have re := upper r k
      have hl := il k (by omega)
      have hr := ir k (by omega)
      rw [height]
      omega

end MathBooks.Discrete.S11_R

/-!
## 12. Boolean algebra

[Read in the PDF](books/Discrete.pdf#page=236)

Prerequisites. Review the four truth assignments in 1.1 and low-first words in 4.2.

Use row order 00, 01, 10, 11, reading the first bit as x and the second as y. In row 01, AND returns 0 while exclusive OR returns 1. In the diagram these values give the carry and low outputs of an adder.

Keep three levels apart. Bool is the type of bits. The operation x && y returns a bit. The equality (x && y) = false is a proposition about that result. Starting with such equalities on single rows, we will prove that an adder works on words of arbitrary length.

Scope. The evaluator returns the full sum, including the final carry. Equal truth functions need not have the same size, depth or delay.
-/

/-!
### 12.1 · Functions on bits

[Lesson in print](books/Discrete.pdf#page=236)

Scope. Equality on all four input rows determines a function of two bits.
-/

namespace MathBooks.Discrete.S12_1

/-!
A Boolean function assigns one output bit to each input word. A truth table lists these values in a fixed order. One successful test cannot certify a whole table. At 00, AND and exclusive OR both give 0, but at 01 they differ.

-/

def agree (x y : Bool) : Bool := (x && y) || (!x && !y)

/-!
Theorem · Extensionality for a two-input table

Two functions of two bits are equal if they agree at 00, 01, 10 and 11.

Proof. To use function extensionality fix arbitrary x and y. Split first on x and then on y. This selects the supplied equalities a, b, c, d in order 00, 01, 10, 11. Neither mixed row may substitute for the other because an arbitrary function can distinguish them.
-/

theorem table (f g : Bool → Bool → Bool)
    (a : f false false = g false false)
    (b : f false true = g false true)
    (c : f true false = g true false)
    (d : f true true = g true true) : f = g := by
  funext x y
  cases x <;> cases y
  · exact a
  · exact b
  · exact c
  · exact d

/-!
Example · An equality detector

Prove that agree computes the Boolean equality comparison.

Solution. The first conjunction accepts 11 and the second accepts 00. At 01 and 10 neither accepts. The four values are therefore true, false, false, true, exactly the table of equality.
-/

theorem equalityGate : agree = (fun x y : Bool => x == y) :=
  table _ _ rfl rfl rfl rfl

/-!
Exercise 12.1.1 · Input exchange

Show that exchanging the two inputs leaves the equality detector unchanged.

Hint. Read the two off-diagonal entries in the opposite order.
-/

/-!
Solution 12.1.1. Swapping bits exchanges rows 01 and 10 and fixes the diagonal rows. The two exchanged values are both false, so all four rows are preserved.
-/

theorem symmetric (x y : Bool) : agree x y = agree y x := by
  cases x <;> cases y <;> rfl

/-!
Exercise 12.1.2 · Classifying unary functions

Prove that a function of one bit is constant or takes the form identity or negation.

Hint. Classify the function by its pair of outputs on false and true.
-/

/-!
Solution 12.1.2. Record f false first and f true second. Split on both results. Once the column is known, function extensionality supplies equality with the corresponding function.

Figure 12.1a. Each column gives one function. Both inputs have to be tested.
-/

theorem unary (f : Bool → Bool) :
    f = (fun _ => false) ∨ f = id ∨ f = Bool.not ∨
    f = (fun _ => true) := by
  cases a : f false <;> cases b : f true
  · left; funext x; cases x <;> assumption
  · right; left; funext x; cases x <;> assumption
  · right; right; left; funext x; cases x <;> assumption
  · right; right; right; funext x; cases x <;> assumption

/-!
Takeaway. Count the rows before enumerating outputs. Two input bits produce four rows. A choice of one output at each row then gives sixteen possible functions.
-/

/-!
The four entries are independent. To check this, let a row vector be an ordered quadruple of bits. Recording reads the four inputs in our fixed order. Restoring selects the entry at the given input.
-/

abbrev Rows4 := Bool × Bool × Bool × Bool
def record4 (f : Bool → Bool → Bool) : Rows4 :=
  (f false false, f false true, f true false, f true true)
def restore4 (q : Rows4) : Bool → Bool → Bool
  | false, false => q.1
  | false, true => q.2.1
  | true, false => q.2.2.1
  | true, true => q.2.2.2

/-!
Theorem · Four independent choices

Recording and restoring give inverse maps between two-bit Boolean functions and ordered quadruples of bits.

Proof. Restoring a recorded function gives the same values at all four input pairs. Use the table theorem. Recording a restored vector reads back the original coordinates in order. Thus every quadruple describes exactly one function.
-/

theorem independentRows :
    (∀ f, restore4 (record4 f) = f) ∧ (∀ q, record4 (restore4 q) = q) :=
  ⟨fun _ => table _ _ rfl rfl rfl rfl, fun _ => rfl⟩

end MathBooks.Discrete.S12_1

/-!
### 12.2 · From a table to a formula

[Lesson in print](books/Discrete.pdf#page=239)

Scope. A satisfying row contributes one conjunction. The empty disjunction is false.
-/

namespace MathBooks.Discrete.S12_2

/-!
A literal is an input bit or its negation. A minterm is a conjunction containing one literal for each input. It selects a single row. Taking the disjunction of selected rows gives disjunctive normal form. Another representation uses a selector. The expression mux s a b means choose a when s is false and b when s is true. Both constructions turn a table into a circuit without guessing a formula.

For a single setting s = 0 the wire b goes unused. This does not make b irrelevant on every input. Changing s to 1 selects b instead. To discard a wire for all settings, we need an equality that holds throughout the table.
-/

def mux (s a b : Bool) := (!s && a) || (s && b)
def rows (f : Bool → Bool → Bool) (x y : Bool) :=
  (!x && !y && f false false) || (!x && y && f false true) ||
  (x && !y && f true false) || (x && y && f true true)

/-!
Theorem · Expansion in one input

Let F be any Boolean-valued function of a bit and a parameter of type A. It can be recovered by selecting between its two restrictions at false and true.

Proof. When the selector is false, its negation activates the low branch and the high branch contributes false. When it is true the roles reverse. The parameter is never inspected, so it can encode an entire remaining word of arbitrary length.
-/

theorem expand {A : Type} (F : Bool → A → Bool) (s : Bool) (z : A) :
    F s z = mux s (F false z) (F true z) := by
  cases s <;> simp [mux]

/-!
Example · An exclusive choice

Build exclusive OR using one selector, y and its negation.

Solution. With x = 0 the two outputs in y order are 0, 1, giving the identity. With x = 1 they are 1, 0, giving negation. These two unary functions from Section 12.1 are exactly the branches of xorMux.
-/

theorem xorMux (x y : Bool) : (x ^^ y) = mux x y (!y) := by
  cases x <;> cases y <;> rfl

/-!
Exercise 12.2.1 · All four minterms

Prove that the formula rows reconstructs any two-input Boolean function.

Hint. Fix the two input bits. Which single row indicator is true?
-/

/-!
Solution 12.2.1. At input 01 the second indicator alone is true. In the formula ¬y disables term 00 and x disables terms 10 and 11. The coefficient f(0,1) supplies the answer. The other rows work the same way.

Figure 12.2a. Only the matching indicator passes its coefficient.
-/

theorem normalForm (f : Bool → Bool → Bool) : rows f = f := by
  funext x y
  cases x <;> cases y <;> simp [rows]

/-!
Exercise 12.2.2 · Recognizing a redundant input

Assume the restrictions F false and F true coincide. Prove that F s is the same function for every selector value s.

Hint. Use the equality of the restrictions after splitting on the selector.
-/

/-!
Solution 12.2.2. At the low setting this is reflexivity. At the high setting use the assumed equality in the reverse direction. This is equality of functions on the remaining parameter, so one proof removes the selector for every input.
-/

theorem irrelevant {A : Type} (F : Bool → A → Bool)
    (h : F false = F true) (s : Bool) : F s = F false := by
  cases s
  · rfl
  · exact h.symm

/-!
For every fixed z compare F(0,z) with F(1,z). At z = 0, the function returning z gives 0,0. Exclusive OR gives 0,1. At z = 1, the first function gives 1,1 and exclusive OR gives 1,0. A single disagreeing pair suffices to retain the selector.

Takeaway. An unused branch on one input says little. Equality of the entire restrictions justifies replacing the selector by their common function.
-/

/-!
Example · Two tests for dependence

Is the first argument irrelevant for the projection onto the second bit? What about exclusive OR?

Solution. Projection gives the identity function at both settings. For exclusive OR evaluate the proposed function equality at false, where the two output bits differ.
-/

theorem selectTest :
    (fun _ z : Bool => z) false = (fun _ z : Bool => z) true ∧
    (fun z : Bool => false ^^ z) ≠ (fun z : Bool => true ^^ z) :=
  ⟨rfl, fun h => Bool.false_ne_true (congrFun h false)⟩

end MathBooks.Discrete.S12_2

/-!
### 12.3 · A universal gate and a half adder

[Lesson in print](books/Discrete.pdf#page=241)

Scope. Boolean correctness alone gives no bound on the number or delay of physical gates.
-/

namespace MathBooks.Discrete.S12_3

/-!
An AND gate produces true exactly when both inputs are true. A NAND gate negates this result. A family of gates is functionally complete when it can express every Boolean function of positive finite arity. Section 12.2 gives a construction from literals, conjunctions and disjunctions. We first realize those three operations using NAND, then combine four NAND gates to produce the low bit of a sum. A wire may feed several gates.

Keep a single shared signal t. Both intermediate gates read it, and a final inversion of t gives the carry. Trace the values at 11.

Figure 12.3d. For inputs 1 and 1 the common gate t feeds both branches and the inverter for carry. The low bit is NAND of u and v.

Figure 12.3a. The first gate feeds three later operations. This is a construction, with no minimality claim.
-/

/-!
Figure 12.3. Two input bits determine a low bit and a carry.
-/

def nand (x y : Bool) := !(x && y)
def low (x y : Bool) :=
  let t := nand x y
  nand (nand x t) (nand y t)
def bit (x : Bool) : Nat := if x then 1 else 0

/-!
Theorem · A basis from NAND

For every pair of bits, NAND realizes negation by tying its inputs, AND by negating a NAND, and OR by applying NAND to the two negations.

Proof. Tying the inputs computes ¬(x ∧ x), which reduces to ¬x. Negating ¬(x ∧ y) gives the conjunction. Finally, ¬(¬x ∧ ¬y) is true when at least one original input is true. The Lean proof checks these three equations together on the four input pairs.
-/

theorem basis (x y : Bool) :
    nand x x = (!x) ∧ nand (nand x y) (nand x y) = (x && y) ∧
    nand (nand x x) (nand y y) = (x || y) := by
  cases x <;> cases y <;> decide

/-!
Example · One evaluation

Trace the shared wire and output of low at x = y = true.

Solution. The shared signal t is false. Both middle gates receive a false input and therefore return true. The last gate receives two true inputs, producing false. The sum of one and one has low bit zero.
-/

theorem trace11 : nand true true = false ∧ low true true = false :=
  ⟨rfl, rfl⟩

/-!
Exercise 12.3.1 · Identify the low bit

Show that low computes exclusive OR.

Hint. Compare the four possible outputs with the exclusive choice table.
-/

/-!
Solution 12.3.1. When the inputs differ, t is true. One middle output is true and the other false, giving final output true. Equal inputs make both middle outputs true, so the last gate returns false.
-/

theorem lowXor (x y : Bool) : low x y = (x ^^ y) := by
  cases x <;> cases y <;> rfl

/-!
Exercise 12.3.2 · Value of a half adder

Prove that the sum of input values equals the low bit plus twice the value of the AND output.

Hint. Check how the total two is represented by a low bit and a carry bit.
-/

/-!
Solution 12.3.2. At input 11 the weighted equation is 1 + 1 = 0 + 2·1. The mixed rows have a single low bit and zero carry. At 00 both outputs vanish. This proves conservation on all four rows.
-/

theorem half (x y : Bool) :
    bit x + bit y = bit (low x y) + 2 * bit (x && y) := by
  cases x <;> cases y <;> rfl

/-!
Takeaway. Agreement at every input proves functional equality. It cannot measure gate count. In low, a single shared NAND result feeds two middle gates. The carry reads that signal too. Repeating the subexpression in a formula hides this sharing.
-/

/-!
Workshop · Reaching every finite arity

Can two-input gates implement an arbitrary truth table? A network below is a finite expression with leaves labeled by input indices and internal nodes that apply NAND. Expressions may repeat a subtree. We ask only for the correct function.

Use one available input wire to manufacture a constant. Then use the selector expansion from Section 12.2 to replace the first input by a choice between two smaller tables.
-/

inductive Net (I : Type) where
  | wire (i : I)
  | gate (a b : Net I)
open Net
variable {I : Type}
def evalNet (x : I → Bool) : Net I → Bool
  | wire i => x i
  | gate a b => nand (evalNet x a) (evalNet x b)
def high (i : I) : Net I := gate (wire i) (gate (wire i) (wire i))
def chooseNet (s a b : Net I) : Net I :=
  gate (gate (gate s s) a) (gate s b)

/-!
Lemma · Constants and selection by NAND

The network high is always true. Its self-NAND is always false. The network chooseNet returns a when s is false and b when s is true.

Proof. NAND of a bit and its complement always negates false. Feeding that high signal into both inputs negates true. The last gate of the selector negates the conjunction of two negated terms. At either setting of s exactly one data branch can contribute.
-/

theorem netRules (x : I → Bool) (i : I) (s a b : Net I) :
    evalNet x (high i) = true ∧
    evalNet x (gate (high i) (high i)) = false ∧
    evalNet x (chooseNet s a b) =
      (if evalNet x s then evalNet x b else evalNet x a) := by
  simp only [chooseNet, high, evalNet, nand]
  cases x i <;> cases evalNet x s <;> cases evalNet x a <;>
    cases evalNet x b <;> decide

/-!
Lemma · Synthesis with a spare wire

Fix an available wire i and select n input positions by a function j. Every truth function of those n bits is realized by a network on the available wires.

Proof. At arity zero all inputs coincide because their index type is empty. Build the required constant from i. At the next arity, hold the first bit at false or true and realize both restrictions recursively using the remaining positions. Choose between the networks using the first position. Checking position zero and then each successor shows the selected input tuple agrees with the original tuple everywhere.
-/

theorem synthesize (i : I) (n : Nat) (j : Fin n → I)
    (F : (Fin n → Bool) → Bool) :
    ∃ t : Net I, ∀ x : I → Bool, evalNet x t = F (x ∘ j) := by
  induction n with
  | zero =>
    let z : Fin 0 → Bool := fun _ => false
    have eq (x : I → Bool) : x ∘ j = z := by funext u; exact Fin.elim0 u
    cases h : F z with
    | false =>
      refine ⟨gate (high i) (high i), fun x => ?_⟩
      rw [eq, h]
      exact (netRules x i (wire i) (wire i) (wire i)).2.1
    | true =>
      refine ⟨high i, fun x => ?_⟩
      rw [eq, h]
      exact (netRules x i (wire i) (wire i) (wire i)).1
  | succ n ih =>
    let tail := fun k : Fin n => j k.succ
    let add := fun (b : Bool) (y : Fin n → Bool) =>
      fun k : Fin (n+1) => Fin.cases (motive := fun _ => Bool) b y k
    obtain ⟨l,hl⟩ := ih tail (fun y => F (add false y))
    obtain ⟨r,hr⟩ := ih tail (fun y => F (add true y))
    refine ⟨chooseNet (wire (j 0)) l r, fun x => ?_⟩
    have eq : add (x (j 0)) (x ∘ tail) = x ∘ j := by
      funext k
      refine Fin.cases ?_ (fun m => ?_) k <;> rfl
    rw [(netRules x i _ l r).2.2, evalNet, hl, hr]
    cases h : x (j 0) <;> rw [h] at eq <;> exact congrArg F eq

/-!
Theorem · Functional completeness of NAND

Every Boolean function of a positive finite number of inputs is computed by a network containing only input wires and NAND gates.

Proof. Number the inputs starting at zero. Positive arity makes input zero available to the synthesis lemma. Select all inputs in their original order.
-/

theorem nandComplete (n : Nat) (F : (Fin (n+1) → Bool) → Bool) :
    ∃ t : Net (Fin (n+1)), ∀ x, evalNet x t = F x :=
  synthesize 0 (n+1) id F

end MathBooks.Discrete.S12_3

/-!
### 12.4 · Removing redundant gates

[Lesson in print](books/Discrete.pdf#page=246)

Scope. Irredundancy concerns the allowed deletions. A minimum also depends on a cost model.
-/

namespace MathBooks.Discrete.S12_4

/-!
Each product in a sum-of-products formula covers a set of truth-table rows. Dropping a literal doubles the covered block when that input was previously fixed. A valid simplification must keep every required one and introduce no forbidden one. A Karnaugh map arranges neighboring cells so that adjacent labels differ in one bit. This makes pairs of minterms that can be merged easy to find. We work directly with their formulas.

Read the yz columns in Gray order 00, 01, 11, 10, so neighboring columns differ in one bit. Mark both entries of column 11. In the x = 0 row, ¬x ∧ z covers this entry. In the x = 1 row, x ∧ y covers it. The extra term y ∧ z adds no cell.
-/

/-!
Figure 12.4. Adjacent columns change one bit. The two cells under 11 already belong to other products.
-/

def wide (x y z : Bool) := (x && y) || (!x && z) || (y && z)
def slim (x y z : Bool) := (x && y) || (!x && z)

/-!
Theorem · The consensus identity

For all x, y and z, wide and slim agree. In particular, the product y ∧ z is redundant.

Proof. If x is true, the first product equals y, which already covers every row with y and z true. If x is false, the second product equals z and covers those rows. Thus the last product never adds a new one. No other row changes on deleting it.
-/

theorem consensus (x y z : Bool) : wide x y z = slim x y z := by
  cases x <;> cases y <;> cases z <;> rfl

/-!
Example · Merge two adjacent cells

Simplify (x ∧ y ∧ z) ∨ (x ∧ y ∧ ¬z).

Solution. In row x = 1 take adjacent columns yz = 11 and 10. Both require y = 1 and together they allow both values of z. Their union therefore fixes just x and y.
-/

theorem merge (x y z : Bool) :
    ((x && y && z) || (x && y && !z)) = (x && y) := by
  cases x <;> cases y <;> cases z <;> rfl

/-!
Exercise 12.4.1 · Can the first term go?

Exhibit a row where removing x ∧ y from slim changes its value.

Hint. Make the first term true and the other term false.
-/

/-!
Solution 12.4.1. Set x and y true and z false. The first product alone is true and the second contains ¬x. Deleting the first product changes the result to false. This one witness rules out the proposed deletion.
-/

theorem needFirst :
    ∃ x y z, slim x y z ≠ (!x && z) :=
  ⟨true, true, false, by decide⟩

/-!
Exercise 12.4.2 · A lower bound on inputs

Show that no function of y and z alone agrees with slim on every row.

Hint. Fix y and z so that changing x alone changes the entire output.
-/

/-!
Solution 12.4.2. Hold y true and z false. The output is now exactly x. If a function of the two fixed bits agreed on both possible x values, it would return false and true on the same pair. This contradicts determinism.
-/

theorem needsX :
    ¬ ∃ f : Bool → Bool → Bool, ∀ x y z, slim x y z = f y z := by
  rintro ⟨f, h⟩
  have e := (h false true false).trans (h true true false).symm
  exact Bool.false_ne_true e

/-!
Test the retained terms as well. At 110 only x ∧ y succeeds. At 001 only ¬x ∧ z succeeds. Removing either one changes an output. With y = 1 and z = 0, changing x toggles the output. Setting x = 1 exposes y and setting x = 0 exposes z.

Takeaway. An irredundant expression can still have a cheaper equivalent in another basis. A global minimum requires a specified cost model and a lower bound that applies to all candidate circuits.
-/

/-!
Example · A second indispensable term

Can we delete ¬x ∧ z? Check also that each input can affect the result.

Solution. Input 001 refutes deletion. With x fixed to 1 or 0, the function projects to y or z respectively. At y = 1 and z = 0, it projects to x.
-/

theorem essential :
    slim false false true ≠ (false && false) ∧
    (∀ y z, slim true y z = y ∧ slim false y z = z) ∧
    (∀ x, slim x true false = x) := by
  unfold slim
  decide

end MathBooks.Discrete.S12_4

/-!
### 12.R · A verified ripple-carry adder

[Lesson in print](books/Discrete.pdf#page=248)

Scope. The final carry contributes to the value of the output beyond the input width.
-/

namespace MathBooks.Discrete.S12_R

/-!
A full adder reads bits x, y and a carry c. Its low output is their parity and its high output records whether at least two inputs are true. Cascading stages from the least significant end lets each carry feed the next position. We model aligned inputs by a list of bit pairs. Two projections give their values, and the evaluator returns the entire result including any final carry. Our specification will work at every word length.

Read the pairs in increasing order of position, starting at weight one. A carry out of that first position has weight two at the next. For an empty word each projected input has value zero, yet ripple returns one when the incoming carry is true. This last step retains overflow.
-/

/-!
Figure 12.R. Add one to seven starting at position zero. The last carry has weight eight, giving the binary output 1000.
-/

def v (x : Bool) : Nat := if x then 1 else 0
def lo (x y c : Bool) := (x ^^ y) ^^ c
def hi (x y c : Bool) := (x && y) || ((x ^^ y) && c)
abbrev Word := List (Bool × Bool)
def readBits (f : Bool × Bool → Bool) : Word → Nat
  | [] => 0
  | p :: ps => v (f p) + 2 * readBits f ps
def ripple : Word → Bool → Nat
  | [], c => v c
  | (x,y) :: ps, c => v (lo x y c) + 2 * ripple ps (hi x y c)

/-!
Lemma · The local conservation law

The three input values sum to the low output plus twice the high output.

Proof. Totals zero through three give (high, low) equal to 00, 01, 10 and 11. For three true inputs we get 3 = 1 + 2·1. Follow with two zero inputs and the carry one. The next stage gives 1 = 1 + 2·0 in its own units, worth two units of the preceding stage. The same factor two multiplies the tail in readBits. The proof checks all eight rows.
-/

theorem stage (x y c : Bool) :
    v x + v y + v c = v (lo x y c) + 2 * v (hi x y c) := by
  cases x <;> cases y <;> cases c <;> rfl

/-!
Example · A long carry

Evaluate the two-bit addition 3 + 1 with no incoming carry.

Solution. The low position adds one to one and emits a zero with carry one. The second position adds one to zero with that carry, again emitting zero with carry one. The final carry has weight four. The output is therefore 100 in binary.
-/

theorem overflowExample :
    ripple [(true,true), (true,false)] false = 4 := rfl

/-!
Exercise 12.R.1 · All word lengths

For every input word and carry, prove that ripple returns the sum of both projected values and the incoming carry.

Hint. Quantify over the carry before starting induction. The tail may receive a different carry.
-/

/-!
Solution 12.R.1. Begin with the empty word, whose output equals the carry. On the head (1,1) with initial carry false, the recursive call is ripple ps true. A hypothesis restricted to ripple ps false cannot rewrite it. Induct with arbitrary c instead. Use the hypothesis at the new high bit, use stage to combine the low bit with twice this carry, then collect each head bit with its own doubled tail.
-/

theorem correct (w : Word) (c : Bool) :
    ripple w c = readBits Prod.fst w + readBits Prod.snd w + v c := by
  induction w generalizing c with
  | nil => simp [ripple, readBits]
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    rw [ripple, ih, readBits, readBits]
    have h := stage x y c
    dsimp only
    omega

/-!
Exercise 12.R.2 · Effect of the incoming carry

For one fixed pair of words, prove that changing the incoming carry from false to true adds exactly one to the output.

Hint. Apply the all-length identity twice with the same word.
-/

/-!
Solution 12.R.2. Apply the correctness theorem at the two carry values. The projected word values are identical. Only the last term changes, from zero to one. The evaluator preserves overflow, so this also holds for an all-ones input.
-/

theorem oneMore (w : Word) : ripple w true = ripple w false + 1 := by
  rw [correct, correct]
  simp [v]

/-!
Takeaway. The full answer for 3 + 1 is binary 100. A two-bit display keeps only 00, discarding the final carry of weight four. A proof about the full result can explain both behaviors once we specify which digits are visible.
-/

/-!
Example · Overflow in a fixed-width display

For the aligned pairs (1,1) then (1,0), compare the exact result with the bottom two bits. Also check the final stage with a true carry and no remaining inputs.

Solution. The exact answer is four. Its remainder modulo four is zero and its quotient is one. The empty-word call returns this one. With another bit of storage, the display would retain the result 100.
-/

theorem displayTwo :
    let w := [(true,true), (true,false)]
    ripple w false % 4 = 0 ∧ ripple w false / 4 = 1 ∧
    ripple [] true = 1 := ⟨rfl, rfl, rfl⟩

/-!
Lemma · Each input fits its word

The value of either bit projection of a word of length n is strictly less than 2ⁿ.

Proof. An empty word contributes zero. In a nonempty word the head contributes at most one. Double the inductive bound for the remaining word and add this bit. The result is still strictly less than the next power of two.
-/

theorem inputFits (f : Bool × Bool → Bool) (w : Word) :
    readBits f w < 2^w.length := by
  induction w with
  | nil => simp [readBits]
  | cons p ps ih =>
    have bit : v (f p) ≤ 1 := by cases f p <;> decide
    rw [readBits, List.length_cons, Nat.pow_succ]
    omega

/-!
Theorem · One extra bit suffices

For any two aligned inputs and incoming carry, their exact output fits in one more bit than the input length.

Proof. Each input falls short of 2ⁿ by at least one. Adding at most one incoming unit leaves a sum strictly below twice 2ⁿ. Use correctness to identify the evaluator with that sum.
-/

theorem extraBit (w : Word) (c : Bool) : ripple w c < 2^(w.length+1) := by
  have a := inputFits Prod.fst w
  have b := inputFits Prod.snd w
  have h : v c ≤ 1 := by cases c <;> decide
  rw [correct, Nat.pow_succ]
  omega

end MathBooks.Discrete.S12_R

/-!
## 13. Models of computation

[Read in the PDF](books/Discrete.pdf#page=252)

Prerequisites. Read 5.R, 6.2 and 9.4. For the finite bound continue to E.4 and E.6.

Encode ( by false, written 0, and ) by true, written 1. The grammar below accepts words. A derivation is a tree explaining how the word was produced. If you know only the number of leaves or the length of the word, can you recover the tree?

Scope. The tape model verifies local updates only. The finite-state argument treats arbitrary deterministic transitions and acceptance predicates.
-/

/-!
### 13.1 · Words, grammars and derivations

[Lesson in print](books/Discrete.pdf#page=252)

Scope. Balance requires every prefix to stay nonnegative and the final counter to vanish.
-/

namespace MathBooks.Discrete.S13_1

/-!
A word is a finite list of symbols. Concatenation joins two words and the empty word ε acts as an identity. A language is a set of words. A grammar describes how to build its members by production rules. Use false for an opening parenthesis and true for a closing one. Our grammar S → ε | (S) | SS generates expressions by nesting and joining. Lean stores a derivation as evidence of membership in an inductive predicate.

Read a rule from the right back to S to justify membership. A wrapped child gives one derivation and two neighboring children give another. To derive (()), start with ε and wrap it twice.
-/

inductive Balanced : List Bool → Prop where
  | empty : Balanced []
  | wrap {w} : Balanced w → Balanced (false :: (w ++ [true]))
  | join {u v} : Balanced u → Balanced v → Balanced (u ++ v)

/-!
Figure 13.1. Two ways to generate four symbols. A node records the length of its word.

Theorem · A length invariant

Every word derived by this grammar has length twice a natural number.

Proof. Induct on the derivation. The empty production contributes zero pairs. Wrapping a word of length 2k gives length 2k + 2, so the new witness is k + 1. Joining two derivations with witnesses i and j gives witness i + j because lengths add under concatenation.
-/

theorem evenSize {w : List Bool} (h : Balanced w) :
    ∃ k : Nat, w.length = 2 * k := by
  induction h with
  | empty => exact ⟨0, rfl⟩
  | wrap _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by simp only [List.length_cons, List.length_append,
      List.length_nil]; omega⟩
  | join _ _ iu iv =>
    obtain ⟨i, hi⟩ := iu
    obtain ⟨j, hj⟩ := iv
    exact ⟨i + j, by rw [List.length_append, hi, hj, Nat.mul_add]⟩

/-!
Example · Nested pairs

Give a derivation of the word (()).

Solution. Start at ε. One application of wrap yields (). The next application adds an outer pair, giving (()). In Lean the resulting lists reduce to the target by computation.
-/

theorem nested : Balanced [false, false, true, true] :=
  .wrap (.wrap .empty)

/-!
Exercise 13.1.1 · Two pairs side by side

Give a derivation of ()().

Hint. Build the one-pair word once and join two copies.
-/

/-!
Solution 13.1.1. Build the two copies of () by wrapping the empty word separately. Join the two results. The intermediate lists specify the split point, which is not uniquely determined by the output of concatenation.
-/

theorem adjacent : Balanced [false, true, false, true] := by
  have p : Balanced [false, true] := .wrap .empty
  exact Balanced.join p p

/-!
Exercise 13.1.2 · Ruling out a word

Show that the word (() cannot be derived.

Hint. Check the length before trying to invert the grammar rules.
-/

/-!
Solution 13.1.2. Assume a derivation exists and apply the length invariant. The input has length three, so the witness would satisfy 3 = 2k. No natural number has this property.
-/

theorem oddWord : ¬ Balanced [false, false, true] := by
  intro h
  obtain ⟨k, hk⟩ := evenSize h
  change 3 = 2 * k at hk
  omega

/-!
For a derivation ending with a wrap, induction provides one hypothesis. For a join it provides two. Consequently evenSize rules out every word of odd length, but it does not decide membership for a word of even length.

The word )( has length two. Which prefix prevents it from having a derivation? Its very first symbol closes a pair that has not been opened. We need to track a quantity that sees order.

Takeaway. The induction variable here is a derivation. Joining may introduce two subderivations even when a word itself has only one head and tail. The grammar determines the proof shape.
-/

/-!
Workshop · From a balance test to a derivation

Keep a counter of unmatched openings. Reading an opening increases the counter. Reading a close at zero fails immediately. At the end return the remaining counter. Starting at zero, success with result zero expresses both requirements at once. The scan never went below zero and the total balance is zero.
-/

/-!
Figure 13.1a. A failed operation differs from a successful scan with unmatched openings.
-/

def scan : List Bool → Nat → Option Nat
  | [], h => some h
  | false :: w, h => scan w (h + 1)
  | true :: _, 0 => none
  | true :: w, h+1 => scan w h

/-!
Lemma · A balanced prefix

Reading any derivable word before a suffix has the same effect as reading the suffix alone, at any starting height.

Proof. Induct on the derivation. An empty prefix changes nothing. After an opening, the wrapped word can be skipped at the higher counter by induction. Its closing symbol removes the extra unit. For a join, skip the first and then the second word.
-/

theorem skip {u : List Bool} (h : Balanced u) (w : List Bool) (k : Nat) :
    scan (u ++ w) k = scan w k := by
  induction h generalizing w k with
  | empty => rfl
  | wrap _ ih => simp only [List.cons_append, List.append_assoc,
      List.nil_append, scan, ih]
  | join _ _ iu iv => rw [List.append_assoc, iu, iv]

/-!
Work backwards from the outstanding obligations. At height zero a completion must itself be balanced. At height k + 1 a completion starts with a balanced segment u, then supplies a close for the top obligation and finishes with a completion from k. At height one, the suffix ()) works. Its initial () leaves the stack unchanged. The last ) discharges the one outstanding opening and ε completes height zero.
-/

def Completion : Nat → List Bool → Prop
  | 0, w => Balanced w
  | k+1, w => ∃ u v, Balanced u ∧ w = u ++ true :: v ∧ Completion k v

/-!
In skip the height k and the suffix w are both arbitrary. Inside a wrap, the child starts one level higher and its suffix now includes the matching close. Fixing either variable in advance would exclude precisely that call.

Lemma · Prefixing a completion

A balanced prefix followed by a completion is a completion from the same height.

Proof. At height zero join the two balanced derivations. At a positive height combine the prefix with the initial balanced segment. The distinguished closing symbol and all later symbols stay in place.
-/

theorem prefixCompletion {u w : List Bool} {k : Nat}
    (hu : Balanced u) (hw : Completion k w) : Completion k (u ++ w) := by
  cases k with
  | zero => exact Balanced.join hu hw
  | succ k =>
    obtain ⟨a, b, ha, rfl, hb⟩ := hw
    exact ⟨u ++ a, b, .join hu ha, (List.append_assoc ..).symm, hb⟩

/-!
Lemma · Rebuilding a parse

A scan ending at zero from height k gives a completion from height k.

Proof. Induct on the word, keeping the initial height arbitrary. An empty word can only succeed from zero. A closing symbol requires positive height, and the empty word serves as its initial balanced segment. After an opening, induction supplies a completion at the next height. Its distinguished close matches this opening. Wrap the intervening segment, then prefix that balanced word to the rest of the completion.
-/

theorem parse {w : List Bool} {k : Nat} (h : scan w k = some 0) :
    Completion k w := by
  induction w generalizing k with
  | nil =>
    have : k = 0 := Option.some.inj h
    subst k
    exact Balanced.empty
  | cons bit w ih =>
    cases bit with
    | true =>
      cases k with
      | zero => contradiction
      | succ k => exact ⟨[], w, .empty, rfl, ih (k := k) h⟩
    | false =>
      obtain ⟨a, b, ha, rfl, hb⟩ := ih (k := k+1) h
      simpa only [List.cons_append, List.append_assoc, List.nil_append]
        using prefixCompletion (Balanced.wrap ha) hb

/-!
Theorem · The balance test is exact

A word belongs to the grammar if and only if its scan from zero returns zero.

Proof. Skip a derivable word before the empty suffix. In the converse direction a successful scan gives a completion from zero, which by definition is a grammar derivation.
-/

theorem exactScan (w : List Bool) : Balanced w ↔ scan w 0 = some 0 := by
  constructor
  · intro h
    simpa [scan] using skip h [] 0
  · intro h
    exact parse h

/-!
Figure 13.1b. The two directions need different starting evidence.

Example · Two different failures

Why do the words )( and (( both fail although the first has total balance zero and the second never goes negative?

Solution. The first close tries to lower a zero counter, so the scan fails. The second word finishes successfully with two unmatched openings. Neither result is the required zero.
-/

theorem failureModes :
    scan [true, false] 0 = none ∧ scan [false, false] 0 = some 2 :=
  ⟨rfl, rfl⟩

/-!
Example · An even word outside the grammar

Show that the reversed pair has even length but cannot be derived.

Solution. Its length is two. If there were a derivation, exactScan would return some 0. Evaluation of the first step gives none instead.
-/

theorem reversePair :
    [true, false].length = 2 ∧ ¬ Balanced [true, false] := by
  refine ⟨rfl, ?_⟩
  intro h
  have c := (exactScan _).mp h
  change none = some (0 : Nat) at c
  contradiction

end MathBooks.Discrete.S13_1

/-!
### 13.2 · A transducer that remembers one bit

[Lesson in print](books/Discrete.pdf#page=258)

Scope. Decoding needs the same initial memory as encoding. Length alone cannot recover it.
-/

namespace MathBooks.Discrete.S13_2

/-!
A Mealy machine emits a symbol as each input arrives. Its output depends on the state before the transition and on the incoming symbol. Consider an edge detector. Its state is the preceding bit, its new state is the current bit, and it emits true exactly when the two differ. At the start we must supply an initial preceding bit. The empty input produces no output.

A zero output says the input equals the previous bit, and a one says it differs. Starting with a known bit resolves that choice. Without the starting state the same change sequence can describe two different words.
-/

/-!
Figure 13.2. Start both memories at zero. The recovered bit becomes the next memory in both runs.
-/

def changes : Bool → List Bool → List Bool
  | _, [] => []
  | p, x :: xs => (p ^^ x) :: changes x xs
def undo : Bool → List Bool → List Bool
  | _, [] => []
  | p, d :: ds => (p ^^ d) :: undo (p ^^ d) ds

/-!
Theorem · Reconstructing a signal

For every initial state p and input word w, applying undo to changes p w with the same p recovers w.

Proof. At a nonempty input, undo receives d = p XOR x. The equation p XOR (p XOR x) = x holds on all four pairs, so the first bit is restored. Both machines now use x for the remaining word. Apply induction with this new starting state. On the empty input both machines return the empty word.
-/

theorem roundTrip (w : List Bool) (p : Bool) :
    undo p (changes p w) = w := by
  induction w generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have h : (p ^^ (p ^^ x)) = x := by cases p <;> cases x <;> rfl
    rw [changes, undo, h, ih]

/-!
Example · Tracing a run

Start at false and feed the word 0110. What is emitted?

Solution. The input stays low, rises, stays high, then falls. Mark the changes by one and the other positions by zero. The result is 0101.
-/

theorem traceSignal :
    changes false [false,true,true,false] = [false,true,false,true] :=
  rfl

/-!
A length guarantee comes first. Each input bit creates one flag, so even the empty signal has the prescribed output length. This does not identify the initial memory.
-/

/-!
Exercise 13.2.1 · No lost positions

Prove that the output and input have the same length for every starting state.

Hint. Each recursive step consumes one input and emits how many outputs?
-/

/-!
Solution 13.2.1. Both empty lists have length zero. Each transition adds one output bit and consumes one input bit. By induction on the remaining input, lengths match after that transition at the new starting state.
-/

theorem lengthLaw (w : List Bool) (p : Bool) :
    (changes p w).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons x xs ih => rw [changes, List.length_cons, ih, List.length_cons]

/-!
Exercise 13.2.2 · Unknown initial state

Exhibit different inputs with identical outputs when the starting state can differ.

Hint. Choose a one-bit word that agrees with its own starting state, then change both.
-/

/-!
Solution 13.2.2. Take a single zero following zero and a single one following one. Neither changes, so both output a single zero. The inputs differ in their only position. The reconstruction theorem needs a common initial state.
-/

theorem ambiguity :
    changes false [false] = changes true [true] ∧
    [false] ≠ [true] := by decide

/-!
Decode the flags 0101 twice. A decoder initialized at zero produces 0110. One initialized at one produces 1001. They disagree at every position. A recognizer fixes a start state for a different purpose, to define a single answer for each input.

Takeaway. A transducer may be reversible given its initial state while the raw output alone is ambiguous. Include that state in the specification of any decoding interface.
-/

/-!
Example · Two decodings of four changes

Check both initializations on the word of flags 0101.

Solution. The first and third flags hold the previous bit. The second and fourth toggle it. The two trajectories remain complementary.
-/

theorem seedMatters :
    undo false [false,true,false,true] = [false,true,true,false] ∧
    undo true [false,true,false,true] = [true,false,false,true] :=
  ⟨rfl, rfl⟩

/-!
Theorem · Uniqueness with a shared seed

Fix p. Equal change sequences imply equal input words.

Proof. Apply undo with initial bit p to both outputs. Use the recovery law on both sides of the resulting equality.
-/

theorem recoverUnique (p : Bool) (u v : List Bool)
    (h : changes p u = changes p v) : u = v := by
  simpa only [roundTrip] using congrArg (undo p) h

end MathBooks.Discrete.S13_2

/-!
### 13.3 · Recognizers and concatenation

[Lesson in print](books/Discrete.pdf#page=261)

Scope. The second word starts in the state reached after the first word.
-/

namespace MathBooks.Discrete.S13_3

/-!
A deterministic finite automaton has a finite state set, an initial state, a transition for each state and input symbol, and a set of accepting states. Each symbol updates the state without producing an output word. Acceptance depends on the final state. We first define execution for an arbitrary state type Q. The theorem needs no finiteness assumption and therefore also applies to every finite automaton.

A left fold returns the initial state on an empty list. On a head and tail it updates the state once before processing the tail. This is why a machine can pause after any prefix and resume from one state.
-/

def run {Q A : Type} (step : Q → A → Q) (q : Q) (w : List A) :=
  w.foldl step q
def toggle (q a : Bool) := q ^^ a

/-!
Lemma · The concatenation law

Running uv from q has the same result as first running u from q, then running v from that intermediate state.

Proof. Induct on u. At ε both computations run v from q. If u starts with a, the first transition sends q to step q a on both sides. Apply the induction hypothesis to the tail from that state. This is precisely the standard fold-left concatenation identity.
-/

theorem splitRun {Q A : Type} (s : Q → A → Q) (q : Q)
    (u v : List A) : run s q (u ++ v) = run s (run s q u) v :=
  List.foldl_append

/-!
Figure 13.3. The left fold processes the prefix first. An empty suffix performs no step.

The machine can pause exactly at the boundary. The entire prefix has been replaced by its state. Start the second fold there.

Example · A two-state run

Use toggle from false and accept at true. Does 1011 pass?

Solution. The states after the four symbols are true, true, false and true. Each one flips the state and zero leaves it alone. The terminal state is accepting.
-/

theorem oddTrace : run toggle false [true,false,true,true] = true :=
  rfl

/-!
Exercise 13.3.1 · An invisible prefix

Show that any two consecutive ones at the beginning of a word may be removed without changing the ending state of toggle.

Hint. Compute two toggles from each possible starting bit before processing the suffix.
-/

/-!
Solution 13.3.1. The pair sends false to true and back, or true to false and back. Thus the original state is restored before the rest of the input is read. The suffix is arbitrary.
-/

theorem erasePair (q : Bool) (v : List Bool) :
    run toggle q (true :: true :: v) = run toggle q v := by
  cases q <;> rfl

/-!
Exercise 13.3.2 · Indistinguishable futures

If two prefixes take a deterministic machine from the same start to equal states, show that adding any common suffix preserves equality.

Hint. Split each run at the common suffix and rewrite the intermediate states.
-/

/-!
Solution 13.3.2. Split each combined run at the boundary before the suffix. By hypothesis their intermediate states coincide. Substitution makes the two remaining executions identical.
-/

theorem sameFuture {Q A : Type} (s : Q → A → Q) (q : Q)
    (u v w : List A) (h : run s q u = run s q v) :
    run s q (u ++ w) = run s q (v ++ w) := by
  rw [splitRun, splitRun, h]

/-!
Compare the prefixes ε and 11 in the toggle machine from false. Both end at false. Give each the suffix 1. They now both end at true and agree under every acceptance predicate. Agreement under just one test need not identify states. A test accepting all states cannot tell false from true.

Finding a distinguishing suffix. Start the toggle machine at false and compare the empty prefix with the prefix 1. Appending a common 1 produces the words 1 and 11, ending at true and false respectively. The prefixes must already have led to different states.

Takeaway. To prove that two prefixes require different states, find one suffix on which their acceptance differs. This is the contrapositive of indistinguishability, and it drives lower bounds on state counts.
-/

/-!
Lemma · Agreement after every continuation

If two prefixes reach the same state, prove that any fixed acceptance predicate gives the same answer after every common suffix.

Proof. The split law makes the terminal states equal. Substitution under the predicate gives the equivalence.
-/

theorem observable {Q A : Type} (s : Q → A → Q) (q : Q)
    (u v : List A) (h : run s q u = run s q v) (P : Q → Prop) :
    ∀ w, P (run s q (u ++ w)) ↔ P (run s q (v ++ w)) := by
  intro w
  rw [sameFuture s q u v w h]

end MathBooks.Discrete.S13_3

/-!
### 13.4 · Combining language recognizers

[Lesson in print](books/Discrete.pdf#page=263)

Scope. Both components consume the same input. Acceptance depends on the chosen predicate.
-/

namespace MathBooks.Discrete.S13_4

/-!
A language over A can be represented by a predicate on lists of A. For two deterministic recognizers, run both on the same word and store the pair of current states. The resulting product machine can recognize an intersection by accepting when both coordinates accept. Changing only that final test gives a union. We verify the central fact that makes this construction work for every word.

Two finite machines with m and n states have at most mn reachable state pairs. Some pairs may be unreachable. The choice between union and intersection changes only which final pairs are accepted.
-/

variable {Q R A : Type}
def pairStep (s : Q → A → Q) (t : R → A → R)
    (p : Q × R) (a : A) := (s p.1 a, t p.2 a)
def parity (q a : Bool) := q ^^ a
def lastBit (_q a : Bool) := a

/-!
Theorem · Product simulation

The pair machine started at (q,r) ends in the pair of the separate final states for every input w.

Proof. On empty input all three runs keep their initial states. Assume the assertion holds for a tail and arbitrary starting states. On reading a, the first coordinate updates to s q a and the second to t r a. Apply the induction hypothesis from those states to settle the tail.
-/

theorem productRun (s : Q → A → Q) (t : R → A → R)
    (q : Q) (r : R) (w : List A) :
    w.foldl (pairStep s t) (q,r) = (w.foldl s q, w.foldl t r) := by
  induction w generalizing q r with
  | nil => rfl
  | cons a w ih => exact ih (s q a) (t r a)

/-!
Example · Two simultaneous tests

Start both bits at false. For input 1101, track the parity of ones and the last bit.

Figure 13.4. Read 1101. Only the final row determines acceptance.

Solution. Three ones give odd parity. The final symbol is one, so the second coordinate also ends at true. The pair satisfies the intersection test.
-/

theorem bothPass :
    [true,true,false,true].foldl (pairStep parity lastBit)
      (false,false) = (true,true) := rfl

/-!
Exercise 13.4.1 · Intersection

For state predicates P and T, show that testing both final coordinates is equivalent to acceptance by both separate machines.

Hint. Replace the final pair using the simulation theorem before inspecting either projection.
-/

/-!
Solution 13.4.1. Name the final pair p. The simulation theorem lets us replace p by the ordered pair of independent results. The two projections then reduce to those results, leaving the same conjunction on each side.
-/

theorem intersection (s : Q → A → Q) (t : R → A → R)
    (P : Q → Prop) (T : R → Prop) (q : Q) (r : R) (w : List A) :
    let p := w.foldl (pairStep s t) (q,r)
    P p.1 ∧ T p.2 ↔ P (w.foldl s q) ∧ T (w.foldl t r) := by
  rw [productRun]

/-!
Exercise 13.4.2 · Union

Prove the analogous recognition rule when either separate machine may accept.

Hint. Keep the transitions fixed and change only the final connective.
-/

/-!
Solution 13.4.2. The transition function and initial state stay fixed. Replace the final conjunction by a disjunction, apply the same simultaneous simulation, and reduce both projections. This includes the case where both machines accept. Only the final test changes. The induction proving the component simulations is identical.
-/

theorem unionRule (s : Q → A → Q) (t : R → A → R)
    (P : Q → Prop) (T : R → Prop) (q : Q) (r : R) (w : List A) :
    let p := w.foldl (pairStep s t) (q,r)
    P p.1 ∨ T p.2 ↔ P (w.foldl s q) ∨ T (w.foldl t r) := by
  rw [productRun]

/-!
On empty input the second coordinate has no last symbol to report. Both coordinates keep their specified initial values.

One transition, two languages. For input 11, the number of ones is even and the last bit is one. The parity and last-bit machine ends at (false,true), so union accepts while intersection rejects. Changing the final test leaves every transition and every intermediate state unchanged.

Takeaway. Finiteness matters when calling the product a finite automaton. If the component spaces have m and n states, the pair space has mn possibilities, some of which may never be reached.
-/

end MathBooks.Discrete.S13_4

/-!
### 13.5 · A local update on a tape

[Lesson in print](books/Discrete.pdf#page=266)

Scope. Write at the old head position. All other tape cells keep their earlier contents.
-/

namespace MathBooks.Discrete.S13_5

/-!
A Turing machine separates finite control from an unbounded tape. A transition reads the scanned symbol, writes a replacement, changes control state and moves the head. Model a two-way tape as a function from integers to bits, with false as blank. No tape boundary is needed. A configuration stores a tape and a head position. We focus on the tape part of a transition and verify that moving the head does not shift the stored data.

A full transition would first read the old cell and choose the action using its control state. Here tick receives that choice as data. It writes at the old position before moving. If the head returns later, this write persists until another action overwrites it.
-/

structure Config where
  tape : Int → Bool
  head : Int
def tick (c : Config) (b : Bool) (right : Bool) : Config :=
  ⟨fun i => if i = c.head then b else c.tape i,
   if right then c.head + 1 else c.head - 1⟩

/-!
Theorem · A local write

For either direction, a tick stores b at the previous head position and leaves every other cell unchanged.

Proof. Evaluate the new tape at the old coordinate. Equality of that index with itself selects the new symbol. At any coordinate i different from that head, the conditional uses the old tape value instead. This accounts for every integer index at once.
-/

theorem locality (c : Config) (b d : Bool) :
    (tick c b d).tape c.head = b ∧
    ∀ i, i ≠ c.head → (tick c b d).tape i = c.tape i := by
  constructor
  · simp [tick]
  · intro i h
    simp [tick, h]

/-!
Figure 13.5. The marked head changes coordinate while the written cell stays at zero.

Example · Crossing zero

Begin on a blank tape at zero. Write true and move left. Verify the new position and the symbols at zero and at the new position.

Solution. The head reaches −1. The old coordinate zero stores true, while −1 retains the original blank. A natural-number head would fail to represent this move.
-/

theorem leftStep :
    let c := tick ⟨fun _ => false, 0⟩ true false
    c.head = -1 ∧ c.tape 0 = true ∧ c.tape (-1) = false := by
  decide

/-!
Exercise 13.5.1 · Returning to the origin

Prove that a right tick followed by a left tick restores the initial head position for arbitrary writes.

Hint. Track the integer coordinate separately from both stored bits.
-/

/-!
Distinguish three roles. The old head marks the updated cell, the new head selects the next read and an arbitrary different coordinate is protected by locality.
-/

/-!
Solution 13.5.1. The positions advance from h to h + 1 to (h + 1) − 1. Integer cancellation returns h. Neither the old tape nor the written bits enter this coordinate calculation.
-/

theorem headBack (c : Config) (a b : Bool) :
    (tick (tick c a true) b false).head = c.head := by
  simp [tick]

/-!
Exercise 13.5.2 · Remembering the first write

In this two-step run, prove that the symbol written first survives at the original position.

Hint. Which cell is scanned after the first move and before the second write? Compare that cell with the original location.
-/

/-!
Solution 13.5.2. The second write targets h + 1, which differs from h. Apply locality at the second step to reduce the cell value to its value after the first step. The first clause of locality then returns a.
-/

theorem survives (c : Config) (a b : Bool) :
    (tick (tick c a true) b false).tape c.head = a := by
  have h : c.head ≠ (tick c a true).head := by
    simp [tick]
    omega
  rw [(locality _ b false).2 _ h, (locality c a true).1]

/-!
Writing before moving. Before the transition, cells −1,0,1 are all blank. Writing true at zero and moving left leaves their contents false,true,false. The head now reads the blank at −1. The model describes this tape operation separately from any control rule that chooses it.

Returning to a changed tape. Begin on a blank tape at zero. Write true, move right, write false and move left. The head returns to zero, where the first true bit still remains. The second write affected only cell one, so equality of head positions does not imply equality of tapes.

Takeaway. A transition theorem describes one operation on an arbitrary tape. Termination of a machine requires another argument about the control states and how successive configurations evolve.
-/

end MathBooks.Discrete.S13_5

/-!
### 13.R · Why a fixed memory cannot count unboundedly

[Lesson in print](books/Discrete.pdf#page=269)

Scope. The suffix may depend on the two prefixes. Both runs must read the very same suffix.
-/

namespace MathBooks.Discrete.S13_R

/-!
Consider a recognizer for words with equally many zeros and ones, regardless of order. Feed it a prefix consisting entirely of zeros. How much does it need to remember? A suffix containing only ones can test the exact number of preceding zeros. For a correct machine, prefixes of zeros of different lengths must lead to different states. This gives a lower bound independent of any particular transition table.

In contrast to an unbounded tape, the machine now has a bounded list of possible states. Fix its transition, initial state and acceptance rule first. Then seek an input on which it fails. For n states test the n + 1 prefixes with lengths 0 through n. In §E.4 we justify why two of these states must coincide.
-/

/-!
Figure 13.R. A common suffix gives 0011 and 00011. A collision makes their required opposite verdicts impossible.
-/

def zeros (i : Nat) := List.replicate i false
def ones (i : Nat) := List.replicate i true
def EqualCounts (w : List Bool) := w.count false = w.count true
def Recognizes {Q : Type} (s : Q → Bool → Q) (q : Q)
    (P : Q → Prop) := ∀ w, P (w.foldl s q) ↔ EqualCounts w

/-!
Lemma · A family of distinguishing suffixes

A block of i zeros followed by a block of j ones has equal counts exactly when i = j.

Proof. Counts add across concatenation. The zero block contributes i to the count of false and nothing to the count of true. The one block contributes exactly the reverse, with j as its size. The condition reduces to i = j, even when either block is empty.
-/

theorem blocks (i j : Nat) :
    EqualCounts (zeros i ++ ones j) ↔ i = j := by
  simp [EqualCounts, zeros, ones, List.count_append, List.count_replicate]

/-!
Example · A separating word

Show that a suffix of four ones distinguishes prefixes of four and six zeros.

Solution. Four zeros followed by four ones has balanced counts. Six zeros followed by the same four ones leaves two unmatched zeros. Apply both directions of the block theorem to obtain the positive and negative verdicts.
-/

theorem distinction : EqualCounts (zeros 4 ++ ones 4) ∧
    ¬ EqualCounts (zeros 6 ++ ones 4) := by
  rw [blocks, blocks]
  decide

/-!
Exercise 13.R.1 · Distinct prefix states

Suppose the recognizer is correct on every word. Prove that equal states after i and j zeros imply i = j.

Hint. Append exactly i ones to both prefixes. Which of the two completed words can pass?
-/

/-!
Solution 13.R.1. Append i ones to both prefixes. The first extended word is accepted by the block theorem. Equal intermediate states make both final states equal by the fold law. The second word is therefore accepted too. Correctness translates this back to j = i, which we reverse.
-/

theorem separate {Q : Type} (s : Q → Bool → Q) (q : Q)
    (P : Q → Prop) (h : Recognizes s q P) (i j : Nat)
    (e : (zeros i).foldl s q = (zeros j).foldl s q) : i = j := by
  have a := (h _).mpr ((blocks i i).mpr rfl)
  rw [List.foldl_append, e, ← List.foldl_append] at a
  exact ((blocks j i).mp ((h _).mp a)).symm

/-!
Exercise 13.R.2 · An explicit finiteness condition

Assume the repetition property that every map from Nat to Q identifies two distinct inputs. Prove that no machine on Q recognizes EqualCounts. Section E.4 supplies the finite counting principle for labeled states.

Hint. Apply the assumed repetition property to the state after n zeros.
-/

/-!
Solution 13.R.2. Use the assumed collision property on the function sending i to the state after i zeros. It returns distinct numbers i and j with equal prefix states. The previous exercise forces them equal, contradicting their distinctness. This is the pigeonhole formulation of finiteness.
-/

theorem noMachine {Q : Type}
    (finiteQ : ∀ f : Nat → Q, ∃ i j, i ≠ j ∧ f i = f j)
    (s : Q → Bool → Q) (q : Q) (P : Q → Prop) :
    ¬ Recognizes s q P := by
  intro h
  obtain ⟨i, j, ne, e⟩ := finiteQ (fun i => (zeros i).foldl s q)
  exact ne (separate s q P h i j e)

/-!
As a parenthesis word, 10 is )( and fails immediately. As an equal-count word it passes. Order is irrelevant to this second test. To refute a machine claimed correct on every input we may restrict attention to a family that is easy to count.

The common continuation is essential. Even identical states can lead to different answers on different continuations. If 00 and 000 shared a state, the suffix 11 would force agreement on 0011 and 00011. Those words contain respectively two and three zeros but both contain two ones.

Takeaway. Any two distinct prefixes consisting entirely of zeros can be distinguished. The suffix depends on the pair. This rules out perfect recognition once a collision is known. Section E.6 uses the first n + 1 such prefixes to prove a sharper result. For each n-state machine, shortError gives a mistaken word of length strictly less than 2n.
-/

/-!
Figure 13.Ra. There are n available states and n + 1 arrivals. The repeated slot q identifies the two test prefixes.

Example · Two different prefixes with the same future

Can every two different words be distinguished by adding a common suffix?

Solution. No. The prefixes 01 and 10 each contribute one of each symbol. A common suffix increases their two counts by the same amounts, so both completed words pass the equal-count test together or both fail.
-/

theorem sameFuture (w : List Bool) :
    EqualCounts ([false, true] ++ w) ↔ EqualCounts ([true, false] ++ w) := by
  simp [EqualCounts]

/-!
Example · The distinguishing test on two prefixes

Does appending 11 distinguish 00 from 000?

Solution. The equal-count criterion reduces respectively to 2 = 2 and 3 = 2. Thus a machine merging those prefixes must err on at least one completion.
-/

theorem sharedTest :
    EqualCounts (zeros 2 ++ ones 2) ∧ ¬ EqualCounts (zeros 3 ++ ones 2) := by
  rw [blocks, blocks]
  decide

end MathBooks.Discrete.S13_R

/-!
## 14. Mathematical toolkit

[Read in the PDF](books/Discrete.pdf#page=273)

Prerequisites. Read each entry where it is first needed. A accompanies 1.7, B accompanies 3.R and C accompanies 4.2.

These three appendices isolate the order laws behind cancellation, the exact meaning of a binary logarithm, and the connection between loop pseudocode and a recursive program.

Use A with §1.7 to check cancellation, B with §3.R to compare a search budget and a digit count, and C with §4.2 to interpret a register. The drawing previews C. The change in seed will account for the difference between the two final states.

Scope. The logarithm interval concerns positive naturals. The register reads the most significant digit first.
-/

/-!
### A · Order, arithmetic and assumptions

[Lesson in print](books/Discrete.pdf#page=273)

Scope. Truncated subtraction need not preserve strict order on the natural numbers.
-/

namespace MathBooks.Discrete.SA

/-!
Real arithmetic often relies on a few explicit laws. For example, adding the same number on both sides preserves strict order, and a strict inequality rules out equality. Natural numbers satisfy those laws too, although subtraction behaves differently. Instead of assuming an entire theory of the real numbers, we first isolate the order properties needed to prove cancellation. Our abstract type X carries a comparison lt, a totality condition and a map f that preserves strict comparisons.

Strict order preservation separates distinct comparable inputs. If their images were equal, an image would be strictly below itself. These are precisely the assumptions required by the cancellation argument.
-/

variable {X : Type}
def StrictMap (lt : X → X → Prop) (f : X → X) : Prop :=
  ∀ x y, lt x y → lt (f x) (f y)

/-!
Theorem · Cancellation from order

Assume distinct points are comparable in at least one direction, no point is strictly below itself, and f preserves strict comparisons. Then f is injective.

Proof. Assume that f x = f y for distinct source points. In the branch x < y, preservation gives f x < f y in the target. Substitution gives f y < f y. In the branch y < x we get f y < f x and the same impossible self-comparison. Comparability was needed at the source and irreflexivity at the target.
-/

theorem cancel (lt : X → X → Prop) (f : X → X)
    (cmp : ∀ x y, x ≠ y → lt x y ∨ lt y x)
    (irr : ∀ x, ¬ lt x x) (hf : StrictMap lt f)
    (x y : X) (h : f x = f y) : x = y := by
  apply Classical.byContradiction
  intro ne
  rcases cmp x y ne with p | p
  · have u := hf x y p
    rw [h] at u
    exact irr _ u
  · have u := hf y x p
    rw [h] at u
    exact irr _ u

/-!
Example · A positive scaling

Show that the function n ↦ 3n + 2 on natural numbers preserves strict order.

Solution. From x < y we have x + 1 ≤ y. Multiply by three and add two to both sides. The gap between the images is at least three, and in particular positive.
-/

theorem scale : StrictMap Nat.lt (fun x => 3*x + 2) := by
  intro x y h
  change x < y at h
  change 3*x + 2 < 3*y + 2
  omega

/-!
Exercise A.1 · Cancel an offset

Deduce that x + k = y + k implies x = y for natural numbers.

Hint. Use addition of a fixed k as the strictly increasing map.
-/

/-!
Solution A.1. Apply the abstract theorem to the map sending t to t + k. Distinct naturals are comparable, none is below itself, and adding a fixed number preserves strict comparison. The stated equality then gives the desired conclusion.
-/

theorem offset (x y k : Nat) (e : x+k = y+k) : x = y := by
  apply cancel (· < ·) (fun n : Nat => n+k) _ _ _ x y e
  · intros; omega
  · intros; omega
  · intro a b h
    change a+k < b+k
    omega

/-!
Exercise A.2 · Subtraction at the boundary

Find distinct natural numbers with equal results after subtracting two.

Hint. Choose two different inputs at or below two.
-/

/-!
Solution A.2. Choose zero and one. Their differences from two would be negative in the integers. Natural subtraction truncates both results to zero. This supplies a specific failure of injectivity.
-/

theorem truncated :
    ∃ x y : Nat, x ≠ y ∧ x - 2 = y - 2 :=
  ⟨0, 1, by decide, rfl⟩

/-!
Which law fails? On the naturals a constant map sends the comparable points 0 and 1 to equal values. It violates strict preservation. By contrast addition of a fixed offset preserves the comparison.

What cancellation requires. On a two-element set with no strict comparisons, a constant function preserves every strict comparison vacuously. It is still unable to distinguish the two inputs. Comparability of distinct inputs supplies the step that rules this out, and irreflexivity rules out a strict comparison of equal images.

Try subtraction of one. Although 0 < 1, the outputs are 0 and 0. Which restriction restores the strict comparison? Require the smaller input to be at least the amount subtracted. Adding that amount back recovers both inputs.

Takeaway. An abstract law is a hypothesis passed to a theorem. The concrete instance must supply evidence for it. No assumption about completeness of the real numbers is needed for cancellation.
-/

/-!
Example · A constant on comparable inputs

Check directly that the constant zero map on the naturals fails to preserve strict order.

Solution. Apply the proposed law to zero and one. Its conclusion is the false comparison 0 < 0.
-/

theorem flat : ¬ StrictMap Nat.lt (fun _ => 0) := by
  intro h
  exact Nat.lt_irrefl 0 (h 0 1 (Nat.zero_lt_succ 0))

/-!
Theorem · The threshold for subtracting

For natural x < y, subtracting k preserves this strict comparison exactly when k < y.

Proof. If y is at most k then both results are zero. Otherwise y − k is positive. If x is below k, compare with zero. If x is at least k, adding k back makes the desired inequality equivalent to the original one.
-/

theorem threshold (k x y : Nat) (h : x < y) :
    x - k < y - k ↔ k < y := by omega

end MathBooks.Discrete.SA

/-!
### B · Powers and integer logarithms

[Lesson in print](books/Discrete.pdf#page=277)

Scope. The power interval requires a positive argument. The value at zero is a convention.
-/

namespace MathBooks.Discrete.SB

/-!
For positive n, its integer logarithm to base two is the unique k with 2ᵏ ≤ n < 2ᵏ⁺¹. Think of k as the highest occupied position, starting at zero. A binary representation therefore needs k + 1 digits. There are two choices at each of w positions and hence 2ʷ different messages.

The integers 7, 8 and 9 have binary lengths 3, 4 and 4. Eight possible values numbered zero through seven require three bits, yet the value eight itself needs a fourth. This distinguishes counting alternatives from representing a largest value.
-/

/-!
Figure B. Bit length changes at a power of two.
-/

/-!
Theorem · The unique binary interval

For every positive natural n and every k, the equality n.log2 = k holds exactly when 2ᵏ ≤ n < 2ᵏ⁺¹.

Proof. The forward implication is the pair of standard bounds on the floor logarithm. For the reverse implication the upper inequality gives log₂ n < k + 1. If log₂ n were below k, we would have n < 2ᵏ, contradicting the lower inequality. Only k itself remains.
-/

theorem interval (n k : Nat) (h : n ≠ 0) :
    n.log2 = k ↔ 2^k ≤ n ∧ n < 2^(k+1) := by
  constructor
  · rintro rfl
    exact ⟨Nat.log2_self_le h, Nat.lt_log2_self⟩
  · rintro ⟨lo, hi⟩
    have hu := (Nat.log2_lt h).mpr hi
    have hl : ¬ n.log2 < k := fun e =>
      Nat.not_lt_of_ge lo ((Nat.log2_lt h).mp e)
    omega

/-!
Warning about zero. Nat.log2 0 evaluates to zero so the function is defined everywhere. The supposed lower bound 1 ≤ 0 is false. Doubling zero keeps the index zero, whereas increasing the index by one gives one. Keep the nonzero assumption in both theorems.

Example · A boundary crossing

Compute the integer logarithms of 1,023 and 1,024.

Solution. The first number is in the interval from 512 inclusive to 1,024 exclusive. The next is exactly the left endpoint of the following interval. Thus the results are nine and ten.
-/

theorem crossing : Nat.log2 1023 = 9 ∧ Nat.log2 1024 = 10 :=
  by decide

/-!
Exercise B.1 · Doubling

Show that doubling a positive integer increases its floor logarithm by exactly one.

Hint. Multiply both ends of the defining half-open interval by two.
-/

/-!
Solution B.1. Double both inequalities of the interval containing n. Their endpoints become the next two powers of two. Use the reverse implication of the interval theorem at 2n to identify its logarithm.
-/

theorem double (n : Nat) (hn : n ≠ 0) :
    (2*n).log2 = n.log2 + 1 := by
  apply (interval _ _ (by omega)).mpr
  have h := (interval n n.log2 hn).mp rfl
  rw [Nat.pow_succ 2 (n.log2+1), Nat.pow_succ 2 n.log2]
  omega

/-!
Exercise B.2 · Bit budget

Prove that a positive integer n satisfies n < 2ʷ exactly when its binary length log₂ n + 1 is at most w.

Hint. The highest occupied position is numbered from zero. How many positions does that require?
-/

/-!
Solution B.2. The capacity inequality is equivalent to log₂ n < w by the strict comparison rule. For natural numbers that is exactly the successor inequality log₂ n + 1 ≤ w. The statement even handles a zero-bit budget, for which both conditions fail.
-/

theorem fits (n w : Nat) (hn : n ≠ 0) :
    n < 2^w ↔ n.log2 + 1 ≤ w :=
  (Nat.log2_lt hn).symm

/-!
The ten ones in 1111111111 represent 1023. Adding one carries through all ten positions to produce 10000000000. Its only occupied position is 10. A question about indexing 1024 possibilities has a different answer from a question about storing 1024 itself.

Figure Ba. Two different questions about 1024.

A budget of zero bits. The empty bit string represents zero, so a zero-bit budget accommodates no positive number. With one bit the largest value is one, and with two it is three. In general the first excluded value is two raised to the available width.

Takeaway. The largest unsigned value with w bits is 2ʷ − 1. The factor of two separating neighboring powers explains why one more bit doubles the number of representable words.
-/

/-!
Example · The two budgets

Certify the boundary at zero and both bit budgets.

Solution. At zero evaluation contradicts the successor law. At ten bits the capacity is 1024, so 1023 is the last admissible label. Doubling the capacity accommodates 1024.
-/

theorem budgets :
    (2*0 : Nat).log2 ≠ (0 : Nat).log2 + 1 ∧
    1023 < 2^10 ∧ ¬ 1024 < 2^10 ∧ 1024 < 2^11 := by decide

end MathBooks.Discrete.SB

/-!
### C · From pseudocode to recursion

[Lesson in print](books/Discrete.pdf#page=280)

Scope. The high-first register retains a scaled contribution from its initial seed.
-/

namespace MathBooks.Discrete.SC

/-!
Consider a loop over a list of instructions. Start with a natural register r. For each bit b, double r and add one when b is true. Return r after the final bit. A recursive function implements the instruction stream with a parameter for the current register. Each recursive call consumes one bit. This process reads a binary numeral from its most significant end, reversing the input convention of Section 4.2.

After the first bit, the recursive call begins at 2r + d. For the reference run from zero it begins at d. Thus the proof must work at two different initial values, even though the remaining list of instructions is identical.
-/

def run : List Bool → Nat → Nat
  | [], r => r
  | b :: bs, r => run bs (2*r + if b then 1 else 0)

/-!
Lemma · A register invariant

For any word w and register r, execution returns (2^length(w)) · r + run(w, 0).

Proof. On empty input the register is unchanged. For a head bit b, put d equal to its value. Applying the induction hypothesis to the tail with initial values 2r + d and d gives two expressions with a common tail contribution. Distribute the tail power across the sum and collect its factor two to obtain the power for the longer list.
-/

theorem affine (w : List Bool) (r : Nat) :
    run w r = 2^w.length * r + run w 0 := by
  induction w generalizing r with
  | nil => simp [run]
  | cons b bs ih =>
    rw [run, run, ih (2*r + _), ih (2*0 + _), List.length_cons,
        Nat.pow_succ, Nat.mul_add]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_assoc, Nat.add_assoc]

/-!
Figure C. Follow 101 from the high end as in the preview. The difference doubles at each step.

Example · Trace from a nonzero seed

Start at three and feed the word 101. Find the final register.

Solution. The intermediate states are seven after the first one, fourteen after the zero, then twenty-nine. The formula agrees since 8·3 + 5 = 29.
-/

theorem traceSeed : run [true,false,true] 3 = 29 := rfl

/-!
Exercise C.1 · Pause and resume

Show that pausing after a prefix and using its register to process the suffix gives the same final result as one unbroken run.

Hint. Generalize the initial register so induction can resume after the first bit.
-/

/-!
Solution C.1. Induct on the prefix. The empty prefix causes no register update. With a first bit present, both procedures begin with the same update. Apply the induction hypothesis to the remaining prefix at this new register.
-/

theorem resume (u v : List Bool) (r : Nat) :
    run (u ++ v) r = run v (run u r) := by
  induction u generalizing r with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, run, ih]

/-!
Exercise C.2 · Compose two numerals

Evaluate the concatenation of two bit strings starting at zero in terms of their separate values.

Hint. Apply the invariant to the suffix with the prefix result as its initial register.
-/

/-!
Solution C.2. First apply the pause law. The second word starts in a register holding the first word’s value. The invariant for the second word shifts that value by the length of the suffix and adds the suffix’s own value.
-/

theorem joinWords (u v : List Bool) :
    run (u ++ v) 0 = 2^v.length * run u 0 + run v 0 := by
  rw [resume, affine v (run u 0)]

/-!
Testing the digit order. A palindrome such as 101 conceals a reversed reading convention. Starting the register at zero and feeding 110 gives successive values 1,3,6. The low-bit-first interpretation of that same list gives three. Choosing unequal end bits makes this difference visible.

Split 101 into 10 and 1. The first run from zero gives 2. Feeding the remaining bit produces 2·2 + 1 = 5, the same result as the unbroken run. The multiplier is two to the length of the suffix. An empty suffix contributes factor one and value zero.

Takeaway. Keeping the register general allows us to reuse the same proof at every loop entry. Compare this with the stack and continuation parameters in the compiler of Chapter 5.
-/

/-!
Example · The empty suffix and the change of seed

Check the split of 101, the empty suffix for any register and the difference between seeds three and zero.

Solution. The prefix 10 gives two and the last bit doubles and adds one. On an empty list the defining equation returns the seed. The two initial states differ by three and the three updates multiply this difference by eight.
-/

theorem pauseData (r : Nat) :
    run [true,false,true] 0 = run [true] (run [true,false] 0) ∧
    run [] r = r ∧
    run [true,false,true] 3 = run [true,false,true] 0 + 24 :=
  ⟨rfl, rfl, rfl⟩

end MathBooks.Discrete.SC

/-!
## 15. Further proofs

[Read in the PDF](books/Discrete.pdf#page=283)

Prerequisites. For E.1 to E.3 use Chapters 4, 6 and 8. For E.4 to E.6 use Chapters 4, 5 and 13 and Appendix C.

We revisit primes, the binomial theorem and Fibonacci identities. Two final proofs connect earlier chapters by verifying a binary input conversion and bounding the length of a word that a finite machine misclassifies.

The final two arguments start from small lemmas about word order and state collisions. Each row in the opening guide identifies where to look when a step is unfamiliar.

Scope. For n states a starting state presupposes n positive. The short counterexample may depend on the machine.
-/

/-!
### E.1 · A prime beyond every bound

[Lesson in print](books/Discrete.pdf#page=283)

Scope. A prime divisor of the factorial successor suffices. The successor itself may be composite.
-/

namespace MathBooks.Discrete.SE_1

/-!
Could a list contain every prime? Euclid’s idea is to construct a number that leaves remainder one when divided by any prime on the proposed list. First we need a prime divisor of that new number. We use the definition from Section 4.3 with divisors ranging over all naturals. This gives the same test because a divisor of a positive number cannot exceed it. The factorial N! multiplies the positive integers through N, with 0! = 1.

Distinguish two tasks. It is easy to produce an integer larger than N. The challenge is to force one of its prime factors above N too. We will use a number that leaves remainder one on division by every integer from two through N.
-/

def PrimeN (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

/-!
Lemma · Existence of a prime divisor

Every natural number n ≥ 2 has a prime divisor.

Proof. Use strong induction on n. If the divisor condition holds, n itself is a witness. Otherwise choose a divisor d different from 1 and n. Because d divides a positive number, it is positive and at most n. The excluded endpoints leave 2 ≤ d < n. Apply induction to d and compose the two divisibility relations.
-/

theorem factor (n : Nat) (hn : 2 ≤ n) :
    ∃ p, PrimeN p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, h⟩, Nat.dvd_refl n⟩
    obtain ⟨d, bad⟩ := Classical.not_forall.mp h
    obtain ⟨hd, ne⟩ := Classical.not_imp.mp bad
    have pos := Nat.pos_of_dvd_of_pos hd (by omega)
    have le := Nat.le_of_dvd (by omega) hd
    obtain ⟨p, hp, pd⟩ := ih d (by omega) (by omega)
    exact ⟨p, hp, Nat.dvd_trans pd hd⟩

/-!
Figure E.1. One branch of strong induction on 12. Positivity excludes zero and bounds every divisor by the dividend.

Example · A composite surprise

Factor 6! + 1 into two factors larger than six.

Solution. The factorial equals 720. Adding one yields 721, and division by seven gives 103 with remainder zero. Both factors exceed six. The construction can succeed even when the new number is composite.
-/

theorem exampleSix :
    fac 6 + 1 = 7 * 103 ∧ 6 < 7 ∧ 6 < 103 := by decide

/-!
Exercise E.1.1 · One common multiple

Show simultaneously that N! is positive and every positive d ≤ N divides N!.

Hint. At the successor step separate the new largest divisor from all earlier divisors.
-/

/-!
Solution E.1.1. At zero the factorial is one and no d satisfies 0 < d ≤ 0. Multiplication by the next positive integer preserves positivity. That integer divides the product. For a smaller positive d compose the induction hypothesis with divisibility of the new product by the old factorial.
-/

theorem covers (n : Nat) :
    0 < fac n ∧ ∀ d, 0 < d → d ≤ n → d ∣ fac n := by
  induction n with
  | zero =>
    exact ⟨by decide, fun d hd h => by omega⟩
  | succ n ih =>
    rw [fac]
    refine ⟨Nat.mul_pos (Nat.succ_pos n) ih.1, ?_⟩
    intro d hd le
    by_cases eq : d = n+1
    · subst d
      exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih.2 d hd (by omega)) (Nat.dvd_mul_left _ _)

/-!
Figure E.1a. Positivity gives N! + 1 ≥ 2, so factor applies. Suppose its prime witness p is at most N.
-/

/-!
Exercise E.1.2 · Infinitely many primes

For every natural bound N, prove there exists a prime p > N.

Hint. Choose a prime factor of one more than the factorial. Could it divide the factorial as well?
-/

/-!
Solution E.1.2. Positivity gives N! + 1 ≥ 2, so choose a prime divisor p of this number. If p ≤ N, it also divides N!. It then divides their difference, one. That forces p = 1, contradicting primality. The prime exceeds the proposed bound, whatever its value.
-/

theorem beyond (n : Nat) : ∃ p, PrimeN p ∧ n < p := by
  obtain ⟨pos, allDiv⟩ := covers n
  obtain ⟨p, hp, h⟩ := factor (fac n + 1) (by omega)
  refine ⟨p, hp, ?_⟩
  have large := hp.1
  apply Nat.lt_of_not_ge
  intro small
  have one : p ∣ 1 := by
    simpa using Nat.dvd_sub h (allDiv p (by omega) small)
  have := Nat.eq_one_of_dvd_one one
  omega

/-!
For each proposed upper bound N the proof beyond returns a prime p with N < p. The witness is a divisor of N! + 1, and the composite example explains why the whole number is not a safe choice.
-/

/-!
Two prime tests agree. For a candidate p ≥ 2, every natural divisor d of p satisfies d ≤ p because p is positive. Thus d determines a valid index in Fin (p + 1). Conversely, every index in that type supplies a natural divisor candidate. Both tests reject p below two.

Beyond the smallest bound. At N = 0 the construction gives 0! + 1 = 2, already a prime above the bound. For any N, a prime dividing both N! + 1 and N! would divide their difference one. The factorial covers every possible smaller positive candidate, excluding them all.

Takeaway. Any finite list of natural numbers has an upper bound. Applying the final theorem to that bound gives a prime absent from the list. The argument includes the empty list by taking bound zero.
-/

/-!
Theorem. Testing divisors up to the candidate. A natural number passes the bounded test of Section 4.3 exactly when it satisfies the unrestricted prime definition in this section.

Proof. A divisor of a positive integer is at most that integer. The lower bound two supplies positivity. Every possible divisor therefore has an index in the bounded test. Conversely, apply the unrestricted condition to the value of each bounded index.
-/

theorem primeAgreement (p : Nat) : PrimeN p ↔ MathBooks.Discrete.S4_3.primeTest p := by
  constructor
  · rintro ⟨h, hall⟩
    exact ⟨h, fun i => hall i.val⟩
  · rintro ⟨h, test⟩
    refine ⟨h, ?_⟩
    intro d hd
    have le : d ≤ p := Nat.le_of_dvd (by omega) hd
    exact test ⟨d,Nat.lt_succ_of_le le⟩ hd

/-!
Theorem · No upper bound for the primes

Rule out one natural upper bound for all primes.

Proof. Suppose N bounds every prime. Use beyond at exactly N to obtain p. The bound gives p ≤ N while the construction gives N < p.
-/

theorem unbounded : ¬ ∃ n : Nat, ∀ p, PrimeN p → p ≤ n := by
  rintro ⟨n, h⟩
  obtain ⟨p, hp, gt⟩ := beyond n
  exact (Nat.not_lt_of_ge (h p hp)) gt

end MathBooks.Discrete.SE_1

/-!
### E.2 · The binomial theorem in two variables

[Lesson in print](books/Discrete.pdf#page=287)

Scope. The exponent of y uses the truncation index k. Set k equal to n only on the diagonal.
-/

namespace MathBooks.Discrete.SE_2

/-!
In the product of n copies of (x + y), choosing x from i factors contributes x^i y^(n−i) with coefficient C(n,i). To prove this directly from Pascal’s recurrence in Section 6.4, introduce a second index k. Our polynomial H(n,k) adds C(n,i) x^i y^(k−i) for i from zero through k. Increasing k multiplies every old term by y and appends the term C(n,k+1) x^(k+1). The desired sum lies on the diagonal k = n.

Hold n = 2 fixed. H(2,0) = 1, H(2,1) = y + 2x and H(2,2) = y² + 2xy + x². The exponent of y is k − i. Truncating the ordinary square after the term with i = 1 would give y² + 2xy, a different polynomial.
-/

open MathBooks.Discrete.S6_4 (c outside)

def poly (x y n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => y * poly x y n k + c n (k+1) * x^(k+1)

/-!
Workshop · Recovering a finite sum from a recurrence

Number the terms beginning at zero. The list range (k + 1) visits exactly 0 through k. A term at index i is C(n,i) times x to the i times y to the power k − i. The subtraction here is natural subtraction. The bound i ≤ k matters when we raise k.

Lemma · Raising the exponent on a prefix

In a list of indices at most k, increasing k by one multiplies the sum of the corresponding terms by y.

Proof. For an empty list both sums are zero. At the head i use k + 1 − i = (k − i) + 1. The new power of y supplies one extra factor of y. Apply the induction hypothesis to the tail, then factor y out of the addition.
-/

def term (x y n k i : Nat) := c n i * x^i * y^(k-i)

theorem grow (x y n k : Nat) (xs : List Nat) (h : ∀ i ∈ xs, i ≤ k) :
    (xs.map (term x y n (k+1))).sum = y * (xs.map (term x y n k)).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, ht, Nat.mul_add]
    congr 1
    unfold term
    rw [show k+1-i = k-i+1 by omega, Nat.pow_succ]
    ac_rfl

/-!
Theorem · The sum through index k

For every k, summing term over indices zero through k gives H(n,k).

Proof. The first sum contains only C(n,0) times two zeroth powers, hence one. For the step, split off index k + 1. The old prefix acquires a factor of y by the lemma. The new term has exponent zero on y. These are the two summands in the recursion.
-/

theorem partialSum (x y n k : Nat) :
    ((List.range (k+1)).map (term x y n k)).sum = poly x y n k := by
  induction k with
  | zero => simp [poly, List.range_succ, term, c]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append,
      grow x y n k _ (fun i hi => Nat.le_of_lt_succ (List.mem_range.mp hi)), ih]
    simp [term, poly]

/-!
Lemma · The weighted Pascal identity

For natural x, y, n and k, prove H(n+1,k+1) = x H(n,k) + H(n,k+1).

Proof. At k = 0 each side is y + (1 + C(n,1))x after collecting terms. For the next step, multiply the previous equality by y. The new coefficient C(n+1,k+2) splits as C(n,k+1) + C(n,k+2). The first summand supplies x times the missing term of H(n,k+1), and the second extends H(n,k+1) to H(n,k+2).
-/

theorem shift (x y n k : Nat) :
    poly x y (n+1) (k+1) = x * poly x y n k + poly x y n (k+1) := by
  induction k with
  | zero =>
    simp [poly, c, Nat.add_mul, Nat.add_left_comm]
  | succ k ih =>
    rw [poly, ih, c, Nat.pow_succ x (k+1)]
    simp only [poly, Nat.pow_succ, Nat.mul_add,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-!
Example · A three-factor expansion

Evaluate H(3,3) at x = 2 and y = 5 using its four terms.

Solution. The coefficients are 1, 3, 3 and 1. In increasing order of the exponent of x, the contributions are 125, 150, 60 and 8. They sum to 343, which equals seven cubed.
-/

theorem cube : poly 2 5 3 3 = 125 + 150 + 60 + 8 ∧
    poly 2 5 3 3 = 7^3 := by decide

/-!
Exercise E.2.1 · Extending a complete row

Prove H(n,n+1) = y H(n,n) for all x, y and n.

Hint. The last coefficient has lower index larger than the upper one. Which earlier vanishing rule applies?
-/

/-!
Figure E.2. The horizontal step on the first row is extend. The two upper cells feed the new diagonal.
-/

/-!
Solution E.2.1. The recursive rule introduces a final term involving C(n,n+1). Every coefficient beyond its row vanishes. In row zero this is immediate. Pascal’s rule expresses any later out-of-range entry as a sum of two out-of-range entries of the preceding row. This leaves only the multiplication by y.
-/

theorem extend (x y n : Nat) :
    poly x y n (n+1) = y * poly x y n n := by
  rw [poly, outside n (n+1) (by omega), Nat.zero_mul, Nat.add_zero]

/-!
Exercise E.2.2 · The full expansion

Prove H(n,n) = (x + y)^n for all natural x, y and n.

Hint. Which two indices place the new term on the diagonal?
-/

/-!
Solution E.2.2. At n = 0 the sum has just one term, equal to one. In the step use the weighted Pascal identity at k = n. Replace H(n,n+1) by y H(n,n). The two terms factor as (x + y) H(n,n). Substitute the induction hypothesis to obtain the next power.
-/

theorem binomial (x y n : Nat) :
    poly x y n n = (x+y)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shift, extend, ih, ← Nat.add_mul, Nat.pow_succ, Nat.mul_comm]

/-!
Theorem · The finite binomial sum

Sum C(n,i) xⁱ y^(n−i) over all indices from zero to n. The result is (x + y)ⁿ.

Proof. The sum through index n is H(n,n) by partialSum. This is exactly the diagonal computed in the preceding exercise.
-/

theorem binomialSum (x y n : Nat) :
    ((List.range (n+1)).map (term x y n n)).sum = (x+y)^n :=
  (partialSum x y n n).trans (binomial x y n)

/-!
The diagonal now removes one index. The next sequence has only one index from the start. Its strip of length n corresponds to F(n + 1), since the empty strip already counts once.
-/

/-!
On the cover, set x = y = 1. Each monomial contributes its coefficient, so H(8,8) = (1 + 1)⁸ = 256. The empty product gives the row-zero value one.

Takeaway. Setting x = y = 1 recovers the row sum of Section 6.4. The recurrence also handles zero inputs and the empty product, with the convention that a zeroth power equals one.
-/

/-!
Example · The prediction on the cover

Verify the weighted sum with both weights one for every row, including the eighth.

Solution. Substitute one twice in binomial. The right side becomes two to the row number. The eighth power is 256.
-/

theorem coverSum (n : Nat) :
    poly 1 1 n n = 2^n ∧ poly 1 1 8 8 = 256 := by
  rw [binomial, binomial]
  exact ⟨rfl, rfl⟩

end MathBooks.Discrete.SE_2

/-!
### E.3 · Fibonacci addition and square sums

[Lesson in print](books/Discrete.pdf#page=292)

Scope. The empty tiling accounts for the shift by one in the Fibonacci index.
-/

namespace MathBooks.Discrete.SE_3

/-!
Write F(0) = 0, F(1) = 1 and F(n+2) = F(n+1) + F(n). Starting at F(1) gives the strip counts from Section 8.1. Splitting a strip of length n + m suggests an addition law. A tiling either respects the split or has a domino crossing it. The first case gives F(n+1) F(m+1) choices. The second leaves one less cell on each side and gives F(n) F(m) choices, zero when either side is empty.

For seven cells cut after the third. If a tile ends at the cut, the factors count strips of lengths three and four. A domino crossing the cut occupies cells three and four, leaving lengths two and three. Only a cut at an endpoint, or a crossing with a single cell on one side, leaves an empty strip on that side.
-/

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n
def squares : Nat → Nat
  | 0 => 0
  | n+1 => squares n + fib (n+1)^2

/-!
Figure E.3. A vertical mark separates the first three cells. Only one domino can cross that boundary.

Lemma · The Fibonacci addition formula

Prove F(n+m+1) = F(n+1) F(m+1) + F(n) F(m) for all natural n and m.

Proof. Hold n fixed. At m = 0 the right side is F(n+1). At m = 1 it is F(n+1) + F(n), as required. For the step, add the two preceding identities. On the left this gives the next Fibonacci number. On the right group the terms multiplying F(n+1) and those multiplying F(n). Each coefficient advances by the same recurrence.
-/

theorem addition (n : Nat) : ∀ m : Nat,
    fib (n+m+1) = fib (n+1)*fib (m+1) + fib n*fib m
  | 0 => by simp [fib]
  | 1 => by simp [fib]
  | m+2 => by
    have step (i : Nat) : fib (i+2) = fib (i+1) + fib i := by
      rw [fib]
    rw [show n+(m+2)+1 = n+m+1+2 by omega, step (n+m+1)]
    change fib (n+(m+1)+1) + fib (n+m+1) =
      fib (n+1)*fib (m+1+2) + fib n*fib (m+2)
    rw [addition n (m+1), addition n m, step (m+1), step m]
    simp only [Nat.mul_add]
    omega

/-!
Example · A split after three cells

Count the tilings of a strip of length seven using a split into lengths three and four.

Solution. The two independent strips give 3·5 = 15 tilings. A crossing domino leaves lengths two and three, giving another 2·3 = 6. Hence F(8) equals 21. The addition formula checks the split and computation checks the total.
-/

theorem splitSeven : fib 8 = 21 := by
  rw [show 8 = 3+4+1 by decide, addition]
  decide

/-!
Exercise E.3.1 · Odd-index doubling

Express F(2n+1) as the sum of two consecutive Fibonacci squares.

Hint. Make both free indices in the addition law equal.
-/

/-!
Solution E.3.1. Split evenly by setting m = n in the addition law. Both products become squares. Reorder the resulting sum to place the smaller index first. This also handles n = 0 because the term F(0)² vanishes.
-/

theorem oddDouble (n : Nat) :
    fib (2*n+1) = fib n^2 + fib (n+1)^2 := by
  rw [show 2*n = n+n by omega, addition, Nat.pow_two, Nat.pow_two]
  exact Nat.add_comm _ _

/-!
Exercise E.3.2 · A rectangle of squares

Prove that the sum of F(i)² for i from one through n equals F(n) F(n+1).

Hint. Compare consecutive products of neighboring Fibonacci numbers.
-/

/-!
Solution E.3.2. At zero the empty sum is zero. Assume the rectangle at stage n has sides F(n) and F(n+1). Appending a square of side F(n+1) increases the shorter side to F(n) + F(n+1), which is F(n+2). Thus its area becomes F(n+1) F(n+2).
-/

theorem squareSum (n : Nat) : squares n = fib n * fib (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [squares, ih, Nat.pow_two]
    have step : fib (n+2) = fib (n+1) + fib n := by rw [fib]
    rw [step, Nat.mul_add, Nat.mul_comm (fib n) (fib (n+1))]
    exact Nat.add_comm _ _

/-!
At n = 3 the odd-index identity reads F(7) = 2² + 3² = 13. The rectangle identity reads 1² + 1² + 2² = 2·3 = 6. Their right sides use the same pair of neighboring terms in different ways.

Making the next rectangle. The squares with sides 1,1,2 fill a rectangle of sides two and three. Attach a square of side three along the three-unit edge. The new rectangle has sides three and five, so the area rises from six to fifteen, exactly the added nine.

Takeaway. The addition law and the rectangle formula use different induction patterns. Adding indices needs two previous values. The rectangle argument stores the required pair in its single induction hypothesis.
-/

/-!
Figure E.3a. The two counts begin together only after shifting the index.

Theorem. Shifting the Fibonacci index. The number of tilings of a strip of length n in §8.1 equals the Fibonacci number F(n+1) of §E.3 for every natural n.

Proof. The empty strip counts once, as does a single square. These are F(1) and F(2). The recurrence for a strip of length n + 2 now gives F(n + 2) + F(n + 1), which is F(n + 3).
-/

theorem fibonacciCount : ∀ n : Nat, MathBooks.Discrete.S8_1.count n = fib (n+1)
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [MathBooks.Discrete.S8_1.count, fibonacciCount (n+1), fibonacciCount n]
    rfl

/-!
Example · Two identities at three

Check the odd-index and square-sum identities at n = 3.

Solution. The first sum uses F(3) and F(4). The second uses the first three positive indices. Direct evaluation gives 13 and 6.
-/

theorem threeChecks :
    fib 7 = 13 ∧ fib 3^2 + fib 4^2 = 13 ∧
    squares 3 = 6 ∧ fib 3 * fib 4 = 6 := by decide

end MathBooks.Discrete.SE_3

/-!
### E.4 · Pigeonholes for finite state spaces

[Lesson in print](books/Discrete.pdf#page=295)

Scope. The upper bound on a finite label is strict. The repeated input indices are distinct.
-/

namespace MathBooks.Discrete.SE_4

/-!
Section 13.R used the hypothesis that every sequence of states repeats. We now prove it for Fin n, the type of naturals strictly smaller than n. In fact the first n + 1 states already contain a collision. Remove the first state and its label a, then close the gap in the numbering. Labels below a stay put while labels above a decrease by one. This reduces both the number of inputs and the number of available labels.

Only the surviving labels enjoy injectivity. What pair collides if the crossed-out 2 is allowed back? Compute closeGap 2 on 1 and 2.
-/

/-!
Figure E.4. Deleting the middle label preserves the order of the four survivors.
-/

def closeGap (a x : Nat) : Nat := if x < a then x else x-1

/-!
Lemma · Deleting a label without losing information

For a, x and y below n + 1 with x ≠ a and y ≠ a, show that the compressed label of x is below n and that equal compressed labels imply x = y.

Proof. For x < a, the label is unchanged and is strictly below a ≤ n. For x > a, subtracting one leaves a value between a and n − 1. Thus the two ranges do not overlap. On either same-side branch, cancel the common shift to recover equality. The excluded label matters even at a = 0, where natural subtraction truncates.
-/

theorem compress (n a x y : Nat) (ha : a < n+1)
    (hx : x < n+1) (hy : y < n+1) (nx : x ≠ a) (ny : y ≠ a) :
    closeGap a x < n ∧ (closeGap a x = closeGap a y → x = y) := by
  unfold closeGap
  split <;> split <;> omega

/-!
Example · Skipping the middle label

Delete label 2 from the five labels 0 through 4. Compute the surviving labels in order.

Solution. The original labels 0 and 1 stay put. Labels 3 and 4 move down to 2 and 3. The four outputs remain distinct and exhaust the new range.
-/

theorem relabel :
    [0,1,3,4].map (closeGap 2) = [0,1,2,3] := rfl

/-!
Exercise E.4.1 · Finite pigeonhole principle

Let f assign labels below n to the indices 0 through n. Prove that some i < j ≤ n have the same label.

Hint. First test whether another input already has the chosen label. Otherwise compress the remaining labels.
-/

/-!
Solution E.4.1. At n = 0 the hypothesis demands f(0) < 0, which is impossible. In the step, if a later label repeats f(0) we are done. Otherwise delete f(0) and compress the labels on the remaining indices. Induction finds a repeated compressed label. By injectivity away from the deleted value, the original labels also agree. Add one to both indices to undo the shift.
-/

theorem finite (n : Nat) (f : Nat → Nat)
    (h : ∀ i, i ≤ n → f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := h 0 (by omega); omega
  | succ n ih =>
    by_cases hit : ∃ i, i ≤ n ∧ f (i+1) = f 0
    · obtain ⟨i, le, eq⟩ := hit
      exact ⟨0, i+1, by omega, by omega, eq.symm⟩
    have skip (i : Nat) (le : i ≤ n) : f (i+1) ≠ f 0 :=
      fun eq => hit ⟨i, le, eq⟩
    have pair (i j : Nat) (u : i ≤ n) (v : j ≤ n) :=
      compress n _ _ _ (h 0 (by omega)) (h (i+1) (by omega))
        (h (j+1) (by omega)) (skip i u) (skip j v)
    obtain ⟨i, j, lt, le, eq⟩ := ih (fun i => closeGap (f 0) (f (i+1)))
      (fun i u => (pair i i u u).1)
    exact ⟨i+1, j+1, by omega, by omega, (pair i j (by omega) le).2 eq⟩

/-!
Exercise E.4.2 · The missing finiteness hypothesis

Prove that every function f from Nat to Fin n takes equal values at two distinct indices.

Hint. Keep only the first n + 1 values of the infinite sequence.
-/

/-!
Solution E.4.2. Feed the values (f i).val to finite. The proof (f i).isLt gives the bound by n at each input. Fin.ext upgrades equality of the values to equality of bounded labels because the bound proofs carry no additional data. The theorem collision only requests distinct indices, so it discards j ≤ n. To prove the short-error estimate we will instead call finite directly and retain this bound.
-/

theorem collision (n : Nat) :
    ∀ f : Nat → Fin n, ∃ i j, i ≠ j ∧ f i = f j := by
  intro f
  obtain ⟨i, j, lt, _, eq⟩ :=
    finite n (fun i => (f i).val) (fun i _ => (f i).isLt)
  exact ⟨i, j, Nat.ne_of_lt lt, Fin.ext eq⟩

/-!
Why a collision is forced. If five inputs had distinct outputs in four boxes, each box would hold at most one input. The total could then be at most four. Extension E.4 gives a proof that also identifies the bounded range in which two matching indices must occur.

Two branches with three labels. If the four values are 2,0,2,1 then indices 0 and 2 already match. If the values are 2,0,1,0 then the first label never repeats. Drop it and apply the induction hypothesis to the three remaining inputs.

In the latter branch the tail has a collision at 0 < 2. Restoring the leading input changes both indices by one, so the ordered pair becomes 1 < 3. Adding one preserves strict inequality. The label compression is undone separately by injectivity on the survivors.

Takeaway. For n = 0 no function from Nat to Fin 0 exists. The universal statement still holds. For n positive the proof locates a collision without ever examining positions beyond n.
-/

/-!
Example · Why one label must be excluded

Exhibit the collision after returning label two to the domain.

Solution. One is below the gap and remains one. Two is reduced to one. The distinct inputs therefore have equal images.
-/

theorem deletedCollision :
    1 ≠ (2 : Nat) ∧ closeGap 2 1 = closeGap 2 2 := by decide

end MathBooks.Discrete.SE_4

/-!
### E.5 · Three readings of one binary word

[Lesson in print](books/Discrete.pdf#page=299)

Scope. Reversing a list changes reading order and preserves length, including leading zeros.
-/

namespace MathBooks.Discrete.SE_5

/-!
In Section 4.2 a decoder starts at the least significant bit. The power algorithm in Section 5.4 uses that bit to decide whether to multiply the squared tail result by the base. Appendix C instead updates a register from the most significant end. They agree once the input order is right. Here we use all three definitions and prove their equivalence. The short prefixes S4\_2, S5\_4 and SC identify the sections inside the MathBooks.Discrete namespace.

A register reading 110 from the left returns six. A low-bit-first decoder given the same list returns three. A single reversal aligns the two conventions. What is shared is a numerical value after the orientation is fixed.
-/

open MathBooks.Discrete

/-!
Theorem · Reversing the input

For every bit list w, running the register on the reversed list from zero yields the low-bit-first value of w.

Proof. The empty list gives zero on both sides. Reversing a nonempty list moves its head to the end. Apply the pause law to the reversed tail followed by that last bit. The induction hypothesis supplies the initial register for the final update. The update doubles the tail value and adds the old head bit, as required.
-/

theorem reverseValue (w : List Bool) :
    SC.run w.reverse 0 = S4_2.value w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, SC.resume, ih, S4_2.value]
    cases b <;> simp [SC.run, S4_2.bit, Nat.add_comm]

/-!
Example · Choosing a direction

For the list 110, compute the result of reading it directly into the register and the result of decoding it low bit first.

Solution. The register visits one, three and six. The low-bit-first interpretation assigns weights one and two to the two nonzero bits, so it returns three. This example catches a missing reversal that a symmetric word would hide.
-/

theorem orderMatters :
    SC.run [true,true,false] 0 = 6 ∧
    S4_2.value [true,true,false] = 3 := ⟨rfl, rfl⟩

/-!
Figure E.5. Keep the decoder fixed while reversing its argument. On the empty word all readings are zero.
-/

/-!
Exercise E.5.1 · Two low-bit decoders

Prove that the exponent decoder in Section 5.4 equals the numerical decoder in Section 4.2 for every input.

Hint. Compare both recursions on the empty word and on each possible head.
-/

/-!
Solution E.5.1. Induct on the shared list. For a false head both recurrences double the tail value. For a true head, one adds one on the left and the other on the right. The induction hypothesis identifies the tail values and commutativity identifies the answers.
-/

theorem sameBits (w : List Bool) : S5_4.decode w = S4_2.value w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [S5_4.decode, S4_2.value, S4_2.bit, ih, Nat.add_comm]

/-!
Exercise E.5.2 · A verified input adapter

For an exponent supplied most significant bit first, prove that reversing the word before calling power computes x raised to the register value.

Hint. First replace the power evaluation by its specification. Then match the decoder orientation.
-/

/-!
Solution E.5.2. The exponent from powerSpec is decode(reverse w). By sameBits it is value(reverse w). Apply reverseValue with argument reverse w to obtain run(reverse(reverse w), 0). Only now cancel the two reversals. The result is run(w, 0), including the empty input.
-/

theorem adapter (x : Nat) (w : List Bool) :
    S5_4.power x w.reverse = x ^ SC.run w 0 := by
  rw [S5_4.powerSpec, sameBits, ← reverseValue, List.reverse_reverse]

/-!
The two low-bit decoders agree on the same list. The high-bit register agrees with them on a reversed list. The change in data order occurs at this one interface.

An adapter test. Supply 110 most significant bit first and choose base two. The register reads six, so the expected power is 64. Reversing the list before calling the low-bit-first algorithm gives this result. Omitting the reversal would give exponent three and output eight.

Takeaway. A convention about data order belongs in a theorem when two components meet. The adapter proof uses only their interfaces and the relationship between the two representations.
-/

/-!
Example · The empty adapter

Check the register and both decoders at ε, and give the resulting power for any base.

Solution. All three procedures return the seed zero or the empty numeral zero. The power with exponent zero is one.
-/

theorem emptyAdapter (x : Nat) :
    SC.run [] 0 = 0 ∧ S4_2.value [] = 0 ∧
    S5_4.decode [] = 0 ∧ S5_4.power x [] = 1 := by
  rw [S5_4.powerSpec]
  exact ⟨rfl, rfl, rfl, rfl⟩

end MathBooks.Discrete.SE_5

/-!
### E.6 · Every finite recognizer fails on some short input

[Lesson in print](books/Discrete.pdf#page=302)

Scope. The machine is fixed before the witness is chosen. Its length is strictly below 2n.
-/

namespace MathBooks.Discrete.SE_6

/-!
Combine the prefix argument from Section 13.R with the finite pigeonhole principle of E.4. A machine with n states cannot recognize the language of equally many zeros and ones. We can even bound the length of an input on which it must fail. Model the states as Fin n and the transition as a function taking a state and a bit. The acceptance test P can be any predicate on the states.

Fix a transition and an initial state. Use the first n + 1 zero prefixes to find two reaching the same state. Keep the ordered bounds 0 ≤ i < j ≤ n. Since the machine has an initial state, n is positive. We have i ≤ n − 1, so 2i ≤ 2n − 2 and j + i ≤ n + (n − 1) = 2n − 1. Append i ones to both prefixes. Both final words are strictly shorter than 2n.
-/

/-!
Figure E.6. Two collided prefix lengths force incompatible answers after one shared suffix.
-/

open MathBooks.Discrete.S13_R
variable {n : Nat}

/-!
The collision is a statement about states. It becomes an error only after the same continuation has made the required outputs disagree.

Theorem · A repeated prefix state

From any initial state q, there are i < j ≤ n such that the machine reaches the same state on i zeros and on j zeros.

Proof. Consider the n + 1 zero prefixes of lengths zero through n. Read the underlying natural index of each resulting state. Every index is below n. Apply the finite pigeonhole theorem to find a repeated index, and lift its equality to equality of states.
-/

theorem repeatState (s : Fin n → Bool → Fin n) (q : Fin n) :
    ∃ i j, i < j ∧ j ≤ n ∧
      (zeros i).foldl s q = (zeros j).foldl s q := by
  obtain ⟨i, j, h, k, e⟩ := Discrete.SE_4.finite n
    (fun i => ((zeros i).foldl s q).val) (fun i _ => Fin.isLt _)
  exact ⟨i, j, h, k, Fin.ext e⟩

/-!
Example · One state

Write out the zero prefixes of lengths 0 and 1. Which word gives an error for a one-state machine that accepts its state? What if it rejects?

Solution. The two words are ε and 0. Both reach the unique state. Only ε has equal counts. Acceptance makes 0 an error, while rejection makes ε an error. The next two declarations separate equality of states from these verdicts.
-/

theorem singleton (s : Fin 1 → Bool → Fin 1) (q : Fin 1) :
    (zeros 0).foldl s q = (zeros 1).foldl s q := by
  apply Fin.ext
  omega

/-!
Lemma · One state, two possible errors

For any acceptance predicate on a one-state machine, acceptance at the common state misclassifies 0. Rejection there misclassifies ε.

Proof. The prefix lemma for a single state identifies the terminal states on ε and 0. Evaluate the count test on each word. In the first case an equivalence would turn acceptance into a false count equality. In the other it would turn the true equality into acceptance.
-/

theorem oneStateError (s : Fin 1 → Bool → Fin 1) (q : Fin 1)
    (P : Fin 1 → Prop) :
    (P q → ¬ (P ([false].foldl s q) ↔ EqualCounts [false])) ∧
    (¬ P q → ¬ (P ([].foldl s q) ↔ EqualCounts [])) := by
  have e : q = s q false := singleton s q
  constructor
  · intro yes good
    have accepts : P (s q false) := e ▸ yes
    exact (by simp [EqualCounts] : ¬ EqualCounts [false]) (good.mp accepts)
  · intro no good
    exact no (good.mpr (by simp [EqualCounts]))

/-!
Lemma · Keeping both length estimates

Given i < j ≤ n, bound the two lengths by 2n − 2 and 2n − 1 respectively.

Proof. From i < j and j ≤ n we have i ≤ n − 1 and n ≥ 1. Substitute this upper bound twice in 2i and once in j + i. The positivity condition ensures the natural subtractions give the intended bounds.
-/

theorem witnessLengths (i j : Nat) (lt : i < j) (le : j ≤ n) :
    2*i ≤ 2*n-2 ∧ j+i ≤ 2*n-1 ∧ 2*i < 2*n ∧ j+i < 2*n := by omega

/-!
Exercise E.6.1 · No exact recognizer

Prove the impossibility of exact recognition on Fin n without taking the collision property as an additional hypothesis.

Hint. Supply the repetition lemma from E.4 to the abstract impossibility argument.
-/

/-!
Solution E.6.1. Supply the collision theorem of E.4 as the finiteness argument of Section 13.R. This instantiates the result for every n. At n = 0 no starting state can be given. For every positive n the result rules out all transitions and accepting sets.
-/

theorem impossible (s : Fin n → Bool → Fin n) (q : Fin n)
    (P : Fin n → Prop) : ¬ Recognizes s q P :=
  noMachine (Discrete.SE_4.collision n) s q P

/-!
Figure E.6a. One machine and one common terminal state. A false equivalence means its verdict differs from the required truth value.
-/

/-!
Exercise E.6.2 · A length bound on a mistake

For every such machine and accepting set, show that some word of length strictly less than 2n is misclassified.

Hint. If i < j ≤ n, compare both 2i and j + i with 2n before choosing the failed word.
-/

/-!
Solution E.6.2. Choose the collision for this particular machine. The common suffix gives one final state. If it accepts, return the word of length j + i. It has unequal counts. Otherwise return the word of length 2i, which has equal counts. The bounds just proved make both witnesses shorter than 2n. Thus the choice of input can depend on the machine and the accepting set.
-/

theorem shortError (s : Fin n → Bool → Fin n) (q : Fin n)
    (P : Fin n → Prop) : ∃ w : List Bool,
    w.length < 2*n ∧ ¬ (P (w.foldl s q) ↔ EqualCounts w) := by
  obtain ⟨i, j, lt, le, e⟩ := repeatState s q
  obtain ⟨_, _, h₁, h₂⟩ := witnessLengths i j lt le
  by_cases a : P ((zeros i ++ ones i).foldl s q)
  · refine ⟨zeros j ++ ones i, ?_, ?_⟩
    · simpa [zeros, ones, Nat.add_comm] using h₂
    · intro h
      rw [List.foldl_append, e, ← List.foldl_append] at a
      exact (Nat.ne_of_lt lt) ((blocks j i).mp (h.mp a)).symm
  · refine ⟨zeros i ++ ones i, ?_, ?_⟩
    · simpa [zeros, ones, Nat.two_mul] using h₁
    · exact fun h => a (h.mpr ((blocks i i).mpr rfl))

/-!
A two-state collision. A toggle machine leaves its state unchanged on a zero. The prefixes of lengths zero and one therefore collide immediately. A different two-state machine might separate those prefixes, but among lengths zero, one and two some pair must still reach a common state.

Following a proof method. Extensionality appears first when two sets agree on every element in Section 2.1. It returns when two Boolean functions agree on four rows in Section 12.1. In each proof the problem changes from equality of objects to equality of their values at an arbitrary input.

Following a construction. A left inverse first recovers inputs in Section 2.3. The same idea explains reversible encoding in Section 4.6 and signal reconstruction in Section 13.2. In the last example the initial bit must stay fixed for the decoder to undo the encoder.

Reading the evidence. Each of the 94 lessons pairs a main result and a worked example with two solved exercises. Additional lemmas link some of these results. The proof index gives the exact declaration to inspect. For example, the planar count argument begins with explicit arithmetic hypotheses about the drawing.

Takeaway. The bound is uniform over the machine, but the offending word may depend on its transitions and acceptance rule. The order of these quantifiers connects the last proof to Section 1.5.
-/

end MathBooks.Discrete.SE_6

/-!
### Verification and further study

[Verification in print](books/Discrete.pdf#page=306)

Extract the project linked in the proof index. Work in the directory containing lakefile.toml with Lean 4.36.0 and Std. The three checks serve different purposes. Compilation elaborates the definitions and terms. The audit prints the type and axiom dependencies of every named result. Kernel replay checks the compiled proofs again.

A sample record. MathBooks.Discrete.S13\_1.exactScan quantifies over every list w of Booleans. Its conclusion is Balanced w ↔ scan w 0 = some 0. Check both directions against the sentence in §13.1. A theorem about one sample word would fail that comparison even if it compiled.

Expected inventory. The project has 94 lessons and 188 solved exercises. The proof index lists 520 declarations. If a name is missing, check the version and lesson namespace first. If replay fails, rebuild with the pinned compiler and inspect the first failing name.

Further reading. Use Theorem Proving in Lean 4 to redo pack with a proof term. Use Functional Programming in Lean to trace the recursive scanner. In Oscar Levin’s Discrete Mathematics, An Open Introduction, find another bijection for the tray count. In Kenneth H. Rosen’s Discrete Mathematics and Its Applications, eighth edition, compare the definition of a finite automaton with the predicate Recognizes.
-/
