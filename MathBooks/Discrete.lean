import Std

set_option doc.verso.suggestions false

/-!
# Discrete Mathematics with Lean 4

[Open the book](books/Discrete.pdf#page=1)

What would falsify the rule that an exposure requires an open shutter? An idle camera tells us little. An exposure with the shutter closed settles the question. In the first chapter we turn this distinction into the difference between a necessary and a sufficient condition.

Reading routes. For a first proof course read Chapters 1, 2, 5, 6, 9 and 10. For algorithms read 1–5, 8, 11–13 and E.5–E.6. For probability study 1, 2, 5, 6 and 7 before the recurrence workshops in Chapter 8. Chapter 14 supplies three short reference lessons.

Notation. Nat starts at zero. A list has an empty case and a case consisting of a head followed by a tail. Concatenation preserves order. A predicate on A assigns a proposition to each element. A Boolean is a value with two possible cases. We use ∀ for every, ∃ for there exists, ¬ for negation and ↔ for both directions of an implication.

Reading note. A formal proof consumes precisely the hypotheses above its conclusion. In Lean, intro names an input, exact supplies a finished term and cases follows the alternatives of a definition. Induction uses results for smaller inputs. A concrete evaluation establishes the displayed instance only. Read the English solution first and reconstruct each branch before opening the listing.

Each lesson includes two problems. Try them in order, then use the hint and compare your argument with the solution. A workshop revisits one of these problems with the whole chapter in view.

[Proof index and source](verification/Discrete/)

Two choices per step. Number the top row of Pascal’s triangle zero. Its single 1 counts the empty subset. Each new item can be included or left out, so the total doubles at each step. Section 6.4 explains why row six adds to 64.

Finding a second proof. Letters A through C mark the mathematical toolkit. E stands for extensions, where earlier ideas meet again. For instance, the finite-memory argument starts in 13.R, gains a counting lemma in E.4 and yields an explicit error bound in E.6.

When order matters. Find MathBooks.Discrete.S1\_1.pack in MathBooks/Discrete.lean. If the rule expects evidence for P first, swapping the components tries to use a proof of Q there. Choosing P false and Q true shows exactly why that substitution cannot work in general.

Reading the type first. On Nat, 2 − 5 is zero. On Int it is −3. A similar distinction applies to comparisons. A Boolean equality test returns a bit, and using that bit as evidence of equality requires a law relating the test to the proposition.

Opening a witness goal. Suppose the goal asks for a natural n satisfying 3n + 1 = 40. The command refine ⟨13, ?\_⟩ commits to the witness and leaves just 3·13 + 1 = 40. At that point both sides compute to the same numeral.

Reproducing the live proofs. The repository pins Lean 4.36.0. From its root, run lake build MathBooks.Discrete to check the book. The proof index identifies each result by its full name, including the lesson namespace.

## 1. Logic and proofs

[Read chapter 1](books/Discrete.pdf#page=9)

Prerequisites. Truth values and the arithmetic of natural numbers.

What would make a promise false? Starting with that question, we learn to assemble a proof from the evidence available, and to challenge it by changing the order of the quantifiers.

Workshop. Track which of three reports can be true in pairs. In §1.R try to close the triangle before checking the two solutions.

Scope. Most arguments construct evidence directly. A split on an arbitrary proposition may use classical reasoning.

### 1.1 · What makes a conditional true?

A proposition is a claim for which truth or falsity makes sense. Lean gives such claims the type Prop. A proof of P ∧ Q carries evidence for both claims. A proof of P ∨ Q offers a choice of side together with its evidence, and both sides may hold. Read P → Q as a task. Whenever someone supplies evidence of P, you must return evidence of Q. A negation ¬P is the special case P → False.

The one failing row. Imagine a ticket that promises admission to its holder. Refusing admission to a ticket holder breaks the promise. Admitting someone without a ticket leaves the promise intact. The classical table describes exactly these possibilities, with ticket possession as P and admission as Q.

Why an impossible premise works. A proof of False can be eliminated into any target by False.elim. Here an assumed proof of 8 < 3 contradicts arithmetic, so there is no remaining case to handle. This accounts for both rows where the premise is false.
-/

namespace MathBooks.Discrete.S1_1

/-!
Theorem 1.1.1. Two assumptions, two interfaces. For propositions P, Q and R, the statements ((P ∧ Q) → R) and (P → (Q → R)) are equivalent.

Proof. Prove the two directions of ↔ separately. Given a rule that expects a pair, accept P and Q in turn, build the pair and send it to the rule. Conversely, split an incoming pair with projections .1 and .2. Supply those pieces in order. The order matters even when the final answer is the same.
-/

theorem pack (P Q R : Prop) :
    ((P ∧ Q) → R) ↔ (P → Q → R) := by
  constructor
  · intro f p q
    exact f ⟨p, q⟩
  · intro g h
    exact g h.1 h.2

/-!
Example 1.1.2. An empty premise. Does the conditional “if 8 < 3 then 5 = 0” hold in the natural numbers?

Solution. Yes. Assume 8 < 3. Arithmetic rules out this inequality, so the assumption yields a contradiction. No genuine input can trigger a demand for a proof of 5 = 0.
-/

theorem emptyPremise : 8 < 3 → 5 = 0 := by
  intro h
  omega

/-!
Exercise 1.1.3. A shared conclusion. From a proof of P and a rule P → Q, construct P ∧ Q. Identify where P is used twice.

Hint. Separate the two outputs before using the rule.

Solution. Keep the given proof p for the left component. Apply the rule to p to get the right component. Ordinary logical assumptions remain available after use.
-/

theorem keepInput {P Q : Prop} (p : P) (f : P → Q) :
    P ∧ Q := by
  exact ⟨p, f p⟩

/-!
Exercise 1.1.4. Can an implication be reversed? Disprove the claim that for every P and Q, a rule P → Q supplies a rule Q → P.

Hint. Try a premise that can never be supplied.

Solution. Choose P false and Q true. The forward rule can always return the proof of True. A reverse rule would take that very proof to False. One choice of P and Q suffices to refute the universal claim.
-/

theorem noConverse :
    ¬ (∀ P Q : Prop, (P → Q) → (Q → P)) := by
  intro h
  exact h False True (fun _ => True.intro) True.intro

end MathBooks.Discrete.S1_1

/-!
Testing the converse. Try P false and Q true. The forward rule can ignore its input and supply truth immediately. A reverse rule would turn an available proof of truth into a contradiction. This assignment settles the question before any tactic is chosen.

Reading note. An implication makes a promise only on inputs satisfying its premise. To test a proposed conditional, search first for a true premise paired with a false conclusion.

### 1.2 · Turning a specification into rules

A telescope may expose a sensor only if its shutter is open and its tracking motor is stable. In the phrase “E only if S”, S is necessary, so the arrow points from E to S. In “E if S”, S is sufficient and the arrow points the other way. For the full policy, also require exposure whenever both checks pass. A specification is satisfiable when some assignment meets all its rules. A consequence must hold on every assignment that meets them.

A minimal safety rule. The two policy clauses together say E ↔ (S ∧ T). To block exposure, retain only E → S ∧ T. An exposure would certify both checks, whereas a single failed check denies one of them. The trigger rule plays no role in this deduction.
-/

namespace MathBooks.Discrete.S1_2

def Policy (expose shutter stable : Prop) : Prop :=
  (expose → shutter ∧ stable) ∧ (shutter ∧ stable → expose)

/-!
Theorem 1.2.1. A fault prevents an exposure. Under Policy, if the shutter is closed or the motor is unstable, exposure is impossible.

Proof. Assume an exposure occurred. The first clause supplies both shutter and stability. Split the reported fault into its two possible causes. Either the shutter evidence contradicts the first cause or the motor evidence contradicts the second. This deduction uses only the necessary condition.
-/

theorem interlock {E S T : Prop} (h : Policy E S T)
    (fault : ¬S ∨ ¬T) : ¬E := by
  intro e
  have good := h.1 e
  cases fault with
  | inl shut => exact shut good.1
  | inr drift => exact drift good.2

/-!
Example 1.2.2. A feasible idle state. Check that a closed shutter and a stable motor permit an idle sensor under both clauses.

Solution. Set exposure and shutter to False and stability to True. An exposure would contradict the first value. The trigger in the second clause already contains a contradiction in its shutter component.
-/

theorem idle : Policy False False True := by
  constructor
  · intro h
    exact False.elim h
  · intro h
    exact h.1

/-!
Exercise 1.2.3. Recover a missing fact. Under Policy, the shutter is open and the sensor is idle. What follows about stability?

Hint. Which direction of the policy forces exposure?

Solution. Suppose the motor were stable. The open shutter and stable motor would activate the sufficient condition. Its conclusion contradicts the sensor reading, so the motor is unstable.
-/

theorem diagnose {E S T : Prop} (h : Policy E S T)
    (s : S) (idleSensor : ¬E) : ¬T := by
  intro t
  exact idleSensor (h.2 ⟨s, t⟩)

/-!
Exercise 1.2.4. A weaker contract. Give a state satisfying the necessary condition alone where both checks succeed yet the exposure fails. Refute the universal inference from the first clause to the second.

Hint. Make both checks pass while leaving the sensor idle.

Solution. Use False for exposure and True for both checks. The first clause is vacuous. Feeding the two true checks to the alleged second clause now produces False.
-/

theorem weakContract :
    ¬ (∀ E S T : Prop, (E → S ∧ T) → (S ∧ T → E)) := by
  intro h
  exact h False True True (fun e => e.elim) ⟨trivial, trivial⟩

end MathBooks.Discrete.S1_2

/-!
Two idle instruments. A closed shutter and stable motor are compatible with an idle sensor. Open the shutter while keeping the sensor idle and stability becomes impossible. In the second situation, stability would complete the pair needed by the trigger clause and force exposure.

Reading note. Separate consistency from safety. A system with impossible assumptions would prove every safety claim. The idle state supplies concrete evidence that these two clauses can coexist.

### 1.3 · Equivalent formulas and valid rewrites

Two formulas are logically equivalent if they agree for every assignment of their variables. An implication establishes only one direction. For k propositional variables under classical semantics, the truth table has 2^k rows. A proof by transforming evidence can cover every row in one argument. This often reveals whether a rewrite needs the classical principle that P ∨ ¬P holds for each proposition P.

Following a disjunction. In the forward proof, unpack the premise into p and a choice. If the choice gives q, return the left pair (p,q). If it gives r, return the right pair (p,r). At no point must we test whether P is true.
-/

namespace MathBooks.Discrete.S1_3

/-!
Theorem 1.3.1. Distributing a common condition. For arbitrary P, Q and R, P ∧ (Q ∨ R) is equivalent to (P ∧ Q) ∨ (P ∧ R).

Proof. Keep the proof of P while inspecting the choice of Q or R. Attach P to the chosen side and rebuild the disjunction. In reverse, inspect which pair arrived, keep its first component, and tag the second component with the corresponding alternative. No test of P was required.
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
Example 1.3.2. A redundant alternative. Simplify P ∨ (P ∧ Q) to a single proposition.

Solution. Either branch yields P. Conversely a proof of P immediately selects the left branch. The extra condition Q never changes the answer.
-/

theorem absorb (P Q : Prop) : P ∨ (P ∧ Q) ↔ P := by
  exact ⟨fun h => h.elim id And.left, Or.inl⟩

/-!
Exercise 1.3.3. Neither event. Prove the De Morgan law ¬(P ∨ Q) ↔ (¬P ∧ ¬Q).

Hint. Feed each possible injection into the given negation.

Solution. If the disjunction is impossible, either input alone would create it and hence is impossible. In reverse, inspect a proposed disjunction. Each branch has a matching refutation.
-/

theorem neither (P Q : Prop) :
    ¬(P ∨ Q) ↔ (¬P ∧ ¬Q) := by
  constructor
  · intro h
    exact ⟨fun p => h (.inl p), fun q => h (.inr q)⟩
  · intro h choice
    exact choice.elim h.1 h.2

/-!
Exercise 1.3.4. An implication as a clause. Use classical reasoning to prove (P → Q) ↔ (¬P ∨ Q). Locate the exact case split.

Hint. Split on the truth of the premise, not the conclusion.

Solution. Given the implication, ask whether P holds. A positive answer gives Q by application. A negative answer gives ¬P directly. In reverse, an input P either contradicts ¬P or can be ignored because Q is already available.
-/

theorem clause (P Q : Prop) : (P → Q) ↔ (¬P ∨ Q) := by
  constructor
  · intro f
    cases Classical.em P with
    | inl p => exact Or.inr (f p)
    | inr np => exact Or.inl np
  · intro h p
    exact h.elim (fun np => (np p).elim) id

end MathBooks.Discrete.S1_3

/-!
Finding the classical step. Set Q equal to P in the clause translation. The identity rule proves P → P, so the forward direction yields ¬P ∨ P for an arbitrary proposition. This explains the appeal to excluded middle. The reverse direction simply consumes an offered alternative.

Reading note. The explicit call to Classical.em distinguishes the proof methods. A successful classical truth table need not supply a construction that decides an arbitrary proposition from its input.

### 1.4 · Predicates, domains and witnesses

A predicate on a type A is a function P from A to Prop. The expression ∀ x, P x promises evidence at any argument. The expression ∃ x, P x promises at least one witness with supporting evidence. The domain is part of the assertion. For example, “there is a least element” depends on which ordered set supplies the candidates. We use Nat for the natural numbers beginning at zero.

Checking the domain. The natural numbers have a least element, zero. No integer is least, since subtracting one produces a smaller integer. For the bounded natural witness 13, the certificate consists of three independent checks, namely 10 < 13, 13 < 15 and 39 + 1 = 40.
-/

namespace MathBooks.Discrete.S1_4

/-!
Theorem 1.4.1. Refuting existence pointwise. For any domain A and predicate P, there is no witness to P exactly when every element fails P.

Proof. Given a denial of existence, take an arbitrary x and suppose P x. Packaging the two produces precisely the forbidden witness. Conversely, unpack an alleged witness into an element and evidence. Apply the pointwise denial at that same element. This argument also works when A is empty.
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
Example 1.4.2. A witness inside a band. Find a natural n lying strictly between 10 and 15 with 3n + 1 = 40.

Solution. Subtract one from 40, then divide 39 by three to obtain 13. Check each strict bound and substitute into the equation. Existence asks for these checks even if the answer came from a guess.
-/

theorem inBand :
    ∃ n : Nat, 10 < n ∧ n < 15 ∧ 3*n + 1 = 40 := by
  exact ⟨13, by decide⟩

/-!
Exercise 1.4.3. The empty domain. Show that every element of Empty satisfies any given predicate P, while no witness exists for it.

Hint. What would a witness of type Empty look like?

Solution. A universal proof may start by taking an arbitrary element of Empty. The type has no constructors, so there are no cases to settle. An existential proof would have to provide such an element, which is impossible.
-/

theorem vacuity (P : Empty → Prop) :
    (∀ x, P x) ∧ (¬ ∃ x, P x) := by
  constructor
  · intro x
    cases x
  · rintro ⟨x, _⟩
    cases x

/-!
Exercise 1.4.4. Preserving a witness. Suppose some element satisfies P and every element satisfying P also satisfies Q. Prove that one element satisfies both predicates at once.

Hint. Keep the original witness and transport its evidence.

Solution. Name the original witness x. The rule applied at x gives Q x while its input still gives P x. Reuse x with their conjunction. This avoids having to compare two separately chosen elements.
-/

theorem sameObject {A : Type} {P Q : A → Prop}
    (ex : ∃ x, P x) (h : ∀ x, P x → Q x) :
    ∃ x, P x ∧ Q x := by
  obtain ⟨x, px⟩ := ex
  exact ⟨x, px, h x px⟩

end MathBooks.Discrete.S1_4

/-!
Keeping the same witness. On an empty type, a universal challenge never supplies an input, while an existential challenge still demands one. On a nonempty type, knowing that P and Q each hold somewhere is insufficient for a shared witness. Even and odd naturals illustrate the problem.

Reading note. For a universal claim, try an arbitrary input. For an existential claim, write the witness in the margin and list every condition it must satisfy before beginning the proof.

### 1.5 · Who gets to choose first?

Imagine a table with rows indexed by A and columns by B. A mark at (x, y) means R x y. The sentence ∀ x, ∃ y, R x y allows a fresh column after each row is chosen. The sentence ∃ y, ∀ x, R x y demands a single column filled from top to bottom. This difference reappears when choosing constants in a growth bound or a strategy in a game.

Reading a diagonal table. Put false and true along both margins of a square table and mark equality. Each row has one mark, so the row label itself supplies a local witness. Each column has a blank, so neither column can serve both rows.
-/

namespace MathBooks.Discrete.S1_5

/-!
Theorem 1.5.1. A uniform witness works locally. For every relation R from A to B, if some y serves every x then each x has a suitable y.

Proof. Open the existential once, naming the selected column y and the guarantee allRows. Next accept an arbitrary row x. Return the original y and specialize allRows at x. Since the choice preceded x, it succeeds unchanged for every row, including a row chosen after the argument is written.
-/

theorem uniform {A B : Type} {R : A → B → Prop}
    (h : ∃ y, ∀ x, R x y) : ∀ x, ∃ y, R x y := by
  obtain ⟨y, allRows⟩ := h
  intro x
  exact ⟨y, allRows x⟩

/-!
Example 1.5.2. The diagonal table. Use equality on Bool to show that local witnesses can exist without a uniform one.

Solution. The two marks lie on the diagonal. Each row selects its own label. A single column serving both rows would force false and true to coincide by transitivity of equality.
-/

theorem diagonal :
    (∀ x : Bool, ∃ y, x = y) ∧ (¬ ∃ y, ∀ x : Bool, x = y) := by
  constructor
  · intro x
    exact ⟨x, rfl⟩
  · rintro ⟨y, h⟩
    exact Bool.false_ne_true ((h false).trans (h true).symm)

/-!
Exercise 1.5.3. A response above every request? Show that each natural request n can be exceeded by a natural response m, but no fixed response exceeds all requests.

Hint. Let the response depend on the input. Then test a fixed response against itself.

Solution. Choose m = n + 1 in the first game. In the second game, wait until m is announced and request n = m. The resulting strict inequality m < m is impossible.
-/

theorem unbounded :
    (∀ n : Nat, ∃ m, n < m) ∧ (¬ ∃ m : Nat, ∀ n, n < m) := by
  constructor
  · intro n
    exact ⟨n+1, Nat.lt_succ_self n⟩
  · rintro ⟨m, h⟩
    exact Nat.lt_irrefl m (h m)

/-!
Exercise 1.5.4. A failed row. If a particular row has no marks anywhere, prove that the local witness condition fails.

Hint. Specialize the proposed rule to the blank row.

Solution. Name the empty row x. The local condition would produce a column y marked in that row. Apply the guarantee of emptiness to y and use it to refute the mark.
-/

theorem missingRow {A B : Type} {R : A → B → Prop}
    (h : ∃ x, ∀ y, ¬R x y) : ¬ (∀ x, ∃ y, R x y) := by
  obtain ⟨x, emptyRow⟩ := h
  intro localRule
  obtain ⟨y, mark⟩ := localRule x
  exact emptyRow y mark

end MathBooks.Discrete.S1_5

/-!
The last move. Suppose a single response m = 5 is announced first. Requesting 5 already defeats it because the response must strictly exceed the request. The same strategy defeats every fixed m. With the request first, adding one always succeeds.

Reading note. When a witness depends on an earlier variable, write it as y(x). A claimed uniform witness must survive a test chosen after its value becomes known.

### 1.6 · Reasoning by cases and resolution

An inference is valid when every situation satisfying its premises also satisfies its conclusion. Modus ponens applies a rule to evidence for its premise. Modus tollens refutes the premise by refuting the resulting conclusion. Resolution eliminates an intermediate proposition from two disjunctions containing opposite signs of it. These rules can be combined into short derivations whose intermediate claims have names and can be reused.

Eliminating two alternatives. Resolving L ∨ R with ¬L ∨ G leaves R ∨ G. The next clause, ¬R ∨ G, eliminates R and leaves G ∨ G. Whichever branch is offered, the same evidence of logging is available.
-/

namespace MathBooks.Discrete.S1_6

/-!
Lemma 1.6.1. Resolution on one proposition. From P ∨ Q and ¬P ∨ R infer Q ∨ R.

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
Example 1.6.2. Two missing links. A job runs locally or remotely. Local execution is ruled out or a log exists. Remote execution is ruled out or a log exists. Prove that a log exists.

Solution. Resolve first on local execution to get remote execution or a log. Resolve again on remote execution. The resulting disjunction offers the same conclusion on both sides, so either branch gives the log.
-/

theorem logging {L R G : Prop}
    (a : L ∨ R) (b : ¬L ∨ G) (c : ¬R ∨ G) : G := by
  have two : G ∨ G := resolve (resolve a b) c
  exact two.elim id id

/-!
Exercise 1.6.3. Following a failure upstream. Suppose P implies Q and Q implies R. Given ¬R, derive ¬P.

Hint. Assume P and follow both arrows before invoking the failure.

Solution. Temporarily suppose P. Applying the first rule supplies Q, then the second supplies R. That contradicts the observed failure. Discharging the temporary assumption gives ¬P.
-/

theorem upstream {P Q R : Prop}
    (f : P → Q) (g : Q → R) (nr : ¬R) : ¬P := by
  intro p
  exact nr (g (f p))

/-!
Exercise 1.6.4. Eliminate a hidden individual. Suppose every item satisfying P also satisfies Q or R. Some item satisfies P and fails Q. Prove that some item satisfies R.

Hint. Keep the same individual when eliminating the disjunction.

Solution. Open the witness before specializing the general rule. On this item, Q contradicts the recorded failure, leaving R as the only possible outcome. Package the same item again to finish.
-/

theorem item {A : Type} {P Q R : A → Prop}
    (rule : ∀ x, P x → Q x ∨ R x)
    (ex : ∃ x, P x ∧ ¬Q x) : ∃ x, R x := by
  obtain ⟨x, px, nq⟩ := ex
  exact ⟨x, (rule x px).elim (fun q => (nq q).elim) id⟩

end MathBooks.Discrete.S1_6

/-!
A witness through a rule. Let P mean a file was submitted, Q that it passed and R that it was flagged. A submitted file that failed supplies one name. Apply the general rule to that file and discard the passing branch. The name now witnesses a flag.

Reading note. In a long derivation, name an intermediate formula only after checking its exact sign. Changing ¬P ∨ R to P ∨ R removes the complementary pair needed for resolution.

### 1.7 · Direct proofs with parity witnesses

Call a natural number even when it equals twice a natural number, and odd when it is one more than twice a natural number. These definitions tell us how to start a direct proof. From evenness, extract a multiplier. To prove evenness, construct a multiplier and verify an equality. The tactic omega checks linear arithmetic on natural numbers and integers. It can verify the arithmetic once the proof has supplied the right witnesses.

A witness and its check. The general construction sends the two odd multipliers a and b to a + b + 1. Substituting 8 and 12 gives 21. The example verifies both evenness and the separate arithmetic statement 17 + 25 = 2·21.
-/

namespace MathBooks.Discrete.S1_7

def EvenN (n : Nat) : Prop := ∃ k, n = 2*k
def OddN (n : Nat) : Prop := ∃ k, n = 2*k + 1

/-!
Lemma 1.7.1. Two odd inputs give an even sum. For all natural m and n, if m and n are odd then m + n is even.

Proof. Name the witnesses a and b. Substitute m = 2a + 1 and n = 2b + 1 into their sum. The two extra units combine into a pair, giving 2(a + b + 1). The required multiplier is therefore a + b + 1, which remains a natural number even if both witnesses are zero.
-/

theorem oddPair {m n : Nat} (hm : OddN m) (hn : OddN n) :
    EvenN (m+n) := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  exact ⟨a+b+1, by omega⟩

/-!
Example 1.7.2. Tracing a proof on actual inputs. Use the previous theorem to certify that 17 + 25 is even. Which multiplier does the construction produce?

Solution. The witnesses for 17 and 25 are 8 and 12. The proof combines them into 8 + 12 + 1 = 21. Doubling 21 gives 42, as required. Lean checks the parity conclusion by applying the theorem directly.
-/

theorem pairExample : EvenN (17+25) ∧ 17+25 = 2*21 := by
  exact ⟨oddPair (m := 17) (n := 25) ⟨8, rfl⟩ ⟨12, rfl⟩, rfl⟩

/-!
Exercise 1.7.3. Incompatible descriptions. Prove that no natural number is both even and odd.

Hint. Compare the doubled witnesses modulo two.

Solution. Assume the two descriptions share a value n. Their multipliers satisfy 2a = 2b + 1. If a ≤ b the left side is too small. Otherwise a ≥ b + 1 and the left side is too large.
-/

theorem incompatible (n : Nat) : ¬(EvenN n ∧ OddN n) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  omega

/-!
Exercise 1.7.4. Extract parity in reverse. Suppose m and m + n are both even. Prove n is even, taking care with subtraction on Nat.

Hint. Order the two multipliers before subtracting them.

Solution. Write m = 2a and m + n = 2b. Since n ≥ 0, we get b ≥ a. Hence b − a is a valid multiplier without any loss from truncated subtraction, and twice this multiplier equals n.
-/

theorem cancelEven {m n : Nat}
    (hm : EvenN m) (hs : EvenN (m+n)) : EvenN n := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hs
  have order : a ≤ b := by omega
  exact ⟨b-a, by omega⟩

end MathBooks.Discrete.S1_7

/-!
Subtraction without loss. From m = 2a and m + n = 2b, the inequality m ≤ m + n gives 2a ≤ 2b and hence a ≤ b. Subtracting a from b is therefore safe. Equality of the multipliers gives the boundary case n = 0.

Reading note. Writing “the result is clearly even” hides the construction. When the property is an existential statement, the most informative line is often the formula for the new witness.

### 1.8 · Choosing a proof strategy

For a problem asking for exactly one answer, separate existence from uniqueness. Try to construct the candidate explicitly. Then compare two putative answers without assuming either equals your candidate. We study partitions of a natural number into two nearly equal pieces. The lower piece k should satisfy 2k ≤ n < 2(k + 1). The half-open interval assigns each boundary point to exactly one candidate.

A shared endpoint. The interval beginning at 34 stops just before 36. The next starts at 36 and stops just before 38. Thus 35 gets the lower index 17, while 36 and 37 both get 18. The two endpoint conventions determine the unique assignment.
-/

namespace MathBooks.Discrete.S1_8

def Fits (n k : Nat) : Prop := 2*k ≤ n ∧ n < 2*(k+1)

/-!
Theorem 1.8.1. A unique lower half. Every natural n has a witness k for Fits n k, and every other witness equals k.

Proof. Existence follows by dividing n by two with remainder zero or one. Set k equal to the quotient. For uniqueness, a larger index j is at least k + 1, so its lower bound exceeds n. A smaller index has upper endpoint at most 2k, which already lies at or below n. Both inequalities exclude a second witness.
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
Example 1.8.2. Locating the interval. Which witness fits 37? Show that every possible answer equals 18.

Solution. The interval beginning at 36 ends just before 38. It contains 37. The lower bound forces a candidate to be at most 18 and the strict upper bound forces it to be at least 18.
-/

theorem atThirtySeven :
    Fits 37 18 ∧ ∀ j, Fits 37 j → j = 18 := by
  constructor
  · exact ⟨by decide, by decide⟩
  · intro j hj
    unfold Fits at hj
    omega

/-!
Exercise 1.8.3. What breaks at the boundary? Allow equality at both endpoints. Exhibit a natural number with distinct witnesses under the modified rule.

Hint. Inspect the endpoint shared by consecutive intervals.

Solution. Take n = 2. The interval beginning at 0 now includes 2 as its right endpoint, and the interval beginning at 2 includes it as its left endpoint. Thus 0 and 1 both work.
-/

theorem overlap :
    ∃ n a b : Nat, a ≠ b ∧ (2*a ≤ n ∧ n ≤ 2*(a+1)) ∧
      (2*b ≤ n ∧ n ≤ 2*(b+1)) := by
  exact ⟨2, 0, 1, by decide⟩

/-!
Exercise 1.8.4. A comparison without division. If n ≤ m and i and j fit n and m respectively, prove i ≤ j.

Hint. Compare the lower bound on n to the strict upper bound on m.

Solution. Argue by contradiction. If j < i then 2(j + 1) ≤ 2i. Chaining the bounds gives m < 2(j + 1) ≤ 2i ≤ n ≤ m. This would imply m < m.
-/

theorem ordered {n m i j : Nat} (h : n ≤ m)
    (a : Fits n i) (b : Fits m j) : i ≤ j := by
  unfold Fits at a b
  omega

end MathBooks.Discrete.S1_8

/-!
Why zero behaves differently. Closing both ends gives two answers at 2, since the intervals starting at 0 and 2 meet there. At zero there is still only one answer. A second interval would have to start at −2, outside the permitted natural indices.

Reading note. A useful test of a uniqueness proof is to change one strict inequality into a weak one. A new counterexample often pinpoints the precise step enforcing uniqueness.

### 1.R · Matching a single report

A detector reports that exactly one of two signals is present. We model this by One P Q, which requires at least one signal and prohibits simultaneous signals. Now imagine a chain of three signals A, B and C. Two detectors watch adjacent pairs. Each true report relates two unknown propositions. The challenge is to recover information about the endpoints without committing to a particular value of the middle signal.

All possible signal states. With the middle signal on, both neighbors must be off. With the middle signal off, both neighbors must be on. In left-to-right order the only satisfying Boolean triples are 010 and 101. Their endpoints agree even though we cannot determine either endpoint individually.
-/

namespace MathBooks.Discrete.S1_R

def One (P Q : Prop) : Prop := (P ∨ Q) ∧ ¬(P ∧ Q)

/-!
Theorem 1.9.1. Two consecutive reports. If One A B and One B C, then A and C are equivalent.

Proof. Suppose A. The first detector rules out B, so the second detector must be witnessing C. Conversely, suppose C. The second detector rules out B, leaving A as the only explanation for the first report. The proof uses both halves of each detector specification, with the roles reversed in the two directions.
-/

theorem endpoints {A B C : Prop} (h : One A B) (k : One B C) :
    A ↔ C := by
  constructor
  · intro a
    exact k.1.elim (fun b => (h.2 ⟨a, b⟩).elim) id
  · intro c
    exact h.1.elim id (fun b => (k.2 ⟨b, c⟩).elim)

/-!
Example 1.9.2. A consistent chain. Construct a state in which both adjacent reports are true and both endpoints are silent.

Solution. Let only the middle signal be present. Each pair then has a witness to presence. In each pair the silent endpoint excludes the possibility of simultaneous signals.
-/

theorem middleOnly : One False True ∧ One True False := by
  exact ⟨⟨.inr trivial, And.left⟩, ⟨.inl trivial, And.right⟩⟩

/-!
Exercise 1.9.3. Closing the triangle. Prove that all three pairs cannot simultaneously satisfy One.

Hint. Propagate one truth value around the three reports.

Solution. The first two reports equate the endpoints. The third guarantees at least one endpoint. Transport that evidence along the equivalence to obtain the other endpoint. The pair now contradicts the exclusion clause of the third report.
-/

theorem triangle (A B C : Prop) :
    ¬ (One A B ∧ One B C ∧ One C A) := by
  rintro ⟨ab, bc, ca⟩
  have eqv := endpoints ab bc
  cases ca.1 with
  | inl c => exact ca.2 ⟨c, eqv.mpr c⟩
  | inr a => exact ca.2 ⟨eqv.mp a, a⟩

/-!
Exercise 1.9.4. Reconstructing a chain. Given A ↔ C, find a proposition B making both adjacent reports true. Explain the classical step.

Hint. Try the negation of the first proposition as a middle term.

Solution. Choose B to be ¬A. If A holds, C follows and the endpoints account for both reports. If A fails, the middle signal accounts for both, and C would force A. Excluded middle supplies these exhaustive cases.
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

end MathBooks.Discrete.S1_R

/-!
An odd cycle of switches. Place the three signals around a triangle. Crossing each edge must change the bit. After two changes the original bit returns, leaving the last edge unable to change it back to itself. This is the same obstruction encountered in bipartite graphs.

Reading note. The reconstruction gives the converse of the endpoint theorem after quantifying over the hidden middle signal. This is a small example of eliminating a variable from a system of constraints.

## 2. Sets, functions and matrices

[Read chapter 2](books/Discrete.pdf#page=22)

Prerequisites. Implication, conjunction and witnesses from Chapter 1.

A set can be represented by its membership predicate. Change the domain or codomain of that predicate and the same language describes a sequence, a matrix or even a collection of sets.

Workshop. Put one stream on the even positions and another on the odd positions. Test both inverse laws in §2.R.

Scope. Sets are predicates. A set of subsets is a predicate on predicates. Matrix entries in §2.6 are natural numbers.

### 2.1 · Sets as membership tests

A set of elements of type A can be represented by its membership predicate S, with S x meaning x belongs to S. This allows membership to be a mathematical proposition even when there is no algorithm to decide it. We write Sub S T for inclusion, meaning that every member of S belongs to T. The power set of T consists of all predicates S satisfying this inclusion. In particular the empty set and T itself qualify.

The shape of an input. In the three-row, five-column grid, the pair (1,3) selects the second row and fourth column because numbering starts at zero. A numeric matrix returns a number there. A relation on the same pair of indices returns a proposition.

Subsets of a singleton. A subset of the singleton containing a either omits a and is empty, or contains a and is the whole singleton. These are the two members of its power set in classical mathematics. Equality of membership propositions becomes equality of sets by extensionality.
-/

namespace MathBooks.Discrete.S2_1

def Sub {A : Type} (S T : A → Prop) : Prop :=
  ∀ x, S x → T x
def power {A : Type} (T : A → Prop) : (A → Prop) → Prop :=
  fun S => Sub S T

/-!
Theorem 2.1.1. Equality from mutual inclusion. For any two sets S and T over the same domain, if each is a subset of the other then S = T.

Proof. Fix an arbitrary x. The forward inclusion converts evidence of S x to evidence of T x. Reverse inclusion supplies the converse. Propositional extensionality, propext, turns the logical equivalence into equality of the two membership propositions. Function extensionality, funext, then gives equality of the predicates because their values agree at every x.
-/

theorem extensional {A : Type} {S T : A → Prop}
    (st : Sub S T) (ts : Sub T S) : S = T := by
  funext x
  exact propext ⟨st x, ts x⟩

/-!
Example 2.1.2. Two descriptions of a set. Show that the naturals satisfying 2n < 11 form exactly the set of naturals at most five.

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
Exercise 2.1.3. An element that separates sets. Suppose S contains x while T omits x. Prove that S and T are different.

Hint. Substitute an assumed equality into the membership test.

Solution. If they were equal, replace T by S in the omission. The resulting denial of S x contradicts the supplied membership. A single witness settles inequality of entire sets.
-/

theorem separate {A : Type} {S T : A → Prop} {x : A}
    (sx : S x) (tx : ¬T x) : S ≠ T := by
  intro eq
  rw [← eq] at tx
  exact tx sx

/-!
Exercise 2.1.4. Recover a set from its subsets. Prove that the power set of S is included in the power set of T exactly when S is included in T.

Hint. Try S itself as an element of its power set.

Solution. If every subset of S lies inside T, take the subset S itself. In reverse, start from any U contained in S. Send an arbitrary member of U through the inclusion into S and then into T.
-/

theorem powerOrder {A : Type} (S T : A → Prop) :
    Sub (power S) (power T) ↔ Sub S T := by
  constructor
  · intro h
    exact h S (fun _ hx => hx)
  · intro st U us x ux
    exact st x (us x ux)

end MathBooks.Discrete.S2_1

/-!
Two levels of membership. For S contained in T, every subset of S lies in T by transitivity. Conversely, if every subset of S lies in T, choose S itself. The required proof that S is a subset of S simply returns each membership proof unchanged.

Reading note. Notice the levels. An element x belongs to S, while the set S belongs to its own power set. Lean assigns these two kinds of objects different types.

### 2.2 · Combining sets through a map

Intersection requires membership in both sets, union in either set, and difference in the first while excluding the second. For a function f from A to B, the preimage of a subset U of B consists of those x whose output f x lies in U. The image of a subset S of A consists of outputs with at least one source in S. The number of possible sources determines which familiar identities survive.

One output, two sources. Send both Boolean values to zero. The singleton containing true and the singleton containing false now have identical images. Their intersection is empty, so its image is empty as well. The separate image witnesses cannot be combined into one common input.
-/

namespace MathBooks.Discrete.S2_2

def meet {A : Type} (S T : A → Prop) := fun x => S x ∧ T x
def pre {A B : Type} (f : A → B) (U : B → Prop) :=
  fun x => U (f x)
def img {A B : Type} (f : A → B) (S : A → Prop) :=
  fun y => ∃ x, S x ∧ f x = y

/-!
Lemma 2.2.1. Preimages preserve intersection. For any f and any sets U and V in its target, the preimage of U ∩ V equals the intersection of their preimages.

Proof. Fix an input x. Membership on the left asks whether f x belongs to U and V. Membership on the right makes both checks separately on the same f x. The formulas obtained by expanding the definitions are identical. In Lean this is definitional equality, so reflexivity proves the whole identity.
-/

theorem preMeet {A B : Type} (f : A → B) (U V : B → Prop) :
    pre f (meet U V) = meet (pre f U) (pre f V) := by
  rfl

/-!
Example 2.2.2. A collision destroys equality. Let f send both Booleans to zero. Use the singletons containing true and false to find an output in both images that is absent from the image of the intersection.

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
Exercise 2.2.3. The surviving inclusion. Prove that the image of an intersection is always contained in the intersection of the images.

Hint. Reuse the same preimage on both sides.

Solution. Take an output y arising from x in both S and T. Reuse x separately with its S evidence and its T evidence. Each copy of the same output equation certifies one image membership.
-/

theorem intoBoth {A B : Type} (f : A → B) (S T : A → Prop)
    (y : B) (h : img f (meet S T) y) :
    meet (img f S) (img f T) y := by
  obtain ⟨x, ⟨sx, tx⟩, eq⟩ := h
  exact ⟨⟨x, sx, eq⟩, ⟨x, tx, eq⟩⟩

/-!
Exercise 2.2.4. Repair the converse. Assume equal outputs under f force equal inputs. Prove the reverse inclusion.

Hint. Compare the two inputs mapping to the common output.

Solution. Unpack the two memberships at y into sources x and z. Since both map to y, the extra hypothesis forces x = z. Substitute x for z to give one source with both properties.
-/

theorem fromBoth {A B : Type} (f : A → B) (S T : A → Prop)
    (inj : ∀ a b, f a = f b → a = b) (y : B)
    (h : meet (img f S) (img f T) y) :
    img f (meet S T) y := by
  obtain ⟨⟨x, sx, ex⟩, ⟨z, tz, ez⟩⟩ := h
  have eq := inj x z (ex.trans ez.symm)
  subst z
  exact ⟨x, ⟨sx, tz⟩, ex⟩

end MathBooks.Discrete.S2_2

/-!
A test for injectivity. Suppose images preserve intersections for every pair of subsets. If f(x) = f(z), the common output belongs to the images of both singletons. Preservation places it in the image of their intersection. That intersection must contain an input, forcing x = z.

Reading note. The logical issue is whether two existential witnesses can be merged. Preimages fix the input before either test. Computing images introduces a new witness for each test.

### 2.3 · Functions that can be undone

A function assigns exactly one output to each input. Injectivity means equal outputs imply equal inputs. Surjectivity means every element of the target has a preimage. A bijection satisfies both conditions. A left inverse g of f recovers each input after applying f, so g(f(x)) = x. A right inverse r supplies a preimage of each output by satisfying f(r(y)) = y. The order of evaluation decides which guarantee is available.

Where the inverse is free. Define g(y) = y − 3 using natural subtraction. For y = x + 3 the subtraction recovers x exactly. The other targets 0, 1 and 2 are never produced by the shift, so altering g there leaves the recovery law unchanged.
-/

namespace MathBooks.Discrete.S2_3

/-!
Theorem 2.3.1. A left inverse prevents collisions. If g is a left inverse of f then f is injective.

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
Example 2.3.2. A reversible shift with a missing value. For the natural-number map f(x) = x + 3, give a left inverse and show that zero has no preimage.

Solution. Subtract three to recover the input. The subtraction is always applied to a value at least three, so truncation does not interfere. Every output is positive, leaving zero outside the image.
-/

theorem shift :
    (∀ x : Nat, (x+3)-3 = x) ∧ (¬ ∃ x : Nat, x+3 = 0) := by
  constructor
  · intro x
    omega
  · rintro ⟨x, h⟩
    omega

/-!
Exercise 2.3.3. Building a preimage. Prove that if f has a right inverse r, then f is surjective.

Hint. Look for a witness depending on the requested target.

Solution. Choose an arbitrary output y. Its preimage must be an element of the domain. The function r returns precisely such an element, and its defining law verifies that applying f brings us back to y.
-/

theorem onto {A B : Type} (f : A → B) (r : B → A)
    (right : ∀ y, f (r y) = y) : ∀ y, ∃ x, f x = y := by
  intro y
  exact ⟨r y, right y⟩

/-!
Exercise 2.3.4. When two inverse functions coincide. Suppose g is a left inverse and r a right inverse of the same f. Prove g = r.

Hint. Evaluate the left inverse on the image of the right inverse.

Solution. At output y insert f(r(y)) in place of y. Now the left inverse law at r(y) simplifies g(f(r(y))) to r(y). Since no property of y was used, function extensionality concludes the argument.
-/

theorem coincide {A B : Type} (f : A → B) (g r : B → A)
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (r y) = y) :
    g = r := by
  funext y
  calc
    g y = g (f (r y)) := congrArg g (right y).symm
    _ = r y := left (r y)

end MathBooks.Discrete.S2_3

/-!
Two recoveries, one inverse. A second recovery for x ↦ x + 3 could send zero to 99 and agree with subtraction elsewhere. Both recover every input. If a right inverse r also existed, evaluating a left inverse g at f(r(y)) would force g(y) = r(y) for every target.

Reading note. An inverse on the image can behave arbitrarily elsewhere. For the shift example, the values assigned to 0, 1 and 2 have no effect on left inversion.

### 2.4 · Sequences and finite sums

A sequence of natural numbers is a function a from Nat to Nat. We define total a n to add precisely the entries with indices 0 through n − 1. At length zero the sum is empty and equals zero. Appending entry n gives the recursive step. To prove identities for every length, establish the zero case and then derive length n + 1 from the identity at length n. Chapter 5 develops this induction principle further.

Splitting five terms. For a(i) = 4i + 2, split the first five entries after two. The prefix contributes 2 + 6 = 8. The suffix uses original indices 2, 3 and 4, contributing 10 + 14 + 18 = 42. Together they give 50.
-/

namespace MathBooks.Discrete.S2_4

def total (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total a n + a n

/-!
Lemma 2.4.1. Splitting a sum at a chosen index. For any sequence a and lengths m and n, the sum of the first m + n terms equals the first m terms plus n terms from the shifted sequence i ↦ a(m + i).

Proof. Induct on the suffix length n. At zero there is no suffix. In the step, the left side appends a(m + n). On the right, the shifted sequence appends exactly this entry at its local index n. Apply the induction hypothesis to the earlier terms and regroup the addition.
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
Example 2.4.2. A short arithmetic sequence. Compute the sum of the first five entries of a(i) = 4i + 2.

Solution. The eligible indices are 0, 1, 2, 3 and 4. Their values are 2, 6, 10, 14 and 18. Pairing extremes gives two pairs of twenty and a middle term of ten, for a total of fifty.
-/

theorem arithmetic : total (fun i => 4*i + 2) 5 = 50 := by
  rfl

/-!
Exercise 2.4.3. A constant sequence. Prove that summing n copies of c gives n times c, even at n = 0.

Hint. Peel off the final constant term in the recursive sum.

Solution. The empty sum equals zero times c. In the next step use the earlier result and append one more c. The resulting n times c plus c is the rule for multiplying by the successor of n.
-/

theorem constantSum (c n : Nat) :
    total (fun _ => c) n = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

/-!
Exercise 2.4.4. Odd numbers build squares. Prove that summing the first n positive odd integers gives n².

Hint. Expand the difference of consecutive squares.

Solution. The empty square has area zero. Extending a square of side n by one row and one column adds n cells twice and a corner. The next term 2n + 1 accounts exactly for these cells. Expand both successor factors to turn this picture into arithmetic.
-/

theorem oddSquares (n : Nat) :
    total (fun i => 2*i+1) n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih, Nat.succ_mul n (n+1), Nat.mul_succ n n]
    omega

end MathBooks.Discrete.S2_4

/-!
Growing a square. The first three odd numbers total nine. To grow the resulting square from side three to side four, add three cells on one edge, three on the adjoining edge and one at the corner. The increment seven is the fourth odd number.

Reading note. A length and a last index differ by one on nonempty prefixes. Always test length zero first. It catches formulas that accidentally include the initial term in an empty sum.

### 2.5 · Cardinality and the diagonal argument

Two sets have equal cardinality when a bijection pairs their elements. This definition works for infinite sets, where a proper subset can have the same size as its parent. A set is countably infinite if it can be paired bijectively with Nat. An attempted enumeration of subsets of A by elements of A is a function F with a row F x for each index x. Each row is itself a membership predicate.

A missing row. For the initial segments indexed by 0,1,2,3, each row omits its own index. Flipping those diagonal entries includes all four indices. The same argument applies at every natural index, so the resulting set contains every natural number while each row is finite.
-/

namespace MathBooks.Discrete.S2_5

def diagonal {A : Type} (F : A → A → Prop) : A → Prop :=
  fun x => ¬F x x

/-!
Theorem 2.5.1. Cantor’s diagonal obstruction. For every type A, no map F from A to its power set is surjective.

Proof. Assume every subset occurs as a row. Form D by including x precisely when row x omits x. Choose d with F d = D. Testing membership at d gives P ↔ ¬P for P meaning F d d. The forward direction refutes P, since any proof of P would refute itself. The backward direction then supplies P, a contradiction.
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
Example 2.5.2. Computing the missing set. Let row n be the set of naturals strictly below n. Compute the diagonal subset.

Solution. At its own index each row asks whether n < n. This fails by irreflexivity. Flipping every answer therefore puts every natural into the diagonal subset.
-/

theorem initialSegments :
    diagonal (fun n k : Nat => k < n) = (fun _ => True) := by
  funext n
  exact propext ⟨fun _ => trivial, fun _ => Nat.lt_irrefl n⟩

/-!
Exercise 2.5.3. An injection into the power set. Prove that distinct elements have distinct singleton sets. Formulate the proof as cancellation of singleton equality.

Hint. Test equality of singleton predicates on their first generator.

Solution. Suppose the singletons of a and b agree. The element a belongs to the first because a = a. Transport its membership to the second, obtaining a = b. Thus the singleton assignment embeds A into its power set even though no map from A can cover that power set.
-/

theorem singletonInj {A : Type} (a b : A)
    (h : (fun x => x = a) = (fun x => x = b)) : a = b := by
  exact Eq.mp (congrFun h a) rfl

/-!
Exercise 2.5.4. Infinite even numbers. Show that n ↦ 2n pairs the naturals bijectively with the even naturals. Express the target by the condition m % 2 = 0.

Hint. Read the multiplier in an evenness witness as the preimage.

Solution. Every double has remainder zero modulo two. For an even m, division by two leaves no residue, giving the preimage m / 2. Equality of doubles forces equality of the inputs, so no two positions in the enumeration repeat.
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

end MathBooks.Discrete.S2_5

/-!
Counting the evens. The target contains exactly the naturals with remainder zero modulo two. Doubling lands there, halving any member recovers a preimage, and halving equal doubles proves the inputs agree. These three checks establish a bijection even though the target omits every odd number.

Reading note. Diagonalization constructs the missing subset from the attempted enumeration itself. There is no need to identify a single subset omitted by every possible enumeration.

### 2.6 · Matrices as transformations

Store a two-by-two matrix in row order as entries a, b, c, d. Its action on a column (x, y) gives the two dot products ax + by and cx + dy. A product M times N uses each row of M against each column of N. We work over Nat so that entries can count ways to move between two states. A pair of successive moves provides the reason for this multiplication rule.

Why matrix products work. Let the first row of M be (a,b), and let N have rows (e,f) and (g,h). The first coordinate of M applied after N is a(ex + fy) + b(gx + hy). Collecting terms gives (ae + bg)x + (af + bh)y, the first row of MN acting on the column.
-/

namespace MathBooks.Discrete.S2_6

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
Theorem 2.6.1. Composition gives multiplication. For every pair of matrices M and N and every column v, acting by MN gives the same column as acting first by N and then by M.

Proof. Write v = (x, y). The first output of M after N is a times the first output of N plus b times the second. Expand and collect x and y. Their coefficients are the two entries of the first row of MN. Replacing a and b by c and d proves the second coordinate. The proof uses distributivity and reorders sums.
-/

theorem compose (m n : Mat) (v : Nat × Nat) :
    act (prod m n) v = act m (act n v) := by
  simp [act, prod, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
        Nat.add_assoc, Nat.add_left_comm]

/-!
Example 2.6.2. A two-step update. The rule (x, y) ↦ (x + y, x) starts at (3, 2). Apply the square of its matrix.

Solution. The matrix has rows (1, 1) and (1, 0). Its square has rows (2, 1) and (1, 1), sending (3, 2) to (8, 5). Direct iteration visits (5, 3) on the way.
-/

theorem twoSteps :
    let m : Mat := ⟨1, 1, 1, 0⟩
    act (prod m m) (3, 2) = (8, 5) := by
  rfl

/-!
Exercise 2.6.3. The order of two operations. Let S swap the coordinates and P keep only the first coordinate, replacing the second by zero. Show SP and PS differ.

Hint. Apply both orders to an input with unequal coordinates.

Solution. The product SP sends (1, 0) to (0, 1), whereas PS sends it to (0, 0). Equivalently, the matrices have different first columns. The formal check compares their entries directly.
-/

theorem orderMatters :
    let s : Mat := ⟨0, 1, 1, 0⟩
    let p : Mat := ⟨1, 0, 0, 0⟩
    prod s p ≠ prod p s := by
  decide

/-!
Exercise 2.6.4. Determine a matrix by two tests. If M and N agree on the columns (1, 0) and (0, 1), prove M = N.

Hint. Inspect the two output coordinates of each basis test.

Solution. The first test reads the first column and the second test reads the second. Equality of ordered pairs gives two entry equalities in each test. Replace each entry of N by the matching entry of M to finish.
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

end MathBooks.Discrete.S2_6

/-!
Reading the columns. Swapping after projection gives SP with columns (0,1) and (0,0). Projecting after swapping gives PS with columns (0,0) and (1,0). The first column alone separates these products. Testing both standard inputs recovers all entries of any two-by-two matrix.

Reading note. With column vectors the rightmost matrix acts first. Reversing the order models a different process, as the swap and projection calculation shows even on two states.

### 2.R · Interleaving two sequences

Two instruments produce readings in a common type A. A recorder alternates their outputs, beginning with the first instrument. Can the original streams be recovered without losing any observations? Represent a stream by a function on Nat. The quotient n / 2 identifies the source index and the remainder n % 2 selects the source. We will prove that the interleaving map is a bijection between pairs of streams and single streams.

Which instrument spoke?. The first four readings are 0, 7, 10 and 17. Dividing their positions by two gives source indices 0,0,1,1. The remainder chooses the instrument. Recovering both instruments shows that no input pair is lost, leaving the question of which recordings are possible.
-/

namespace MathBooks.Discrete.S2_R

abbrev StreamOf (A : Type) := Nat → A
def weave {A : Type} (p : StreamOf A × StreamOf A) : StreamOf A :=
  fun n => if n % 2 = 0 then p.1 (n/2) else p.2 (n/2)
def separate {A : Type} (s : StreamOf A) :=
  (fun i => s (2*i), fun i => s (2*i+1))

/-!
Theorem 2.7.1. Recovery of each source. For every pair p, separating the interleaved stream returns p.

Proof. The result is a pair of functions, so prove equality one coordinate at a time and at an arbitrary index i. The even position 2i selects the first source, while 2i + 1 selects the second. Both positions have integer quotient i on division by two. This yields equality of both entire streams.
-/

theorem recover {A : Type} (p : StreamOf A × StreamOf A) :
    separate (weave p) = p := by
  apply Prod.ext
  · funext i
    change weave p (2*i) = p.1 i
    unfold weave
    rw [ite_eq_left (by omega), show 2*i/2 = i by omega]
  · funext i
    change weave p (2*i+1) = p.2 i
    unfold weave
    rw [ite_eq_right (by omega), show (2*i+1)/2 = i by omega]

/-!
Example 2.7.2. Decoding two consecutive readings. The first stream at index i gives 10i and the second gives 10i + 7. Find the readings at positions 18 and 19 of the interleaving.

Solution. Both positions have quotient nine on division by two. Index 18 is even and selects 90. Index 19 is odd and selects 97.
-/

theorem readings :
    let p := (fun i : Nat => 10*i, fun i : Nat => 10*i+7)
    (weave p 18, weave p 19) = (90, 97) := by
  rfl

/-!
Exercise 2.7.3. No collision of stream pairs. Prove that two pairs producing identical interleavings must be equal.

Hint. Apply separation to the equality of recordings.

Solution. Apply the separating function to the equality of recordings. Both sides simplify by the recovery theorem. No assumptions on equality tests for the individual readings are needed.
-/

theorem injective {A : Type} (p q : StreamOf A × StreamOf A)
    (h : weave p = weave q) : p = q := by
  have eq := congrArg separate h
  rw [recover, recover] at eq
  exact eq

/-!
Exercise 2.7.4. Every recording can occur. For any stream s, prove that weaving its separated streams returns s. Identify the preimage this supplies.

Hint. Split the requested index into even and odd cases.

Solution. Choose the pair separate s. At position n the algorithm reads s at twice the quotient, plus one exactly in the odd case. The division identity shows this is n in both cases. Every coordinate therefore agrees with s.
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

end MathBooks.Discrete.S2_R

/-!
Replaying a recording. Write the recording index as n = 2q + r with r either zero or one. Separation places this reading at index q in stream r. Weaving selects precisely that location, proving every recording can be reproduced. Together with recovery this proves bijectivity.

Reading note. The two inverse identities answer distinct engineering questions. Recovery says recording loses no input. Replay says the format has no impossible output, so every stream can be decoded consistently.

## 3. Algorithms and growth

[Read chapter 3](books/Discrete.pdf#page=34)

Prerequisites. Lists, natural arithmetic and the order of quantifiers.

First specify exactly what the answer must mean. Then count how much work is necessary to obtain it. Binary search will put both calculations into a single induction.

Workshop. Trace the midpoint choices for all five cuts of §3.R using just two probes. Compare this with the interval guaranteed by ten probes.

Scope. Cost counts the operations stated by each model. The cut problem assumes a monotone test with a specified threshold.

### 3.1 · A search with a precise contract

An algorithm describes how to turn allowed inputs into a result using finitely many steps. Our first input is a natural key k and a finite list of natural numbers. The requested output is true exactly when the key occurs. The pattern \[\] denotes the empty list and x :: xs denotes a first element x followed by a list xs. Each recursive call removes this first element. The strict decrease in length guarantees termination.

Reading the search trace. The shaded cells represent possible locations of the first failure. Probing 11 eliminates 8 through 11. Failure at 13 keeps 12 and 13, and success at 12 leaves only 13. The candidate counts are eight, four, two and one.

The smallest search. Searching an empty list returns false for every key. This supplies both halves of the specification at once, since no key belongs to the empty list. For a nonempty list the target may already appear at the head, making the tail irrelevant.
-/

namespace MathBooks.Discrete.S3_1

def scan (k : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if k = x then true else scan k xs

/-!
Theorem 3.1.1. Correctness of linear search. For every key k and every list xs, scan k xs returns true if and only if k belongs to xs.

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
Example 3.1.2. Tracing a repeated key. Search \[8, 3, 5, 3\] for 3 and for 4. Which Boolean pair results?

Solution. For 3 the first comparison fails, the second succeeds and the remaining suffix need never be searched. For 4 all four comparisons fail, so the empty-list case returns false. Lean evaluates both definitions to check the pair.
-/

theorem tracePair :
    (scan 3 [8,3,5,3], scan 4 [8,3,5,3]) = (true, false) := by
  rfl

/-!
Exercise 3.1.3. An unsuccessful search. Prove that scan returns false exactly when the key is absent.

Hint. Use the success characterization and the two possible Boolean outputs.

Solution. If the key occurred, the correctness theorem would force true, contradicting false. In reverse, inspect the Boolean returned by scan. The false branch is immediate. The true branch would produce an occurrence of the absent key.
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
Exercise 3.1.4. Two independent chunks. Write ++ for concatenation. Prove that scanning xs ++ ys succeeds exactly when at least one of the separate scans succeeds.

Hint. Translate each search into list membership.

Solution. Replace each success condition by its corresponding membership claim. Membership in a concatenation is the disjunction of membership in its two pieces. This equivalence also covers empty pieces and keys present in both.
-/

theorem chunks (k : Nat) (xs ys : List Nat) :
    scan k (xs ++ ys) = true ↔
      scan k xs = true ∨ scan k ys = true := by
  rw [scanSpec, scanSpec, scanSpec, List.mem_append]

end MathBooks.Discrete.S3_1

/-!
Success in both chunks. Split the list \[8,3,5,3\] after its second entry. Both pieces contain 3, so both scans succeed. Membership in their concatenation is an inclusive disjunction. This identity describes the answer even if an implementation stops as soon as the first chunk succeeds.

Reading note. The chunk theorem concerns answers. Running both searches in parallel can change the total work and the time to finish. Those questions require a separate cost model.

### 3.2 · Growth bounds with explicit witnesses

For natural-valued functions f and g, write f = O(g) when fixed natural numbers c > 0 and N exist such that f(n) ≤ c g(n) for every n ≥ N. We model this statement by Bound f g. The constant absorbs a fixed factor and the threshold discards a finite initial segment. A reverse bound as well gives the two-sided growth class Θ(g). The order of the quantifiers prevents c from growing with n.

A constant chosen too late. For each individual n, taking c = n makes n² ≤ cn true. A growth bound asks for one constant before n is revealed. Any proposed c and threshold N can be challenged at n = c + N + 1, where that inequality fails.
-/

namespace MathBooks.Discrete.S3_2

def Bound (f g : Nat → Nat) : Prop :=
  ∃ c N : Nat, 0 < c ∧ ∀ n, N ≤ n → f n ≤ c * g n

/-!
Theorem 3.2.1. Composing two growth bounds. If f = O(g) and g = O(h), then f = O(h).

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
Example 3.2.2. Absorbing a fixed startup cost. Find a bound for 7n + 24 relative to n using constant eight. How late must the estimate begin?

Solution. The inequality 7n + 24 ≤ 8n reduces to 24 ≤ n. Thus N = 24 works. At n = 23 the left side is 185 and the right side is 184, so a smaller threshold fails for this constant.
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
Exercise 3.2.3. Adding two phases. If f and g each belong to O(h), prove that their pointwise sum also belongs to O(h).

Hint. Choose one threshold above both given thresholds.

Solution. Choose the larger threshold once again. Add the available inequalities side by side, then factor out h(n). The new factor is a + b because the two costs accumulate independently.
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
Exercise 3.2.4. A quadratic cannot fit a linear bound. Disprove the claim that n² = O(n).

Hint. Test the proposed bound beyond both its threshold and constant.

Solution. Accept arbitrary proposed witnesses c and N. Choose n = c + N + 1, so that n exceeds c, is positive and lies beyond the threshold. Multiplying c < n by n yields cn < n², contradicting the promised upper bound.
-/

theorem quadratic :
    ¬ Bound (fun n => n*n) (fun n => n) := by
  rintro ⟨c, N, _, h⟩
  let n := c+N+1
  have bad : c*n < n*n :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact (Nat.not_lt_of_ge (h n (by omega))) bad

end MathBooks.Discrete.S3_2

/-!
The reverse estimate. For n ≥ 1, multiplying 1 ≤ n by n gives n ≤ n². Thus linear growth fits inside a quadratic bound with constant one and threshold one. In the opposite direction the challenge n = c + N + 1 works because multiplying by this positive n preserves strict inequality.

Reading note. The equals sign in f = O(g) is conventional. A bound has a direction. The quadratic example explains why reading it as an ordinary symmetric equality can produce false conclusions.

### 3.3 · Counting comparisons exactly

Use the search procedure from Section 3.1 but count one unit for each comparison of a key against a list entry. Accessing the empty list costs zero comparisons. This model isolates the difference between stopping at the first entry and inspecting every entry. The worst case for a fixed length is the largest cost among all inputs of that length. To prove such a maximum, we need both an upper bound and an input attaining it.

What one unit buys. A successful comparison still costs one unit. On the singleton list \[9\], searching for 9 succeeds and searching for 8 fails, but each performs exactly one comparison. On the empty list the procedure returns immediately without comparing any entries.
-/

namespace MathBooks.Discrete.S3_3

def cost (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if k = x then 1 else cost k xs + 1

/-!
Lemma 3.3.1. A length bound on every run. For every natural key k and list xs, the comparison count is at most the length of xs.

Proof. Induct on the input list. The empty list costs zero. On a list with head x, equality to the key costs one and the list has at least one entry. If the head fails, add one to the cost of the tail. The induction hypothesis bounds that cost by the tail length, and adding one restores the full length.
-/

theorem upper (k : Nat) (xs : List Nat) :
    cost k xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [cost, List.length_cons]
    split <;> omega

/-!
Example 3.3.2. Same length, different work. Compare the costs of finding 9 in \[9, 2, 4, 9\] and \[2, 4, 7, 9\].

Solution. In the first list the search ends before reaching the duplicate. In the second list three failures precede the matching entry. Both lists have length four, yet the comparison counts are one and four.
-/

theorem earlyLate :
    (cost 9 [9,2,4,9], cost 9 [2,4,7,9]) = (1, 4) := by
  rfl

/-!
Exercise 3.3.3. Every miss is expensive. Prove that an absent key causes exactly as many comparisons as there are entries.

Hint. Why must every recursive call reach the tail?

Solution. Induct on the list. No comparison is needed for an empty list. Absence from a nonempty list means the head differs from the key and the tail also lacks the key. Therefore the cost increases by exactly one over the full tail length.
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
Exercise 3.3.4. Attaining the bound at every length. For every length n and key k, exhibit a list of length n for which the cost equals n.

Hint. Construct a list by repeating one value unequal to the key.

Solution. Take n copies of k + 1. No entry equals k, so the previous result gives cost equal to the list length, namely n. Together with the upper bound this proves that the worst-case count is exactly n, including the empty input.
-/

theorem tight (k n : Nat) :
    ∃ xs : List Nat, xs.length = n ∧ cost k xs = n := by
  refine ⟨List.replicate n (k+1), List.length_replicate, ?_⟩
  have absent : k ∉ List.replicate n (k+1) := by
    simp
  rw [fullMiss k _ absent, List.length_replicate]

end MathBooks.Discrete.S3_3

/-!
Attaining the maximum. With key 7, both \[2,3,7\] and \[2,3,8\] cost three comparisons. Only the first search succeeds. At every length n the upper bound rules out a cost above n, and the list of n copies of 8 attains n.

Reading note. The equality between cost and length does not imply absence. A key appearing for the first time at the last position also forces the search to inspect every entry.

### 3.R · A binary search guarantee

A monotone Boolean test returns true below a cut b and false from b onward. Given bounds l ≤ b ≤ r, binary search probes the midpoint m. A true answer replaces l by m + 1. A false answer replaces r by m. We give the search k rounds and make it return its current lower bound when the rounds run out. A closed interval has r − l + 1 candidate cuts, including both endpoints.

Width and number of cuts. Write w = r − l. The left interval has width equal to the integer part of w/2. When the right interval is possible, its width is w minus that integer part minus one. Both widths are below the next power-of-two budget after halving.
-/

namespace MathBooks.Discrete.S3_R

def Cut (test : Nat → Bool) (b : Nat) : Prop :=
  ∀ i, test i = true ↔ i < b
def seek (test : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | k+1, l, r =>
    let m := (l+r)/2
    if test m then seek test k (m+1) r
    else seek test k l m

/-!
Theorem 3.4.1. A budget of k probes. Suppose test has cut b with l ≤ b ≤ r. If r − l < 2^k, then seek test k l r returns b.

Proof. Induct on k, leaving both endpoints free to change. With zero rounds the width is less than one, so l = b = r. Otherwise write the bound as twice 2^k. If m < b, the cut lies in \[m + 1, r\]. Otherwise it lies in \[l, m\]. Integer division makes each chosen width less than 2^k, so the induction hypothesis finishes either branch.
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
Example 3.4.2. Locating the first failure. Use three probes for a test that is true below 13. Start with bounds 8 and 15.

Solution. The midpoint 11 succeeds, leaving \[12, 15\]. At 13 the test fails, leaving \[12, 13\]. Success at 12 makes both endpoints 13. The original eight candidates fit exactly into the budget.
-/

theorem findCut :
    seek (fun i => decide (i < 13)) 3 8 15 = 13 := by
  rfl

/-!
Exercise 3.4.3. Too few rounds. Find a cut on \[0, 4\] where two probes return the wrong answer. Verify both the cut property and the returned value.

Hint. Count the five possible cuts and trace the last unresolved branch.

Solution. Choose b = 1. Probes at 2 and 1 both fail, leaving \[0, 1\]. Zero rounds remain, so the algorithm returns 0. There were five candidates and the theorem guaranteed success for only four.
-/

theorem insufficient :
    let t := fun i : Nat => decide (i < 1)
    Cut t 1 ∧ seek t 2 0 4 = 0 := by
  refine ⟨?_, rfl⟩
  intro i
  simp

/-!
Exercise 3.4.4. An exact range of possible answers. Prove that ten probes recover any cut b between 0 and 1023, inclusive, for every test satisfying Cut test b.

Hint. Compare the number of admissible values with 2¹⁰.

Solution. The width is 1023 and 2^10 equals 1024. The lower bound follows because b is natural. Supply these inequalities and the cut law to the budget theorem. The result holds simultaneously for all 1024 positions.
-/

theorem tenProbes (test : Nat → Bool) (b : Nat)
    (h : Cut test b) (hi : b ≤ 1023) :
    seek test 10 0 1023 = b := by
  exact correct test b h 10 0 1023 (Nat.zero_le b) hi (by decide)

end MathBooks.Discrete.S3_R

/-!
Five possibilities, four leaves. Two yes-or-no questions have at most four answer histories, even if the second question depends on the first answer. Five possible cuts require five distinguishable histories. The failed search for cut 1 illustrates a limitation that applies to any strategy with just two probes.

Reading note. The budget concerns probes, each treated as one operation. If evaluating the test is expensive, this bound must be combined with a separate estimate for each test evaluation.

## 4. Number theory and cryptography

[Read chapter 4](books/Discrete.pdf#page=41)

Prerequisites. Natural multiplication, division with remainder and functions.

Quotients describe how many complete groups fit. Remainders distinguish positions inside a group. We use both ideas to analyze digital representations, hardware addresses and synchronizing events.

Workshop. Use the clock conditions of §4.R to mark all permitted times in a single period. Then justify repetition.

Scope. Remainders model periodic behavior. The encoding example checks recovery of a message only.

### 4.1 · Divisibility and remainders

A machine packs items into trays of d slots. It can pack n items exactly when n = d·k for a natural number k. We write d ∣ n and call k a witness. This definition makes sense even for d = 0. For a clock of positive size m, the state of n is its remainder n % m. Two counts are congruent modulo m if they have the same state.

Watching the clocks. Between times zero and seventeen inclusive, the first clock rings at 2,7,12,17. The second rings at 3,10,17. These lists exhibit a meeting and exclude an earlier one. The capstone explains how to predict every later meeting without listing further ticks.

An inventory certificate. Fourteen batches of eighteen contain 252 items, and five batches of thirty contain 150. The sum is 402, exactly 6·67. Constructing the 67 trays directly as 14·3 + 5·5 also explains why the divisibility survives any change in the two batch counts.
-/

namespace MathBooks.Discrete.S4_1

/-!
Lemma 4.1.1. Closure under linear combinations. If d divides both a and b, then d divides r·a + s·b for arbitrary natural coefficients r and s.

Proof. Choose u and v with a = d·u and b = d·v. Substitution gives r·(d·u) + s·(d·v). Move d to the front of each product and distribute backwards. The expression is d·(r·u + s·v), which supplies the required witness. No cancellation was used, so zero is allowed.
-/

theorem combine (d a b r s : Nat) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ r * a + s * b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨r * u + s * v, by rw [Nat.mul_add]; ac_rfl⟩

/-!
Example 4.1.2. Inventory. Can 14 batches of 18 and 5 batches of 30 fill trays of six without gaps?

Solution. The two batch sizes require three and five trays respectively. The combined witness is 14·3 + 5·5 = 67 trays. Applying the theorem avoids expanding the final total.
-/

theorem trays : 6 ∣ 14 * 18 + 5 * 30 :=
  combine 6 18 30 14 5 ⟨3, rfl⟩ ⟨5, rfl⟩

/-!
Exercise 4.1.3. Zero as divisor. Characterize all natural n such that 0 ∣ n.

Hint. Unpack the multiplier in the divisibility predicate.

Solution. A witness would give n = 0·k, which forces n = 0. In the other direction, k = 0 is already a witness. A prohibition on division by zero would be irrelevant to this existential definition.
-/

theorem zeroDivides (n : Nat) : 0 ∣ n ↔ n = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    simpa using hk
  · rintro rfl
    exact ⟨0, rfl⟩

/-!
Exercise 4.1.4. Whole revolutions. Show that adding k full turns leaves the remainder of x unchanged for every positive modulus m.

Hint. Group the added term as a multiple of the modulus.

Solution. Write x = m·q + r with r < m. After the addition the quotient becomes q + k and the same r remains in range. The library packages this consequence of the division algorithm for all natural m.
-/

theorem revolutions (x m k : Nat) (_hm : 0 < m) :
    (x + m * k) % m = x % m :=
  Nat.add_mul_mod_self_left x m k

end MathBooks.Discrete.S4_1

/-!
Zero and divisibility. The witness k = 0 gives 0 = 0·k, so zero divides zero. No choice gives 1 = 0·k, since every such product is zero. Neither calculation requires dividing by zero. A clock, in contrast, needs a positive period for its remainder to describe a position.

Reading note. Try a proof with a witness before converting to remainders. Combining known multiples is easiest in the existential form, while comparing clock readings favors the remainder form.

### 4.2 · Binary digits and a decoding algorithm

A natural number has a unique decomposition into twice its quotient by two plus a bit. Iterating this observation produces the low bit first. Our decoder therefore reads a list of Booleans in little-endian order. A head bit contributes either zero or one, and every remaining place value doubles. The empty word represents zero. Writing 0 or 1 for a bit is convenient on paper, while Lean keeps bits separate from natural numbers.

Weights in reading order. The list \[true,false,true,true\] carries weights 1,2,4,8 from left to right. Selecting the first, third and fourth weights gives 13. Reversing the convention selects weights 8,2,1 instead and gives 11. The length bound accommodates either value.
-/

namespace MathBooks.Discrete.S4_2

def bit (b : Bool) : Nat := if b then 1 else 0
def value : List Bool → Nat
  | [] => 0
  | b :: bs => bit b + 2 * value bs

/-!
Theorem 4.2.1. A bound from word length. Every word w represents a natural number strictly less than 2 raised to the length of w.

Proof. The empty word has value 0 < 1. Assume the tail has value v < 2ᵏ. Its largest possible value is 2ᵏ − 1. Adding a head bit gives at most 1 + 2(2ᵏ − 1) = 2ᵏ⁺¹ − 1. In Lean, splitting on the bit leaves only linear inequalities in v and 2ᵏ.
-/

theorem fits (w : List Bool) : value w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    rw [List.length_cons, Nat.pow_succ, value]
    cases b <;> simp only [bit, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-!
Example 4.2.2. Bit order. Decode \[true, false, true, true\].

Solution. The nonzero places have weights 1, 4 and 8. Their sum is 13. Reading the list as a conventional left-to-right numeral would instead give 11.
-/

theorem thirteen : value [true, false, true, true] = 13 := rfl

/-!
Exercise 4.2.3. Read one digit. Recover the head bit using only the remainder of the decoded word modulo two.

Hint. Reduce the tail contribution modulo two.

Solution. All tail terms have a factor of two. Discard them by the whole-turn law of Section 4.1. The bit itself is 0 or 1, so reducing it modulo two returns the bit unchanged.
-/

theorem low (b : Bool) (bs : List Bool) :
    value (b :: bs) % 2 = bit b := by
  rw [value, Nat.add_mul_mod_self_left]
  cases b <;> rfl

/-!
Exercise 4.2.4. Padding. Prove that appending a false bit at the high end preserves the represented number for every word.

Hint. Induct on the word, beginning with an empty word followed by a zero bit.

Solution. At length zero the padded word is a single zero. At a positive length the head contribution is unchanged. Apply the induction hypothesis to the padded tail before doubling it.
-/

theorem pad (w : List Bool) : value (w ++ [false]) = value w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, value, ih]

end MathBooks.Discrete.S4_2

/-!
Padding and shifting. The empty word and \[false\] both have value zero. More generally, a false bit appended at the high end contributes zero without moving the other weights. Putting it at the low end moves every old bit one position higher, doubling the value.

Reading note. Padding explains why value is many-to-one on variable-length words. A uniqueness theorem needs a fixed width or a convention that removes redundant high zeros.

### 4.3 · Primes and common divisors

Two rhythms of lengths a and b can be divided into equal blocks of size d exactly when d divides both lengths. The greatest common divisor g divides both, and every common divisor divides g. This second property gives a useful order on candidates. A prime is a natural number at least two whose positive divisors are just one and itself. The test below quantifies over 0 through p, a sufficient range since a divisor of a positive number cannot exceed it.

One Euclidean step. If a = qb + r, a divisor common to a and b divides the difference a − qb = r. Conversely, a divisor common to b and r divides qb + r = a. Thus each division preserves exactly the common divisors, while the positive divisor is replaced by a smaller remainder.
-/

namespace MathBooks.Discrete.S4_3

def primeTest (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin (p + 1), d.val ∣ p → d.val = 1 ∨ d.val = p

/-!
Lemma 4.3.1. The gcd as a universal property. For all natural d, a and b, d divides gcd(a,b) exactly when d divides both a and b.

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
Example 4.3.2. Euclid by hand. Compute gcd(84, 30).

Solution. The successive divisions are 84 = 2·30 + 24, 30 = 1·24 + 6, and 24 = 4·6. The last nonzero remainder is 6. Each reduction preserves all common divisors.
-/

theorem rhythm : Nat.gcd 84 30 = 6 := by decide

/-!
Exercise 4.3.3. Testing primality. Verify that 13 passes the divisor test.

Hint. Only divisors between two and twelve could refute this test.

Solution. One and thirteen divide 13. Zero fails since 13 is positive. Among 2 through 6 the remainders are 1, 1, 1, 3 and 1. From 7 through 12 the quotient is one with nonzero remainder. This exhausts the finite domain.
-/

theorem thirteenPrime : primeTest 13 := by
  unfold primeTest
  decide

/-!
Exercise 4.3.4. Uniqueness. Suppose g divides a and b and every common divisor divides g. Show that g equals gcd(a,b).

Hint. Prove mutual divisibility before invoking antisymmetry.

Solution. Use the equivalence above to prove g divides the computed gcd. In the reverse direction, feed the two gcd divisibility facts to the assumed property of g. Mutual divisibility of natural numbers implies equality.
-/

theorem uniqueGcd (g a b : Nat) (ha : g ∣ a) (hb : g ∣ b)
    (h : ∀ t, t ∣ a → t ∣ b → t ∣ g) : g = Nat.gcd a b :=
  Nat.dvd_antisymm ((common g a b).mpr ⟨ha, hb⟩)
    (h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

end MathBooks.Discrete.S4_3

/-!
Testing the endpoints. For 13, the trial divisors 2,3,4,5,6 leave remainders 1,1,1,3,1. Every candidate from 7 to 12 leaves a positive remainder because it fits exactly once. Zero fails the divisibility test, and the two remaining divisors are precisely 1 and 13.

Reading note. The universal property still singles out gcd(0,0) = 0. Every natural number divides zero, and zero itself is among the common divisors in this case.

### 4.4 · Solving a linear congruence

A wheel advances six stops at a time around a dial with fifteen positions. Starting at zero, when does it reach nine? Record time as a natural number x. The equation 6x ≡ 9 (mod 15) asks for all times, including those after several circuits. Dividing by a common factor requires adjusting the modulus. Here the factor three turns the problem into 2x ≡ 3 (mod 5).

Reducing the dial. The congruence says 6x − 9 is an integer multiple of 15. Dividing the entire equality by three gives 2x − 3 as a multiple of five. Keeping modulus fifteen after this division would lose valid times, including x = 4.
-/

namespace MathBooks.Discrete.S4_4

/-!
Theorem 4.4.1. All arrival times. For every natural x, the remainder of 6x modulo 15 is 9 exactly when x has remainder 4 modulo 5.

Proof. Write x = 5q + r with 0 ≤ r < 5. The term 30q contributes no remainder modulo 15. For r = 0, 1, 2, 3, 4 the remainders of 6r are 0, 6, 12, 3, 9. Exactly the last entry works. Lean’s integer arithmetic procedure checks both directions using the fixed moduli.
-/

theorem arrival (x : Nat) : (6 * x) % 15 = 9 ↔ x % 5 = 4 := by
  omega

/-!
Example 4.4.2. A distant time. Does time 10,004 work?

Solution. The last digit gives remainder 4 modulo 5, so the characterization proves arrival without computing the full displacement. The proof uses the right-to-left implication.
-/

theorem distant : (6 * 10004) % 15 = 9 :=
  (arrival 10004).mpr (by decide)

/-!
Exercise 4.4.3. An impossible stop. Can the wheel ever reach position 8?

Hint. Compare the residue of the target with the step and modulus.

Solution. No. Every displacement is divisible by three. Removing a multiple of fifteen preserves that property. Position eight fails this test, so no possible time is a witness.
-/

theorem impossible : ¬ ∃ x : Nat, (6 * x) % 15 = 8 := by
  intro h
  obtain ⟨x, hx⟩ := h
  omega

/-!
Exercise 4.4.4. Construct the solution set. Show that the successful times are precisely the numbers 5q + 4 with natural q.

Hint. Divide the time by five and check the possible remainders.

Solution. Given a successful time, use the quotient x / 5 as the witness and recover x by division with remainder. For the converse, substitute 5q + 4 into the remainder test. This also handles the first solution, q = 0.
-/

theorem schedule (x : Nat) :
    (6 * x) % 15 = 9 ↔ ∃ q : Nat, x = 5 * q + 4 := by
  rw [arrival]
  constructor
  · intro h
    exact ⟨x / 5, by omega⟩
  · rintro ⟨q, rfl⟩
    omega

end MathBooks.Discrete.S4_4

/-!
A complete schedule. The first three arrivals are at times 4,9,14. Every later arrival has quotient q on division by five and remainder four, so it equals 5q + 4. Conversely, substituting this form adds 30q to the displacement at time four, which preserves the dial reading.

Reading note. Compare a single successful time with the equivalence in the theorem. Only an argument in both directions rules out an unnoticed second family of solutions.

### 4.5 · Memory banks and periodic collisions

Imagine a simplified processor that distributes successive words cyclically over eight memory banks. Bank zero stores addresses 0, 8, 16 and so on. A group of lanes reads one word per lane using a common base address and a constant stride. We ask when two lane indices select the same bank. This is a question about residues. The model omits hardware features such as combined reads of an identical address.

Stride three on eight banks. At base zero and stride three, lanes 0 through 7 select banks 0,3,6,1,4,7,2,5. Each bank occurs once. Changing the base rotates these labels by a fixed offset. The calculation uses three steps per lane and exactly eight banks.
-/

namespace MathBooks.Discrete.S4_5

def bank (base stride lane : Nat) := (base + stride * lane) % 8

/-!
Theorem 4.5.1. Stride three in eight banks. At stride three two lanes select the same bank if and only if their indices agree modulo eight, whatever the base.

Proof. Equality of residues cancels a common base. Multiplying the remaining congruence by three gives 9i ≡ 9j. Since nine is congruent to one, i and j agree. Conversely, replacing an index by another in its residue class adds a multiple of eight to the address difference.
-/

theorem spread (base i j : Nat) :
    bank base 3 i = bank base 3 j ↔ i % 8 = j % 8 := by
  unfold bank
  omega

/-!
Example 4.5.2. A conflicting pair. For base 17 and stride two, find the banks used by lanes one and five.

Solution. The addresses are 19 and 27. Subtracting two and three full blocks of eight leaves remainder three in both cases. The lanes request distinct words.
-/

theorem conflict : bank 17 2 1 = 3 ∧ bank 17 2 5 = 3 := by decide

/-!
Exercise 4.5.3. Reduced period. Characterize all collisions at stride two.

Hint. Divide the bank-index congruence by two, reducing the modulus too.

Solution. Cancel the base. The difference of twice the indices must be divisible by eight. This says exactly that the difference of the original indices is divisible by four. In terms of remainders, the test compares indices modulo four.
-/

theorem pairs (base i j : Nat) :
    bank base 2 i = bank base 2 j ↔ i % 4 = j % 4 := by
  unfold bank
  omega

/-!
Exercise 4.5.4. A conflict-free group. For stride three, prove that equality of banks forces equality of lane indices when each is below eight.

Hint. Compare the eight possible residues of three times an index.

Solution. Use the forward direction of the odd-stride result. The bounds put both indices in the canonical remainder range. Each equals its own remainder, so their equality follows.
-/

theorem distinct (base i j : Nat) (hi : i < 8) (hj : j < 8)
    (h : bank base 3 i = bank base 3 j) : i = j := by
  have he := (spread base i j).mp h
  omega

end MathBooks.Discrete.S4_5

/-!
Where the lane bound enters. Lanes 0 and 8 reach the same bank at stride three even though their indices differ. Restricting both lanes to the first eight makes equality modulo eight ordinary equality. At stride two the period is only four, so even lanes 0 and 4 coincide.

Reading note. Changing the base rotates every bank number together. The theorem quantifies over the base before comparing lanes, so the conclusion applies to every such rotation.

### 4.6 · Correctness of reversible encoding

The left inverse from Section 2.3 gives a correctness condition for encryption. If an encoder E and decoder D share the right key, decoding any encoded message must recover that message. Fix a key and view the two operations as functions between a message type M and an output type C. This section studies their composition. A Boolean example lets us inspect every input. It makes no claim about confidentiality or suitability for protecting data.

A reversible bit operation. A toggle exchanges the two possible bit values. Applying it again restores each original bit, so the second toggle is a left inverse. The argument from Section 2.3 now gives injectivity. This is a statement about recoverability of the input.
-/

namespace MathBooks.Discrete.S4_6

def RoundTrip {M C : Type} (enc : M → C) (dec : C → M) : Prop :=
  ∀ m, dec (enc m) = m

/-!
Theorem 4.6.1. A decoder forces injectivity. If enc and dec satisfy RoundTrip, then any two messages with equal encodings are equal.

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
Example 4.6.2. A one-bit operation. Prove the round trip for toggling a bit twice.

Solution. Starting from false gives true and then false. Starting from true gives false and then true. These cases exhaust Bool. The same operation serves in both directions.
-/

theorem toggle : RoundTrip Bool.not Bool.not := by
  intro b
  cases b <;> rfl

/-!
Exercise 4.6.3. A two-stage interface. If each of two successive conversions has a decoder, give a decoder for their composite and prove correctness.

Hint. Undo the last conversion first.

Solution. Undo the outer conversion first. Its input was the output of the inner conversion, which is an allowed instance of the outer law. Undoing the inner stage then returns the initial message.
-/

theorem layers {A B C : Type} (f : A → B) (g : B → C)
    (u : B → A) (v : C → B) (hf : RoundTrip f u)
    (hg : RoundTrip g v) : RoundTrip (g ∘ f) (u ∘ v) := by
  intro x
  change u (v (g (f x))) = x
  rw [hg, hf]

/-!
Exercise 4.6.4. Unused outputs. Find a correct interface that cannot produce every value of its output type.

Hint. Give the output type an extra coordinate ignored by the decoder.

Solution. Send a bit b to the pair (b,false) and decode by projection. The first coordinate immediately gives back b. The pair (true,true) is impossible because the second coordinate of an encoding is always false.
-/

theorem spare :
    RoundTrip (fun b : Bool => (b, false)) Prod.fst ∧
    ¬ ∃ b : Bool, (b, false) = (true, true) := by
  exact ⟨fun _ => rfl, by decide⟩

end MathBooks.Discrete.S4_6

/-!
Why the reverse order matters. If f acts first and g second, undo g before f so the first decoder receives an output it knows how to reverse. For the map b ↦ (b,false), the pair (true,true) is unreachable. A right inverse would have to provide a preimage even for that pair.

Reading note. A left inverse says what the decoder does on the image. A separately specified right inverse would control all outputs, including pairs that the encoder never emits.

### 4.R · Synchronizing two clocks

One event fires at times congruent to two modulo five. Another fires at times congruent to three modulo seven. The two clocks read the same nonnegative integer time. Find one simultaneous event, then prove a period and a uniqueness statement. Together these steps solve a concrete Chinese remainder problem. The small periods let us prove a statement about every time without writing a general solver.

A shorter list of candidates. The first clock restricts time to 5q + 2. Each increment of q therefore advances the second reading by five. Trying q = 0,1,2,3 gives readings 2,0,5,3 modulo seven. The last reaches the target at time 17.
-/

namespace MathBooks.Discrete.S4_R

def sync (t : Nat) : Prop := t % 5 = 2 ∧ t % 7 = 3

/-!
Theorem 4.7.1. A complete characterization. The clocks fire together at t exactly when t has remainder 17 modulo 35.

Proof. Write t = 5q + 2 using the first clock. The second requires 5q ≡ 1 (mod 7). Since 5·3 ≡ 1, this means q ≡ 3 (mod 7). Substituting q = 7k + 3 gives t = 35k + 17. Conversely, removing 35k preserves both readings and 17 has the required two remainders.
-/

theorem simultaneous (t : Nat) : sync t ↔ t % 35 = 17 := by
  unfold sync
  omega

/-!
Example 4.7.2. First coincidence. Prove that 17 is the first nonnegative time at which both events occur.

Solution. The two direct remainder calculations certify 17. For any successful t, the characterization gives remainder 17. The remainder cannot exceed t because the quotient contributes a nonnegative multiple of 35.
-/

theorem first : sync 17 ∧ ∀ t, sync t → 17 ≤ t := by
  constructor
  · exact (simultaneous 17).mpr rfl
  · intro t h
    have hr := (simultaneous t).mp h
    omega

/-!
Exercise 4.7.3. One period. Prove that a time below 35 is successful exactly when it is 17.

Hint. Use the two congruences to narrow a single period.

Solution. In the first period, dividing by 35 gives quotient zero. Replace the remainder by the time itself in the characterization. Keeping the equivalence also proves existence within the specified period.
-/

theorem inRange (t : Nat) (h : t < 35) : sync t ↔ t = 17 := by
  rw [simultaneous, Nat.mod_eq_of_lt h]

/-!
Exercise 4.7.4. Next coincidence. Given any successful t, prove success at t + 35 and rule out every intermediate success.

Hint. Compare successive representatives of the same residue class modulo 35.

Solution. Adding 35 leaves the residue unchanged. If u were another successful time, u and t would have identical remainder modulo 35. A positive gap between them would therefore be at least one full period.
-/

theorem nextTime (t : Nat) (h : sync t) :
    sync (t + 35) ∧ ∀ u, t < u → u < t + 35 → ¬ sync u := by
  have ht := (simultaneous t).mp h
  constructor
  · rw [simultaneous]
    omega
  · intro u hu hv hs
    have he := (simultaneous u).mp hs
    omega

end MathBooks.Discrete.S4_R

/-!
Measuring the gap. The next meeting after 17 is at 52. Any two meetings differ by a multiple of 35 because both have remainder 17. A positive gap must therefore be at least 35. By contrast, periods four and six can share a smaller period of twelve.

Reading note. With overlapping factors, two readings can disagree on a shared smaller clock. For instance, an even time cannot have an odd remainder modulo four. Check compatibility before searching for a period.

## 5. Induction and recursion

[Read chapter 5](books/Discrete.pdf#page=51)

Prerequisites. Recursive definitions, sums and the two directions of an equivalence.

A recursive call tells us what the induction hypothesis must do. Follow that principle from a growing square of tiles to a compiler that executes its output on a stack.

Workshop. Trace the stack below a pending addition. In §5.R leave an extra value on the stack and test that it survives compilation.

Scope. The machine in §5.R evaluates the given expression language. The stack and remaining instructions are arbitrary.

### 5.1 · Building squares one border at a time

Place unit tiles in a square. To increase its side from n to n + 1, attach two strips of length n and a corner. The new border contributes 2n + 1 tiles. This gives a recursive definition of the sum of the first n positive odd integers. Mathematical induction turns the picture into a proof. Establish the initial case, then justify the passage from any particular size to its successor.

Accounting for the corner. A four-by-four square contains sixteen tiles. Adding two strips of four leaves one corner uncovered. That last tile brings the total to twenty-five. Counting two full strips of five would count their common corner twice and incorrectly predict twenty-six.

Two ways to grow. The difference between the areas of the squares of sides eight and twelve is 80. Corner-aligned growth adds borders of 17,19,21,23 tiles. Concentric growth instead passes through side ten, adding rings of 36 and 44 tiles. Both partitions count the same area difference.
-/

namespace MathBooks.Discrete.S5_1

def odds : Nat → Nat
  | 0 => 0
  | n+1 => odds n + (2*n + 1)

/-!
Theorem 5.1.1. The odd sum identity. For every natural n, the sum of the first n odd numbers is n².

Proof. The empty sum equals 0². Suppose the sum through n terms equals n². The next term is 2n + 1, so the new sum equals n² + n + n + 1. Distributing both factors of (n + 1)(n + 1) produces precisely these four terms. This completes the step.
-/

theorem square (n : Nat) : odds n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [odds, ih, Nat.add_mul, Nat.mul_add]
    simp only [Nat.one_mul, Nat.mul_one, Nat.two_mul]
    omega

/-!
Example 5.1.2. Counting a border. How many tiles lie in a 12 by 12 square outside its concentric 8 by 8 square?

Solution. Subtract the two areas. The four successive borders add 17, 19, 21 and 23 tiles, for a total of 80. Moving the inner square does not change the area difference while it stays inside.
-/

theorem border : odds 12 - odds 8 = 80 := by decide

/-!
Exercise 5.1.3. Two steps at once. Find the increment from n terms to n + 2 terms.

Hint. Apply the one-step recursion twice.

Solution. The next odd numbers are 2n + 1 and 2n + 3. Their sum is 4n + 4. Unfold the defining equation twice so that the original sum appears as a common term.
-/

theorem twoSteps (n : Nat) :
    odds (n+2) = odds n + 4*n + 4 := by
  rw [odds, odds]
  omega

/-!
Exercise 5.1.4. Growth without subtraction. Prove that the sum of the first n odd numbers is at least n.

Hint. Compare the square formula with its base separately at zero.

Solution. Both sides start at zero. Assume the old sum is at least n. Every new border contributes at least one, so the new sum is at least n + 1. This proof works for every sequence of positive integer increments.
-/

theorem lower (n : Nat) : n ≤ odds n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [odds]; omega

end MathBooks.Discrete.S5_1

/-!
Two additions in one step. Starting with n terms, the next pair adds (2n + 1) + (2n + 3) = 4n + 4. At n = 0 the pair is 1 and 3, which already gives four. This initial check catches a shift in the indexing of the odd numbers.

Reading note. An index can count terms or name the final term. The expression 2n + 1 belongs to the transition from n terms to n + 1 terms.

### 5.2 · Strong induction and the first gap

A machine sells tokens in packs of three and five. Which totals become possible once the order is large enough? Strong induction allows a step at n to use every smaller case. Its connection with well-ordering is concrete. If some admissible total fails, the set of failures has a least member. Reducing that member to a smaller failure contradicts minimality. The phrase “admissible total” must survive the reduction.

Three base cases. The totals 8,11,14,… start one chain, 9,12,15,… a second, and 10,13,16,… a third. Each step adds a pack of three. Reducing n by three is legitimate once n reaches eleven, because the new total remains at least eight and is strictly smaller.
-/

namespace MathBooks.Discrete.S5_2

def attainable (n : Nat) : Prop :=
  ∃ a b : Nat, n = 3*a + 5*b

/-!
Lemma 5.2.1. A complete tail. Every natural number n at least 8 is attainable.

Proof. Orders of 8, 9 and 10 use one of each pack, three small packs and two large packs, respectively. For n at least 11, reduce the target by three. The new target is at least eight and strictly smaller. Use its representation and increase the small-pack count by one.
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
    · obtain ⟨a, b, hab⟩ := ih (n-3) (by omega) (by omega)
      exact ⟨a+1, b, by omega⟩

/-!
Example 5.2.2. Fulfilling a request. Give an explicit order for 47 tokens using exactly four large packs.

Solution. Four large packs supply 20 tokens. The remaining 27 require nine small packs. The witness records the small packs first, so the order of the counts matters.
-/

theorem order47 : ∃ a : Nat, 47 = 3*a + 5*4 :=
  ⟨9, rfl⟩

/-!
Exercise 5.2.3. Sharp threshold. Prove that seven cannot be ordered.

Hint. How many packs of five can fit below eight?

Solution. Two large packs already exceed seven. With one large pack the remaining two cannot be supplied in threes. With none, seven itself would have to be a multiple of three. These cases exhaust all possible orders.
-/

theorem gap : ¬ attainable 7 := by
  rintro ⟨a, b, h⟩
  omega

/-!
Exercise 5.2.4. Descent principle. Suppose every natural satisfying P has a smaller natural satisfying P. Show that P holds nowhere.

Hint. If a least witness existed, what smaller witness would the hypothesis supply?

Solution. Fix n and suppose the conclusion holds for every smaller input. A witness for P at n would give a smaller witness. Apply the induction hypothesis there to derive a contradiction. This proves the impossibility of perpetual descent without selecting an infinite sequence.
-/

theorem descent (P : Nat → Prop)
    (step : ∀ n, P n → ∃ m, m < n ∧ P m) (n : Nat) : ¬ P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    obtain ⟨m, hm, hp⟩ := step n hn
    exact ih m hm hp

end MathBooks.Discrete.S5_2

/-!
The last unattainable total. Seven fails because zero large packs leave seven and one large pack leaves two, neither divisible by three. More large packs overshoot. Since every total from eight onward is attainable, seven is the largest failure. Descent could never continue through zero, which has no smaller natural.

Reading note. Subtracting three preserves a residue class. Checking only eight would leave two other classes untreated. The interval of three consecutive starting values is doing real work.

### 5.3 · Proofs that follow a tree

A full binary tree consists of a tip or a fork joining two smaller trees. The two children are ordered and may have different shapes. A structural recursion describes a function by giving its value on each constructor. Structural induction follows the same pattern. At a fork we receive two induction hypotheses, one for each child. Count tips and forks separately and watch what happens when two components merge.

Reading a tree proof. For the fork joining one tip to a pair of tips, the child counts are (1,0) and (2,1), written as tips and forks. Joining adds the counts and then one new fork, giving (3,2). Reflection exchanges the children and leaves that calculation unchanged.
-/

namespace MathBooks.Discrete.S5_3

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
Theorem 5.3.1. The extra tip. Every full binary tree has exactly one more tip than fork.

Proof. A tip gives the pair of counts (1, 0). At a fork, the two children contribute one extra tip apiece by induction. Joining adds one fork and leaves all tips in place. The excess drops from two to one.
-/

theorem balance (t : Tree) : tips t = forks t + 1 := by
  induction t with
  | tip => rfl
  | fork a b ha hb => simp only [tips, forks, ha, hb]; omega

/-!
Example 5.3.2. An uneven tree. Mirror a fork whose left child is a tip and whose right child joins two tips.

Solution. The right fork becomes the left fork. Its children exchange places, which is invisible because both are tips. The original left tip moves to the right.
-/

theorem uneven :
    mirror (fork tip (fork tip tip)) = fork (fork tip tip) tip :=
  rfl

/-!
Exercise 5.3.3. Conservation. Show that mirroring preserves the number of tips.

Hint. At a fork, compare the two recursive counts in reverse order.

Solution. A single tip is fixed. At a fork, replace each mirrored child count by the original count using its induction hypothesis. The remaining equality exchanges the two addends, so commutativity finishes the proof.
-/

theorem sameTips (t : Tree) : tips (mirror t) = tips t := by
  induction t with
  | tip => rfl
  | fork a b ha hb => simp only [mirror, tips, ha, hb, Nat.add_comm]

/-!
Exercise 5.3.4. Recovering the shape. Prove that mirroring twice restores the entire tree.

Hint. Check where each branch goes after the second exchange.

Solution. At each fork, two swaps restore the child order. The children themselves have each been mirrored twice, so both induction hypotheses apply. A tip is unchanged throughout. The result recovers all constructor positions, which is stronger than preserving any one count.
-/

theorem twice (t : Tree) : mirror (mirror t) = t := by
  induction t with
  | tip => rfl
  | fork a b ha hb => simp only [mirror, ha, hb]

end MathBooks.Discrete.S5_3

/-!
A count forgets the shape. A fork with a lone tip on the left and a pair on the right has three tips. Its reflection also has three, yet the lone tip has moved. Recovering the tree requires a second reflection, which restores the child order at every fork.

Reading note. The full binary hypothesis matters. A unary node above a single tip would change the number of internal nodes without adding a tip. The constructors exclude that case.

### 5.4 · Exponentiation by repeated squaring

Store an exponent in a list of bits, least significant first. The empty list represents zero. A leading false doubles the value of the remaining list, while true doubles it and adds one. This recursion suggests a fast algorithm. Compute the power for the tail once. Square the result and, for an odd exponent, multiply once more by the base. Recursion terminates because each call removes a bit.

Counting multiplications. On the three bits representing five, the recurrence performs one square per bit and one extra multiplication for each true bit. That gives three squares and two extra multiplications, counting the initial square of one. This count treats multiplication as a single operation regardless of operand length.
-/

namespace MathBooks.Discrete.S5_4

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
Theorem 5.4.1. Correctness of repeated squaring. For every natural base and every bit list, the algorithm computes the base raised to the decoded exponent.

Proof. The empty list gives the zeroth power, one. Suppose the tail represents n and the recursive call returns x to the power n. Its square is x to the power n + n. If the low bit is false, this is the desired power. If true, multiplying by x supplies the extra unit of exponent.
-/

theorem powerSpec (x : Nat) (bs : List Bool) :
    power x bs = x ^ decode bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [power, decode, ih, Nat.two_mul, Nat.pow_add]

/-!
Example 5.4.2. Trace the algorithm. Evaluate the power of 3 for the bits \[true, false, true\].

Solution. The bits represent 1 + 4 = 5. Returning from the deepest call, the high bit gives 3, the middle bit gives 9 and the low bit gives 9 × 9 × 3 = 243.
-/

theorem tracePower : power 3 [true,false,true] = 243 := rfl

/-!
Exercise 5.4.3. Padding the high end. Show that appending a false bit leaves the decoded exponent unchanged.

Hint. Follow the last zero through the binary recursion.

Solution. For the empty list a single zero bit still represents zero. Otherwise the low bit is unchanged. By induction the padded tail represents the same number, so doubling and adding the low bit gives the old exponent.
-/

theorem pad (bs : List Bool) :
    decode (bs ++ [false]) = decode bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [decode, ih]

/-!
Exercise 5.4.4. Factor a product. Prove that the algorithm on a product of two bases returns the product of the two separate answers at the same bit list.

Hint. Apply the specification to three different bases.

Solution. Convert each execution into its ordinary power using the specification. All three exponents are identical. Distribute that exponent over the product of bases using the multiplication law for natural powers.
-/

theorem product (x y : Nat) (bs : List Bool) :
    power (x*y) bs = power x bs * power y bs := by
  rw [powerSpec, powerSpec, powerSpec, Nat.mul_pow]

end MathBooks.Discrete.S5_4

/-!
A shared exponent. After applying the power specification, all three calls involve the same exponent n. The power of a product equals the product of those powers. Padding at the high end adds a recursive step but leaves n unchanged, as the decoder comparison in E.5 also explains.

Reading note. Appending a zero leaves the answer unchanged, but prepending a zero doubles the exponent. The position of a bit in the list encodes its place value.

### 5.5 · Finding an invariant for an accumulator

A loop begins with counter n and accumulator a. While the counter is positive, it decrements the counter and adds three to the accumulator. An invariant is a quantity or proposition preserved by each transition. A variant is a quantity that strictly decreases in a well-founded order. Here the expression a + 3n tracks the final output, and n itself guarantees termination. Tail recursion makes both arguments visible.

Watching an invariant. At state (4,7) the quantity a + 3n equals 19. At (3,10) the accumulator gains precisely what the counter term loses. The same cancellation continues to (0,19). The counter supplies a separate guarantee that this process must end.
-/

namespace MathBooks.Discrete.S5_5

def run : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => run n (a+3)

/-!
Theorem 5.5.1. Total correctness. For every initial counter n and accumulator a, the run returns a + 3n.

Proof. At counter zero the return value is a. Assume the formula holds at n for every accumulator. One transition from n + 1 leaves counter n and accumulator a + 3. Apply the hypothesis with that new accumulator to obtain (a + 3) + 3n. Regrouping gives the desired formula.
-/

theorem runSpec (n a : Nat) : run n a = a + 3*n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [run, ih]; omega

/-!
Example 5.5.2. Checking a trace. Start at counter 4 and accumulator 7. What value is returned?

Solution. The states progress through (3, 10), (2, 13), (1, 16) and (0, 19). Every state has invariant value 19, so the terminal accumulator is 19.
-/

theorem traceValue : run 4 7 = 19 := rfl

/-!
Exercise 5.5.3. Restarting a loop. Prove that running for m steps and then n more steps has the same result as one run of length m + n.

Hint. Track the offset of the second run, not just its length.

Solution. The first run ends at a + 3m. Starting the second there gives a + 3m + 3n. By distributivity this is a + 3(m + n), the output of the combined run.
-/

theorem restart (a m n : Nat) :
    run n (run m a) = run (m+n) a := by
  simp only [runSpec]
  omega

/-!
Exercise 5.5.4. Recovering the start. Two runs of the same length return equal outputs. Prove that their initial accumulators agreed.

Hint. Rewrite both answers with the same added contribution.

Solution. Replace each output by its specification. The equality has the same additive term 3n on both sides. Cancel it to recover equality of the initial values. No subtraction of natural numbers is necessary.
-/

theorem recover (n a b : Nat) (h : run n a = run n b) :
    a = b := by
  rw [runSpec, runSpec] at h
  omega

end MathBooks.Discrete.S5_5

/-!
Equal lengths matter. Starting at 3 for one step and starting at 0 for two steps both produce 6. Thus the output alone does not determine the starting value. With a fixed step count n, the same 3n was added in both runs and can be canceled.

Reading note. Fixing a before induction gives a hypothesis about the wrong accumulator. The command generalizing a keeps the hypothesis available at every value that a recursive call might receive.

### 5.R · Compiling arithmetic expressions

Can a compiler change the evaluation order of an expression and still preserve its value? Use expressions built from numerals and addition. A stack machine pushes numerals and replaces the top two entries by their sum. Addition on a short stack leaves it unchanged by convention. The compiler takes a continuation k, a list of instructions still to run. The key claim concerns every initial stack and every continuation.

A stack trace. Write the top of the stack first. The three pushes give \[2\], \[3,2\] and \[5,3,2\]. The instruction none means add, so the next two stacks are \[8,2\] and \[10\]. Any entries originally below these operands remain untouched.
-/

namespace MathBooks.Discrete.S5_R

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
Theorem 5.6.1. Compiler correctness. Running the compiled expression with suffix k equals pushing its value and then running k.

Proof. A literal emits a push. For a sum, apply the first child’s hypothesis with the code for the second child and addition as suffix. Apply the second hypothesis to the enlarged stack. The addition now sees both values, replaces them by their sum and continues with k.
-/

theorem compileOK (e : Expr) (k : Code) (s : List Nat) :
    exec (emit e k) s = exec k (value e :: s) := by
  induction e generalizing k s with
  | lit n => rfl
  | plus x y hx hy => rw [emit, hx, hy]; rfl

/-!
Example 5.6.2. Inspect the code. What instructions implement 2 + (3 + 5) with empty suffix?

Solution. Emit the left literal first. The nested sum contributes two pushes and an addition. A second addition combines its result with 2. A missing operand in an instruction, represented by none, denotes addition.
-/

theorem emitted :
    emit (plus (lit 2) (plus (lit 3) (lit 5))) [] =
      [some 2, some 3, some 5, none, none] := rfl

/-!
Exercise 5.6.3. A closed program. Prove that execution with empty suffix and stack yields the singleton list containing the expression value.

Hint. Specialize the compilation invariant to the two empty lists.

Solution. Specialize the general theorem to the empty suffix and empty stack. Execution of an empty suffix returns the stack unchanged. It contains exactly the value just pushed.
-/

theorem closed (e : Expr) : exec (emit e []) [] = [value e] := by
  rw [compileOK]
  rfl

/-!
Exercise 5.6.4. Reorder operands. Show that swapping the two subexpressions of a sum preserves the result in every stack and continuation context.

Hint. Use addition commutativity only after applying the stack invariant.

Solution. Apply compiler correctness to both programs. Their suffixes agree and their stacks differ only in the top expression. The two candidate top values are equal by commutativity of addition, so executing the common suffix produces identical results.
-/

theorem swap (x y : Expr) (k : Code) (s : List Nat) :
    exec (emit (plus x y) k) s = exec (emit (plus y x) k) s := by
  rw [compileOK, compileOK, value, value, Nat.add_comm]

end MathBooks.Discrete.S5_R

/-!
Which instruction may commute?. A swap preserves addition because both orders leave the same sum on top before the continuation starts. For natural subtraction, 5 − 3 gives 2 and 3 − 5 gives 0. An empty continuation can already distinguish these results.

Reading note. Proving correctness only for an empty initial stack would block the second child. Its input already contains the first result. The stronger theorem supplies exactly the missing induction hypothesis.

## 6. Counting

[Read chapter 6](books/Discrete.pdf#page=61)

Prerequisites. Lists, powers and induction on natural numbers.

When two formulas count the same objects, build the translation between the two descriptions. Then make the role of order, repetition and empty choices explicit in the code.

Workshop. Choose two loads differing by at least two. In §6.R track only the pairs created or lost by moving a single job.

Scope. The counting functions implement specified recurrences. Counting list positions allows repeated labels.

### 6.1 · Counting choices by construction

A design laboratory offers a list of fabrics and a list of cuts. Pair each fabric with every cut by building one row of pairs and appending all remaining rows. Disjoint alternatives contribute a sum. A sequence of choices with a fixed number of options at each stage contributes a product. Our lists count positions, so repeated labels count separately. Use distinct labels if the objects themselves must be distinct.

Where ten comes from. To choose two objects from five, set one object aside. Committees containing it need one of the four remaining objects. Committees omitting it choose two of those four in six ways. The entries four and six in row four therefore produce ten in row five.

When labels repeat. Two swatches both labeled 4 and two cuts labeled 1 and 2 give four position pairs. The printed labels are (4,1), (4,2), (4,1), (4,2). There are only two distinct labels for the pairs, even though the catalogue has four entries.
-/

namespace MathBooks.Discrete.S6_1

def grid (ys : List Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => ys.map (fun y => (x,y)) ++ grid ys xs

/-!
Theorem 6.1.1. Product rule for lists. The grid of two finite lists has length equal to the product of their lengths.

Proof. With no fabrics there are no pairs. Suppose the remaining fabrics produce the predicted number of pairs. A new fabric contributes one row with exactly as many entries as there are cuts. Appending adds lengths. Expanding (1 + number of remaining fabrics) times the number of cuts gives that same sum.
-/

theorem gridSize (xs ys : List Nat) :
    (grid ys xs).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    simp only [grid, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

/-!
Example 6.1.2. Read the output. List all results for fabrics 4 and 7 with cuts 1 and 2, in the order produced.

Solution. Keep the first coordinate fixed at 4 while the second runs through the two cuts. Repeat for 7. The result has two rows, each of length two, with the fabric changing more slowly than the cut.
-/

theorem small :
    grid [1,2] [4,7] = [(4,1),(4,2),(7,1),(7,2)] := rfl

/-!
Exercise 6.1.3. A missing choice. Prove that a catalog with no cuts has no pairs, however many fabrics it offers.

Hint. Inspect the factor counting cuts.

Solution. The product rule makes the length equal to the fabric count times zero. A nonempty list has successor length, so zero length forces the entire grid to be empty.
-/

theorem noCuts (xs : List Nat) : grid [] xs = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [gridSize]
  simp

/-!
Exercise 6.1.4. Changing the stage order. Show that interchanging the two input lists preserves the output length.

Hint. Convert the lengths to a product before exchanging the inputs.

Solution. Apply the product rule before and after the exchange. This gives products in opposite orders, which agree by commutativity. Individual pairs exchange coordinates, so the equality claimed concerns the counts.
-/

theorem exchange (xs ys : List Nat) :
    (grid ys xs).length = (grid xs ys).length := by
  rw [gridSize, gridSize, Nat.mul_comm]

end MathBooks.Discrete.S6_1

/-!
Rows of different lengths. Suppose the first fabric permits two cuts and the second permits three. The catalogue has five entries. Multiplying the two fabrics by three would count a nonexistent option for the first fabric. Adding row lengths works even when no common row length exists.

Reading note. When later options depend on earlier choices, draw rows of unequal lengths. Add those row lengths first. Multiplication follows only when the row length is constant.

### 6.2 · When some box must overflow

Represent a distribution by a list of occupancies. Each entry is a natural number, including zero for an empty box. The length counts boxes, and the sum counts objects. The generalized pigeonhole principle forces an entry above a proposed capacity whenever the total exceeds capacity times length. Its proof can be constructive. Inspect the first entry and, if it fits, pass the surplus to the tail.

How strong is the guarantee?. Loads 5,5,5,4,4 distribute all 23 jobs across five servers while keeping each load at most five. Thus the guaranteed lower bound of five cannot be improved to six. Removing a server with at most four jobs leaves at least nineteen jobs for four servers.
-/

namespace MathBooks.Discrete.S6_2

/-!
Theorem 6.2.1. An overloaded box. If a list of natural counts has sum greater than its length times k, an entry exceeds k.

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
Example 6.2.2. Server loads. Twenty-three jobs are assigned to five servers. Prove that one receives at least five jobs.

Solution. If each server received four jobs or fewer, the total could reach only twenty. Apply the result with k equal to four. An entry greater than four is at least five because occupancies are integral.
-/

theorem servers (xs : List Nat) (a : xs.length = 5)
    (b : xs.sum = 23) : ∃ x ∈ xs, 5 ≤ x :=
  overflow xs 4 (by rw [a, b]; decide)

/-!
Exercise 6.2.3. What happens at equality? Exhibit four boxes with total twelve in which no entry exceeds three.

Hint. Try a constant load at the boundary.

Solution. Fill every box exactly to capacity. The resulting list has length four and sum twelve. Any member must equal three. This example rules out replacing the strict surplus assumption by a weak inequality.
-/

theorem exactFit :
    ∃ xs : List Nat, xs.length = 4 ∧ xs.sum = 12 ∧
      ∀ x ∈ xs, x ≤ 3 := by
  exact ⟨[3,3,3,3], rfl, rfl, by simp⟩

/-!
Exercise 6.2.4. Take the contrapositive. If all entries are at most k, prove the capacity bound on their sum.

Hint. For the induction step, bound the head and tail separately.

Solution. Suppose the sum violated the bound. The overflow theorem gives a particular member larger than k. Apply the assumed bound to precisely this member. The two inequalities are incompatible.
-/

theorem capacity (xs : List Nat) (k : Nat)
    (h : ∀ x ∈ xs, x ≤ k) : xs.sum ≤ xs.length*k := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨x, hx, hk⟩ := overflow xs k bad
  exact Nat.not_lt_of_ge (h x hx) hk

end MathBooks.Discrete.S6_2

/-!
At exact capacity. Four boxes of capacity three can hold twelve objects without any overflow. Adding a thirteenth forces a box above capacity. The empty list also satisfies the capacity inequality, since both its total and its length are zero for any proposed capacity.

Reading note. To force an occupancy of at least r + 1, use capacity r. Recording empty boxes keeps the denominator fixed when comparing different assignments of the same objects.

### 6.3 · Ordering a selection

Choose k different candidates from n. An ordered selection fills distinct roles. An unordered selection forms a committee. Write P(n,k) for the first count and C(n,k) for the second. Filling a role leaves n − 1 candidates. For committees, split according to whether a distinguished candidate joins. Both counts equal one when k is zero. With no candidates and a positive demand, both vanish.

The extra choice. Take an ordered selection of j distinct people from m and mark one of the m people. A new person extends the selection to length j + 1. A repeated person instead identifies one of its j positions. Partitioning these choices proves the additive identity used by shift.
-/

namespace MathBooks.Discrete.S6_3

def perm : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => (n+1)*perm n k
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

/-!
Theorem 6.3.1. Ordering factor. For all natural n and k, P(n,k) equals C(n,k) times k factorial.

Proof. There are k! ways to order a committee of size k. To see the same factor directly in the recurrences, extend any ordered list of j different names from m candidates by one name. There are m choices. Exactly j are forbidden and the rest produce all lists of length j + 1 once each. Thus P(m,j+1) + jP(m,j) = mP(m,j). Both sides vanish for j > m. This identity also follows by induction on m, removing the first name when j is positive.

Now induct on n for all k together. An empty team has one ordering. No nonempty team can be chosen from zero candidates. By Pascal’s split, C(n+1,k+1)(k+1)! equals (k+1)P(n,k) + P(n,k+1), using induction on both terms. The identity just proved reduces this to (n+1)P(n,k), exactly P(n+1,k+1).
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
Example 6.3.2. Assigning roles. How many committees and how many ordered teams of three can seven students form?

Solution. The role choices give 7 × 6 × 5 = 210. Each three-person committee gives six orders, so dividing by six gives 35 committees.
-/

theorem teams : choose 7 3 = 35 ∧ perm 7 3 = 210 := by decide

/-!
Exercise 6.3.3. Impossible requests. Prove P(n,k) vanishes for k greater than n.

Hint. Follow k and n down together until the supply runs out.

Solution. If n is zero then k must be positive. Otherwise remove one role and one candidate. The remaining request still exceeds the supply, so its count vanishes by induction. Multiplication by the initial supply preserves zero.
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
Exercise 6.3.4. Fill every role. Prove the count of teams of size n chosen in order from n candidates is n!.

Hint. Compare the first-role recurrence with the factorial recurrence.

Solution. There is one empty order. For n + 1 candidates, select the first person in n + 1 ways and order the remaining n by induction. This is precisely the factorial recursion.
-/

theorem fullOrder (n : Nat) : perm n n = fact n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [perm, ih, fact]

end MathBooks.Discrete.S6_3

/-!
Impossible committees. If k exceeds n, there are no ordered selections. The ordering factor gives zero as the product of the committee count and k factorial. A factorial starts at one and multiplies only positive factors, so the committee count must vanish too. The empty committee remains possible at n = k = 0.

Reading note. The auxiliary equality P(m,j + 1) + jP(m,j) = mP(m,j) counts possible extensions, including the j forbidden repeats. Its additive form also works when j exceeds m.

### 6.4 · Summing a row of Pascal’s triangle

In the product of n copies of (1 + x), a term x to the power k arises by choosing x from k factors. The coefficient C(n,k) therefore counts k-element subsets. In a new row, each coefficient is the sum of two neighbors above it. Let rowPart(n,k) add the coefficients from index zero through k, including both endpoints. Extending coefficients by zero beyond the row simplifies the boundary.

A partial row. The coefficients of row three are 1,3,3,1. The prefix ending at index two therefore has sum seven. Pascal’s split computes the same seven by adding the first two entries of row two, totaling three, to the first three entries of that row, totaling four.
-/

namespace MathBooks.Discrete.S6_4

def c : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => c n k + c n (k+1)
def rowPart (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => rowPart n k + c n (k+1)

/-!
Lemma 6.4.1. A shifted sum. For all n and k, rowPart(n + 1,k + 1) equals rowPart(n,k) plus rowPart(n,k + 1).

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
Example 6.4.2. Small subsets. How many subsets of a six-element set have size at most two?

Solution. The empty set contributes one, singletons contribute six, and pairs contribute fifteen. Adding these gives 22. The prefix endpoint includes pairs.
-/

theorem smallSets : rowPart 6 2 = 22 := by decide

/-!
Exercise 6.4.3. Beyond the boundary. Prove C(n,k) is zero whenever k exceeds n.

Hint. Look at the two entries directly above an out-of-range entry.

Solution. In row zero every positive index vanishes. Moving from n to n + 1, an out-of-range entry has positive index. Both parent indices exceed n, so the two entries vanish by induction. Pascal’s rule gives zero.
-/

theorem outside (n k : Nat) (h : n < k) : c n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [c, ih k (by omega), ih (k+1) (by omega)]

/-!
Exercise 6.4.4. All subsets. Deduce that the sum of row n equals 2 to the power n.

Hint. Use the row-doubling identity with row zero as the seed.

Solution. The initial row sums to one. In the shifted identity put k equal to n. The longer old prefix extends only by a zero coefficient, so both old prefixes equal the full old sum. Doubling yields the next power of two.
-/

theorem rowSum (n : Nat) : rowPart n n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shifted, rowPart, outside n (n+1) (by omega),
      ih, Nat.pow_succ]
    omega

end MathBooks.Discrete.S6_4

/-!
The extra zero. To sum row three, the shifted formula uses two prefixes of row two. One contains 1,2,1. The other contains 1,2,1,0 because no three-element subset of a two-element set exists. Their sum is 4 + 4 = 8, agreeing with the direct row total.

Reading note. Evaluating a polynomial at one adds its coefficients. The row sum is thus the counting counterpart of evaluating the expansion of (1 + x) to the power n at x = 1.

### 6.5 · Repetition and separators

Suppose n indistinguishable tiles are distributed among b + 1 labeled trays. Separate the tray contents by b bars. Adjacent bars mark an empty tray, and an end bar marks an empty end tray. A string of n stars and b bars records precisely one distribution. Define ways by considering its first symbol. When one symbol type runs out, only one continuation remains. Let C count subsets of positions by Pascal’s rule.

An empty middle tray. Place two stars, two adjacent bars, then three stars. The occupancies are (2,0,3). Choosing bar positions three and four reconstructs this arrangement uniquely. Removing the first symbol reduces either the star count or the bar count, according to which symbol came first.
-/

namespace MathBooks.Discrete.S6_5

def ways : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, b+1 => ways n (b+1) + ways (n+1) b
def c : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => c n k + c n (k+1)

/-!
Theorem 6.5.1. Stars and bars. The distribution count ways(n,b) equals C(n + b,b).

Proof. Choose the b separator positions among n + b slots. Filling every remaining slot by a star recovers the distribution. Algebraically, with no stars all slots are separators, and with no bars the choice is empty. With both symbols present, the two smaller problems are precisely the two terms in Pascal’s rule. The proof uses nested induction.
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
Example 6.5.2. Empty trays allowed. Count allocations of five tiles to three trays.

Solution. Two bars make three trays. Choose their two positions among seven slots. There are 7 × 6 divided by 2, or 21, possible allocations.
-/

theorem trays : ways 5 2 = 21 := by rw [starsBars]; decide

/-!
Exercise 6.5.3. Positive occupancies. Count allocations of five tiles to three trays if every tray receives at least one tile. Verify the reduced count.

Hint. Reserve one tile in every tray before counting freely.

Solution. Reserve one tile per tray. Removing these three tiles leaves a distribution of two tiles, and restoring them reverses the operation. Choose two bar positions among four slots, giving six.
-/

theorem reduced : ways 2 2 = 6 := by rw [starsBars]; decide

/-!
Exercise 6.5.4. Two trays. Show that two trays can receive n tiles in exactly n + 1 ways.

Hint. Choose how many tiles go in the first tray.

Solution. The first tray can hold any number from zero through n. That choice fixes the second tray. In the recurrence, adding a star increases the count by one because the branch with no bars remaining has only one continuation.
-/

theorem twoTrays (n : Nat) : ways n 1 = n+1 := by
  induction n with
  | zero => rw [ways]
  | succ n ih => rw [ways, ih, ways]

/-!
Lemma 6.5.5. Removing a compulsory tile. A positive triple with total five becomes a nonnegative triple with total two after subtracting one from each entry. Adding one to every entry is the inverse in both directions.

Proof. Three reserved tiles account for the difference between the two totals. On the positive side, subtraction never truncates. On the nonnegative side, the new coordinates are positive by construction. Thus the stars-and-bars count for the reduced problem also counts the original allocations.
-/

theorem reserveThree (x y z : Nat) :
    (0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z = 5 →
      (x-1)+(y-1)+(z-1) = 2 ∧ x-1+1 = x ∧ y-1+1 = y ∧ z-1+1 = z) ∧
    (x+y+z = 2 →
      0 < x+1 ∧ 0 < y+1 ∧ 0 < z+1 ∧ (x+1)+(y+1)+(z+1) = 5 ∧
      x+1-1 = x ∧ y+1-1 = y ∧ z+1-1 = z) := by
  omega


end MathBooks.Discrete.S6_5

/-!
Removing one from each tray. The positive triples summing to five correspond bijectively to nonnegative triples summing to two. Subtract one from each entry, then add one to undo the operation. The reduced triples are the three placements of a pair and the three placements of two singletons, giving six possibilities.

Reading note. An allocation to b trays uses b − 1 separators when b is positive. Parameterizing the model by separators keeps the case of one tray in the domain.

### 6.6 · Generating subsets without guessing

Assign a Boolean position to each item. A true entry selects the item, and false excludes it. Generate all masks of length n + 1 by taking every shorter mask twice, first with a leading false and then with a leading true. This order groups the results by the first decision. A fixed-size combination can be obtained by retaining just the masks with the desired number of true entries.

Two tests for a generator. A generator that prints every valid mask twice still satisfies the membership equivalence. Membership checks whether a word appears at least once. To certify enumeration without repetitions, we also need to know why two different generation paths cannot end at the same word.
-/

namespace MathBooks.Discrete.S6_6

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 =>
    (masks n).map (List.cons false) ++
    (masks n).map (List.cons true)

/-!
Theorem 6.6.1. Coverage and soundness. A Boolean list w occurs in masks(n) exactly when its length equals n.

Proof. At length zero the only output is the empty list. At length n + 1 each output has a head and a tail from the shorter generator. For the reverse direction, decompose the proposed list. Its tail has length n and hence is generated by induction. Its head selects the correct output block.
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
Example 6.6.2. Two choices. Write the complete ordered output with two positions.

Solution. The length-one output contains false and true, in that order. Prefix both first by false and then by true. The pair with only the second bit set precedes the pair with only the first bit set.
-/

theorem two :
    masks 2 = [[false,false],[false,true],[true,false],[true,true]] :=
  rfl

/-!
Exercise 6.6.3. Count the output. Show that the length of the output list is 2 to the power n.

Hint. Track the effect of prefixing each possible bit on list length.

Solution. The initial output contains one empty mask. Mapping a fixed prefix onto every mask preserves the number of entries. Appending the two equal-sized blocks doubles the old count. The power recurrence gives the formula.
-/

theorem outputSize (n : Nat) : (masks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [masks, List.length_append, List.length_map, List.length_map,
      ih, Nat.pow_succ]
    omega

/-!
Exercise 6.6.4. Three positions from four. Count the masks of length four containing exactly three true entries.

Hint. Choose the unique position that must be false.

Solution. Each such mask omits exactly one position. There are four possible omissions. The computation verifies the filter directly on the generated list, where counting true entries measures the size of the selected subset.
-/

theorem threeOfFour :
    ((masks 4).filter (fun w => w.count true == 3)).length = 4 :=
  by decide

/-!
Lemma 6.6.5. A two-branch list has no duplicate outputs. Let x and y be distinct labels. Prefix the lists in one duplicate-free family by x and those in another duplicate-free family by y. Their concatenation has no repeated list.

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
Theorem 6.6.6. Each mask occurs at most once. For every natural n, the generator of §6.6 has no repeated mask. Combined with generated, this gives every length-n mask exactly once.

Proof. The base list contains only the empty mask. At the next length, attach false to the first copy and true to the second. The two-branch lemma applies to the two copies of the smaller family, both duplicate-free by induction.
-/

theorem masksUnique (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    rw [masks]
    exact distinctBlocks false true (by decide) _ _ ih ih

end MathBooks.Discrete.S6_6

/-!
Why no mask repeats. At length zero the list contains a single word. Assuming the shorter list has no duplicates, adding the same head bit preserves distinctness because removing it recovers the tail. The false and true blocks are disjoint by their first bits, so joining them introduces no repetition.

Reading note. Membership alone cannot detect duplicates. The length calculation counts entries including any repetitions. Comparing it with the independent product count for all Boolean words also rules out repeats.

### 6.R · Counting competing pairs

Two jobs compete if they share a machine. In a group of n jobs, each unordered pair contributes one conflict. Define pairs recursively by adding a job. It competes with each of the previous jobs exactly once. We will compare assignments on two machines without enumerating the pairs. The central question is how much a single move changes the total.

Internal and cross pairs. Divide five jobs into groups of three and two. The first group has three internal pairs and the second has one. Each job in the first group forms a cross pair with either job in the second, giving six more. Merging creates ten competing pairs altogether.
-/

namespace MathBooks.Discrete.S6_R

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

/-!
Theorem 6.7.1. Merging two groups. For disjoint groups of sizes m and n, the merged pair count equals the two internal counts plus mn.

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
Example 6.7.2. A split workload. Two machines receive 6 and 4 jobs. Count the conflicts and the cross-machine pairs.

Solution. The first group contributes fifteen conflicts and the second contributes six. The product 6 × 4 gives twenty-four pairs on separate machines. Their sum checks against the forty-five pairs of ten jobs.
-/

theorem workload :
    pairs 6 + pairs 4 = 21 ∧ 6*4 = 24 ∧ pairs 10 = 45 :=
  by decide

/-!
Exercise 6.7.3. A closed form. Prove the division-free identity 2 pairs(n) + n = n².

Hint. Write the recurrence for adding one new competitor.

Solution. Both sides start at zero. Adding one job increases twice the pair count by 2n and adds one to the linear term. These are exactly the increments obtained by expanding the next square. The identity also counts all ordered pairs, including repeated entries.
-/

theorem squareCount (n : Nat) : 2*pairs n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pairs]; grind

/-!
Exercise 6.7.4. A balancing move. For loads a + 1 and b with b < a, show that moving one job from the first to the second strictly reduces conflicts.

Hint. Compare the conflicts lost in one box with those gained in the other.

Solution. The moved job loses a conflicts with old neighbors and acquires b conflicts with new neighbors. All other pairs are unaffected. Since b is smaller, the new total strictly decreases. Expanding one recursive equation on each side expresses the exchange directly.
-/

theorem rebalance (a b : Nat) (h : b < a) :
    pairs a + pairs (b+1) < pairs (a+1) + pairs b := by
  rw [pairs, pairs]
  omega

end MathBooks.Discrete.S6_R

/-!
What one move saves. Moving one job from a machine with six jobs to one with four removes five conflicts and introduces four. The total falls from 21 to 20. In general the decrease is a − b for loads a + 1 and b. Equality a = b simply exchanges the loads.

Reading note. When loads differ by one, the same move exchanges the loads and changes no count. The strict assumption b < a identifies exactly when this move improves the assignment.

## 7. Discrete probability

[Read chapter 7](books/Discrete.pdf#page=73)

Prerequisites. Finite counts and rational arithmetic.

Represent finite probabilities by exact rational numbers. The same small table will let us distinguish conditioning from independence and the expectation of a sum from its variance.

Workshop. List the two outcomes of opposite fair bits in §7.R. Compare the variance of their sum with the sum of the variances.

Scope. Weights are rational. Check nonnegativity, normalization and positive denominators before interpreting identities as probabilities.

### 7.1 · From counts to probability

A finite uniform experiment assigns equal probability to each elementary outcome. An event containing a of t possible outcomes then has probability a/t. For example, when two distinguishable dice are rolled, the ordered pairs are elementary outcomes. Their sums have unequal probabilities. We use exact rational numbers throughout this chapter. The algebra of normalization also works with rational weights. A probability interpretation requires nonnegative weights and a positive total.

Two ways to read a flag. Among the twenty marked objects, eighteen raise a flag, giving a detection rate of 18/20. Among the 117 flags, only eighteen indicate a mark, giving 18/117. The numerator stays fixed. Choosing the group in which the question is asked determines the denominator.

Counting the double six. In a six-by-six grid of ordered die outcomes, shade the row where the first die is six and the column where the second is six. Their shared corner appears twice in the sum 6 + 6. Counting it once gives eleven equally likely favorable outcomes.
-/

namespace MathBooks.Discrete.S7_1

def share (a t : Rat) : Rat := a / t

/-!
Theorem 7.1.1. The complement rule. For any rational a and positive rational t, the shares of a and t − a add to one.

Proof. The two parts use the same total. Combine the fractions to get (a + t − a)/t. The numerator reduces to t, and division by the positive total gives one. For a probability model, impose 0 ≤ a ≤ t so both shares lie in the unit interval.
-/

theorem complement (a t : Rat) (h : 0 < t) :
    share a t + share (t-a) t = 1 := by
  unfold share
  grind

/-!
Example 7.1.2. At least one six. With two independent fair dice, find the probability that at least one shows six.

Solution. Each die has five choices that avoid six. Their product gives 25 ordered pairs with no six among 36 outcomes. Taking the complement leaves eleven favorable pairs, including the double six exactly once.
-/

theorem six : share (6*6 - 5*5) (6*6) = 11/36 := by
  decide +kernel

/-!
Exercise 7.1.3. Disjoint events. Prove that the shares of two disjoint groups add to the share of their combined weight.

Hint. Keep a common total while adding the two numerators.

Solution. Disjointness lets us count the combined weight as a + b. Both fractions use the same denominator. Factor its reciprocal out of the sum by distributivity. The algebraic identity also holds for Lean’s total division at zero, outside the probability model.
-/

theorem disjointSum (a b t : Rat) :
    share a t + share b t = share (a+b) t := by
  unfold share
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

/-!
Exercise 7.1.4. Changing units. Show that multiplying both weights by the same positive factor preserves the share when the total is positive.

Hint. Check positivity before cancelling the change of scale.

Solution. Write the rescaled share as (a times k)/(t times k). The common factor k is nonzero and cancels. This explains why recording counts in thousands has no effect on a relative frequency.
-/

theorem rescale (a t k : Rat) (ht : 0 < t) (hk : 0 < k) :
    share (a*k) (t*k) = share a t := by
  unfold share
  grind

end MathBooks.Discrete.S7_1

/-!
When addition overcounts. On a fair die, the events “even” and “at least four” each have probability one half. Their union contains 2,4,5,6 and has probability two thirds. Adding the two shares counts 4 and 6 twice. Disjointness is what lets ordinary addition represent a union.

Reading note. Before dividing, state why elementary outcomes have equal weight. For dice, replacing ordered pairs with the eleven possible sums would assign the same chance to two and seven.

### 7.2 · Conditioning and independence

Let a and b denote P(A) and P(B), and let j denote P(A and B). Conditioning on B restricts the sample space and rescales it, giving P(A given B) = j/b for b positive. Independence is the equality j = ab. The letters in the formal algebra can be arbitrary rationals. A genuine probability table additionally needs its four cell weights j, a − j, b − j and 1 − a − b + j to be nonnegative.

Filling four cells. For even and at least four on a fair die, the four cells contain two outcomes in both events, one only even, one only high and two in neither. The joint probability 2/6 differs from (1/2)(1/2). Restricting to high outcomes therefore changes the even share.
-/

namespace MathBooks.Discrete.S7_2

def cond (j b : Rat) : Rat := j / b
def independent (a b j : Rat) : Prop := j = a*b

/-!
Theorem 7.2.1. A test for independence. When b is positive, independence holds exactly when conditioning on B leaves the probability of A unchanged.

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
Example 7.2.2. A fair die. Let A mean even and B mean at least four. Find P(A given B).

Solution. The restricted outcomes are four, five and six, of which four and six are even. The joint probability is 2/6 and B has probability 3/6. Their ratio equals two thirds, larger than the original one half.
-/

theorem evenHigh : cond (2/6) (3/6) = 2/3 := by decide +kernel

/-!
Exercise 7.2.3. Condition on the complement. Given independence, prove that the formal joint weight a − j equals a times the complementary weight 1 − b.

Hint. Subtract the joint weight from the first marginal.

Solution. The event A splits into its portions inside B and outside B. The outside weight is a − j. Substitute j = ab and factor out a to obtain a(1 − b). This establishes independence from the complement even when b is one.
-/

theorem complementEvent (a b j : Rat) (h : independent a b j) :
    independent a (1-b) (a-j) := by
  unfold independent at *
  grind

/-!
Exercise 7.2.4. Disjoint positive events. Show that disjoint events of positive probability cannot be independent.

Hint. What sign must the product of the two marginal weights have?

Solution. Disjointness makes the joint weight zero. If independence held, the product of two positive rational numbers would equal zero. A product of positive numbers is strictly positive, contradicting the equality.
-/

theorem incompatible (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    ¬ independent a b 0 := by
  have hp := Rat.mul_pos ha hb
  unfold independent
  grind

end MathBooks.Discrete.S7_2

/-!
An empty complement. If B is certain, then A and the complement of B have joint probability zero. Their marginal probabilities also multiply to zero, so the product criterion for independence holds. A conditional probability given that complement would require dividing by zero, which has no elementary probability interpretation.

Reading note. A zero-probability event satisfies the product criterion with every event in a finite model. Conditioning on that zero-probability event remains undefined in elementary probability.

### 7.3 · Bayes’ rule and base rates

An optical sorter flags objects with faint markings. Among marked items it often raises a flag. A different question concerns the proportion of marked items among those flagged. Let a be the prior probability of a mark, b the overall probability of a flag, and j the joint probability. Bayes’ rule changes the direction of conditioning by passing through that common joint event.

The denominator in Bayes’ rule. Partition the flagged objects by whether they bear a mark. The marked contribution is (1/100)(9/10), and the unmarked contribution is (99/100)(1/20). In units of one object per 2,000 these are 18 and 99. The marked share of the flags is therefore 18/117 = 2/13.
-/

namespace MathBooks.Discrete.S7_3

def posterior (p hit stray : Rat) : Rat :=
  (p*hit) / (p*hit + (1-p)*stray)

/-!
Theorem 7.3.1. Bayes’ rule. For positive rational a and b and joint weight j, P(A given B) equals P(B given A) times a divided by b. Thus j/b = ((j/a)a)/b, and multiplying the result by b recovers j.

Proof. First restrict to A. Its fraction that also lies in B is j/a. Multiplication by a restores the joint weight j. Restrict instead to B by dividing this weight by b. The two positive marginals ensure that both conditional probabilities exist. Multiplication by b recovers the joint probability from the posterior in exactly the same way.
-/

theorem bayes (a b j : Rat) (ha : 0 < a) (hb : 0 < b) :
    j/b = ((j/a)*a)/b ∧ (j/b)*b = j := by
  constructor
  · rw [Rat.div_mul_cancel (by grind : a ≠ 0)]
  · exact Rat.div_mul_cancel (by grind)

/-!
Example 7.3.2. Rare markings. One item in 100 is marked. The sorter flags 9 in 10 marked items and 1 in 20 unmarked items. What fraction of flags are genuine?

Solution. In a model of 2,000 items, 20 are marked and 18 of those trigger flags. The 1,980 others contribute 99 flags. The desired fraction is 18/117, or 2/13. The larger unmarked population supplies most of the flags.
-/

theorem sorter : posterior (1/100) (9/10) (1/20) = 2/13 := by
  decide +kernel

/-!
Exercise 7.3.3. A different prior. Keep the same two flag rates but raise the prior probability to one tenth. Find the new posterior.

Hint. Recompute both branches before dividing by their sum.

Solution. Out of 200 items, the 20 marked items produce 18 flags and the other 180 produce nine. The ratio 18/27 reduces to two thirds. The change in the prior reverses which group supplies most flags.
-/

theorem richer : posterior (1/10) (9/10) (1/20) = 2/3 := by
  decide +kernel

/-!
Exercise 7.3.4. An uninformative flag. Prove that equal positive flag rates leave the prior p unchanged.

Hint. Factor out the common positive flag rate.

Solution. If both rates are r, the total flag probability is pr + (1 − p)r = r. Cancel r in pr/r to recover p. The algebra holds for all rational p, including both endpoints of the probability interval.
-/

theorem noNews (p r : Rat) (h : 0 < r) :
    posterior p r r = p := by
  unfold posterior
  have e : p*r + (1-p)*r = r := by grind
  rw [e, Rat.mul_div_cancel (by grind : r ≠ 0)]

end MathBooks.Discrete.S7_3

/-!
Changing only the prior. At a one-percent prior, eighteen genuine flags compete with ninety-nine false flags in the original group. At a ten-percent prior, a group of 200 gives eighteen genuine flags and nine false ones. Both groups contain twenty marked objects. The difference is the number of unmarked items exposed to the same test.

Reading note. The denominator in posterior includes flags from both groups. Using only the flag rate among unmarked items there would confuse a conditional rate with the total probability of evidence.

### 7.4 · Expectation and spread

Take a finite list of pairs (x,w) recording a value and its probability. Expectation adds the products wx. For a function f the same rule gives the mean of f(X) by replacing x with f(x). The weights in a probability distribution are nonnegative and total one. Variance is the expectation of the squared distance from the mean. The linearity calculation below is valid even before normalization.

What makes a law?. Each weight must be nonnegative and all weights must sum to one. For example, weights 2 and −1 sum to one but would assign a negative probability to the second of two distinct outcomes. The weighted-sum identity still holds because its derivation uses distributivity alone.
-/

namespace MathBooks.Discrete.S7_4

abbrev Law := List (Rat × Rat)
def avg (f : Rat → Rat) : Law → Rat
  | [] => 0
  | (x,w) :: xs => w*f x + avg f xs
def variance (xs : Law) : Rat :=
  avg (fun x => (x - avg id xs)*(x - avg id xs)) xs
def coin (p : Rat) : Law := [(1,p),(0,1-p)]

/-!
Theorem 7.4.1. Linearity of expectation. For any rational constants a and b and functions f and g, the weighted mean of af + bg equals a times the mean of f plus b times the mean of g.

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
Example 7.4.2. A two-point distribution. A variable takes value 2 with probability 3/4 and value 6 otherwise. Find its mean and variance.

Solution. The mean is (3 × 2 + 6)/4 = 3. The squared deviations from three are one and nine. Weighting them by 3/4 and 1/4 yields 3, so here the two quantities happen to agree.
-/

theorem twoPoint :
    let xs : Law := [(2,3/4),(6,1/4)]
    avg id xs = 3 ∧ variance xs = 3 := by decide +kernel

/-!
Exercise 7.4.3. An indicator. Prove that the mean of a zero-one indicator of success probability p is p.

Hint. Substitute the two possible indicator values in the weighted average.

Solution. The success outcome contributes p times one. Failure contributes (1 − p) times zero. Adding gives p. The identity works even for deterministic indicators with p equal to zero or one.
-/

theorem coinMean (p : Rat) : avg id (coin p) = p := by
  simp [coin, avg, Rat.add_zero]

/-!
Exercise 7.4.4. The Bernoulli variance. Derive p(1 − p) for the variance of the indicator.

Hint. The square of each indicator value equals that value.

Solution. The mean is p. Weight the squared deviations (1 − p)² and p² by p and 1 − p respectively. Their sum factors as p(1 − p) times ((1 − p) + p), leaving p(1 − p).
-/

theorem coinVar (p : Rat) : variance (coin p) = p*(1-p) := by
  unfold variance
  rw [coinMean]
  simp only [coin, avg]
  grind

end MathBooks.Discrete.S7_4

/-!
The spread of a bit. At p = 0 or p = 1 the outcome is fixed and its variance vanishes. At p = 1/2 both outcomes lie half a unit from the mean, so each squared deviation is 1/4. The formula p(1 − p) gives all three values.

Reading note. The weights attach to outcomes before averaging. Averaging the distinct numerical values with equal weight would give four for the example, even though the lower value is three times as likely.

### 7.R · Dependence in a pair of trials

Two indicators X and Y record success on two trials. Let a and b be their marginal success probabilities and j the chance of two successes. Their sum S has weights j at two, a + b − 2j at one and 1 − a − b + j at zero. These formulas follow by separating the two single-success events. We study which features of the sum can change when a and b stay fixed.

Which joint weights are possible?. The four cells for two successes, first only, second only and neither have weights j, a − j, b − j and 1 − a − b + j. Requiring each to be nonnegative gives max(0,a + b − 1) ≤ j ≤ min(a,b). The two middle cells contribute to a sum of one.
-/

namespace MathBooks.Discrete.S7_R

def moment (a b j : Rat) (f : Rat → Rat) : Rat :=
  j*f 2 + (a+b-2*j)*f 1 + (1-a-b+j)*f 0
def spread (a b j : Rat) : Rat :=
  let m := moment a b j id
  moment a b j (fun x => (x-m)*(x-m))

/-!
Theorem 7.5.1. The mean ignores dependence. The mean of S equals a + b for every joint success weight j.

Proof. Two successes contribute 2j to the expectation. Exactly one contributes a + b − 2j, and zero contributes nothing. The joint term cancels, leaving the sum of the marginal probabilities. The identity is polynomial and therefore also holds for weights outside the probability domain.
-/

theorem meanSum (a b j : Rat) : moment a b j id = a+b := by
  simp only [moment, id]
  grind

/-!
Example 7.5.2. The same fair bit twice. Use one fair bit for both trials. What is the variance of the sum?

Solution. Both success probabilities and the joint probability are one half. The sum takes only zero and two with equal weight, and its mean is one. Both deviations have squared magnitude one, so the variance equals one.
-/

theorem shared : spread (1/2) (1/2) (1/2) = 1 := by
  decide +kernel

/-!
Exercise 7.5.3. Opposite fair bits. Let Y equal one minus X for a fair bit X. Find the variance.

Hint. Can the sum differ from one if the two bits are opposite?

Solution. The joint probability is zero. Exactly one trial succeeds every time. Thus the sum is identically one and every squared deviation from its mean vanishes.
-/

theorem opposite : spread (1/2) (1/2) 0 = 0 := by
  decide +kernel

/-!
Exercise 7.5.4. Isolate the correction. Prove that the variance equals the sum of the two Bernoulli variances plus twice the difference j − ab.

Hint. Expand the square of the mean and identify the mixed term.

Solution. Write m = a + b. Expanding the weighted squared deviations gives the second moment minus m². The second moment is 4j + a + b − 2j. Subtract a² + 2ab + b² and group terms by marginal to obtain the claimed decomposition.
-/

theorem correction (a b j : Rat) :
    spread a b j = a*(1-a) + b*(1-b) + 2*(j-a*b) := by
  unfold spread
  rw [meanSum]
  simp only [moment]
  grind

end MathBooks.Discrete.S7_R

/-!
Three fair pairs. Opposite fair bits give variance zero for their sum. Independent fair bits give one half, and identical fair bits give one. In each case the expected sum is one. The covariance, the mean of the product minus the product of the means, is j − ab.

Reading note. The correction j − ab is the covariance of the indicators. For a valid table, j must be at most each marginal and at least both zero and a + b − 1.

## 8. Advanced counting techniques

[Read chapter 8](books/Discrete.pdf#page=82)

Prerequisites. Finite sums, induction and recursively defined functions.

Break an object at a distinguished position, solve the smaller instances and account for overlap. We move from tilings and recurrences to coefficient identities and inclusion–exclusion.

Workshop. Draw a cut between two cells of a tiled strip. In §8.R classify tilings by the presence of a tile crossing that cut.

Scope. Series are coefficient rules. No passage to an infinite analytic sum is required.

### 8.1 · A recurrence from the first tile

A strip of length n can be tiled by squares of width one and dominoes of width two. Record a tiling as the ordered list of widths. For a strip of length at least two, the first width decides which smaller strip remains. The two cases have different first entries and hence cannot overlap. Our generator places all square-first tilings before the domino-first ones. The empty strip has one tiling, the empty list.

Five tilings in two groups. A square at the left leaves three cells, with suffixes of widths (1,1,1), (1,2) or (2,1). A domino leaves two cells, with suffixes (1,1) or (2). The first tile separates the two groups, so no complete tiling appears in both.

What the generator enumerates. Every generated list uses only ones and twos and sums to the strip length. Conversely, removing the first width of any valid nonempty tiling gives a valid shorter tiling. Induction recovers that suffix exactly once. Its original first width determines which block restores it.
-/

namespace MathBooks.Discrete.S8_1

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
Theorem 8.1.1. Counting the generator. For every n the length of the generated list equals the recurrence count at n.

Proof. At lengths zero and one there is exactly one list. For n + 2, the two recursive calls produce lists of the predicted lengths by induction. Prepending a fixed tile to each tiling changes no list count. Concatenation adds the two lengths, giving the recursive formula.
-/

theorem size : ∀ n, (tiles n).length = count n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [tiles, List.length_append, List.length_map, List.length_map,
      size n, size (n+1), count]

/-!
Example 8.1.2. A strip of length four. Produce all tilings of a strip of length four in generator order.

Solution. There are three square-first tilings, obtained from the three length-three suffixes. Two domino-first tilings come from the two length-two suffixes. Prefixing these suffixes in order gives the five lists below.
-/

theorem four : tiles 4 =
    [[1,1,1,1],[1,1,2],[1,2,1],[2,1,1],[2,2]] := by decide

/-!
Exercise 8.1.3. No missing lengths. Prove that the recurrence count is positive for every n.

Hint. Start with both initial lengths, then add two positive counts.

Solution. The two initial counts are one. Each subsequent count is the sum of two earlier positive counts. In particular, even if the domino option were removed, the tiling by squares would remain available.
-/

theorem positive : ∀ n, 0 < count n
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    rw [count]
    have h := positive n
    omega

/-!
Exercise 8.1.4. Strict growth. Show that a strip of length n + 2 has more tilings than a strip of length n + 1.

Hint. Subtract the count at the preceding length using the recurrence.

Solution. The square-first block alone matches the shorter count. The domino-first block contributes count(n) further choices, and positivity proves that this is a genuine increase. Initial lengths zero and one explain the offset in the statement.
-/

theorem grows (n : Nat) : count (n+1) < count (n+2) := by
  rw [count]
  have h := positive n
  omega

/-!
Theorem 8.1.5. Different tiling choices produce different lists. For every natural n, the strip generator of §8.1 has no repeated tiling.

Proof. At length zero or one there is only one entry. At length n + 2, the two smaller generators contain no duplicates by induction. Prefixing by the two distinct widths, one and two, keeps the two families disjoint and preserves the distinctness of their entries.
-/

theorem tilesUnique : ∀ n : Nat, (tiles n).Nodup
  | 0 => by simp [tiles]
  | 1 => by simp [tiles]
  | n+2 => by
    rw [tiles]
    exact MathBooks.Discrete.S6_6.distinctBlocks 1 2 (by decide) _ _ (tilesUnique (n+1)) (tilesUnique n)

end MathBooks.Discrete.S8_1

/-!
The first strict increase. The initial counts are 1,1,2,3. There is one way to finish an empty strip and one way to fill a single cell, so growth cannot be strict at the first step. From length two onward, a domino followed entirely by squares gives an additional choice.

Reading note. An empty list of tilings would mean impossibility. A list containing the empty tiling records one successful completion. This distinction determines the contribution of the final domino.

### 8.2 · Finding and certifying a closed form

Consider a second-order linear recurrence with a(n + 2) + 6a(n) = 5a(n + 1). The additive form avoids truncated subtraction on natural numbers. Trying a geometric sequence suggests the characteristic equation r² + 6 = 5r. Factoring gives roots two and three. We can certify any proposed solution by checking the recurrence and its first two values, without relying on the method used to discover it.

Guessing a formula safely. Over the integers, the characteristic equation factors as (r − 2)(r − 3) = 0. This suggests powers of two and three. We can then verify the sum of those powers using only natural-number addition and multiplication. The verification avoids any ambiguity about truncated subtraction.
-/

namespace MathBooks.Discrete.S8_2

def follows (a : Nat → Nat) : Prop :=
  ∀ n, a (n+2) + 6*a n = 5*a (n+1)
def model (n : Nat) := 2^n + 3^n

/-!
Lemma 8.2.1. Uniqueness for two initial values. If two natural sequences satisfy the recurrence and agree at zero and one, they agree at every index.

Proof. Induct on the index using two successive equalities. The recurrence for each sequence expresses its next term plus six times its current term as five times its intervening term. Replace both earlier terms using the two hypotheses. Cancellation then gives equal next terms. The two supplied initial equalities start this argument.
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
Example 8.2.2. Check the candidate. Verify that the sum of the powers of two and three satisfies the recurrence.

Solution. Each term of the form 2 to the power n receives multipliers 4 + 6 and 5 × 2, both ten. For powers of three the multipliers are 9 + 6 and 5 × 3, both fifteen. Adding the equalities works for all indices.
-/

theorem candidate : follows model := by
  intro n
  simp only [model, Nat.pow_succ]
  omega

/-!
Exercise 8.2.3. Solve the initial-value problem. Prove the formula a(n) = 2 to the power n plus 3 to the power n when a starts at 2 and 5 and follows the recurrence.

Hint. Check the two initial values and the recurrence separately.

Solution. At zero the formula gives 1 + 1 = 2. At one it gives 2 + 3 = 5. The previous calculation supplies the recurrence for the proposed formula, so uniqueness identifies the sequences at every index.
-/

theorem solve (a : Nat → Nat) (h : follows a)
    (u : a 0 = 2) (v : a 1 = 5) (n : Nat) :
    a n = 2^n + 3^n :=
  unique a model h candidate u v n

/-!
Exercise 8.2.4. One value is insufficient. Exhibit two sequences satisfying the recurrence that agree at zero and differ at one.

Hint. Consider the two pure exponential solutions.

Solution. Use the two individual geometric solutions. Both start at one. Their next terms, two and three, differ. Substitution of each power verifies its recurrence by the same multiplier calculation.
-/

theorem ambiguity :
    ∃ a b, follows a ∧ follows b ∧ a 0 = b 0 ∧ a 1 ≠ b 1 := by
  refine ⟨fun n => 2^n, fun n => 3^n, ?_, ?_, rfl, by decide⟩
  · intro n; simp only [Nat.pow_succ]; omega
  · intro n; simp only [Nat.pow_succ]; omega

end MathBooks.Discrete.S8_2

/-!
When no solution exists. With initial values 2 and 5, the first four terms are 2,5,13,35. If the starting values were 1 and 0, the recurrence would demand a third term satisfying a(2) + 6 = 0. No natural number can do that. Uniqueness alone cannot supply existence.

Reading note. Uniqueness does not guarantee existence over the natural numbers. For starting values one and zero the very first step would require a natural number plus six to equal zero.

### 8.3 · The cost of merging equal halves

Consider sorting a list of length 2 to the power h by splitting into equal halves. We budget up to n − 1 comparisons for each merge of two nonempty sorted lists of total size n. Each comparison removes an item while both lists still contain items. At least one item remains when a list empties. We study this budget as a recurrence in the height h.

A merge that uses its budget. Merge \[1,3\] with \[2,4\]. Comparing the two heads successively removes 1, then 2, then 3. The last item needs no comparison. Merging \[1,2\] with \[3,4\] needs only two comparisons, illustrating how the same budget accommodates different actual costs.
-/

namespace MathBooks.Discrete.S8_3

def budget : Nat → Nat
  | 0 => 0
  | h+1 => 2*budget h + (2^(h+1) - 1)

/-!
Theorem 8.3.1. Exact comparison budget. For every h, budget(h) + 2 to the power h equals h times 2 to the power h plus one.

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
Example 8.3.2. A list of sixteen. Find the comparison budget at height four.

Solution. The four merge levels contribute eight comparisons in pairs, twelve in groups of four, fourteen in groups of eight and fifteen at the final merge. These add to 49, in agreement with 4 × 16 − 16 + 1.
-/

theorem sixteen : budget 4 = 49 := by decide

/-!
Exercise 8.3.3. An upper bound. Prove that the budget is at most h times 2 to the power h.

Hint. Compare the exact cost with the same expression before the lower-order deduction.

Solution. By the exact formula the only correction to the proposed upper bound is one minus 2 to the power h. This is nonpositive at every natural h, including equality at zero. Use the additive identity to avoid signed arithmetic.
-/

theorem upper (h : Nat) : budget h ≤ h*2^h := by
  have hb := exactBudget h
  have hp : 0 < 2^h := Nat.pow_pos (by decide)
  omega

/-!
Exercise 8.3.4. A matching lower bound. For h at least two, prove that twice the budget is at least h times 2 to the power h.

Hint. Use the height assumption to dominate twice the deducted term.

Solution. Put N = 2 to the power h. The hypothesis gives 2N ≤ hN. The exact formula gives twice the budget as 2hN + 2 − 2N. Replacing the deducted 2N by the larger hN establishes the required inequality.
-/

theorem lower (h : Nat) (hh : 2 ≤ h) :
    h*2^h ≤ 2*budget h := by
  have hb := exactBudget h
  have hm := Nat.mul_le_mul_right (2^h) hh
  omega

end MathBooks.Discrete.S8_3

/-!
From height to size. Let n be two raised to the height h. The upper estimate uses n ≥ 1 directly in the identity budget + n = hn + 1. For h ≥ 2 the reverse estimate gives hn ≤ 2·budget. Thus the growth comparisons use factors one and two on the family of powers of two.

Reading note. For powers of two, h is the base-two logarithm of input size. The two bounds therefore give growth proportional to n log n on precisely this family of sizes.

### 8.4 · Generating functions as coefficient rules

A formal power series over the integers is a sequence of coefficients indexed from zero. Equality means equality at every index. Multiplication by x inserts a leading zero. Multiplying A by 1 − rx therefore subtracts r times the preceding coefficient from the present one. This description uses only finite operations at each index, so no value of x or convergence assumption is needed.

Multiplying two series. At degree n the product adds one term for each pair of indices i and n − i with 0 ≤ i ≤ n. For the factor 1 − rx only indices zero and one contribute. At degree zero there is no preceding term to subtract.
-/

namespace MathBooks.Discrete.S8_4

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
Theorem 8.4.1. The formal geometric series. For every integer r, multiplying the series with coefficient r to the power n by 1 − rx gives the constant series one.

Proof. The initial coefficient equals r to the power zero, namely one. At each higher position the new coefficient is the difference of the next power and r times the previous power. These are equal by the power recursion and commutativity. Function extensionality combines the coefficient equalities.
-/

theorem geometric (r : Int) :
    factor r (fun n => r^n) = unitSeries := by
  funext n
  cases n with
  | zero => simp [factor, unitSeries]
  | succ n => simp [factor, unitSeries, Int.pow_succ, Int.mul_comm]

/-!
Example 8.4.2. Alternating coefficients. For r equal to −2, evaluate the coefficient at index three before and after multiplication.

Solution. The original coefficient is −8. Its predecessor is 4, and the factor subtracts −2 times that predecessor. The result is −8 + 8 = 0. Signed coefficients are essential here.
-/

theorem alternating :
    ((-2:Int)^3 = -8) ∧ factor (-2) (fun n => (-2)^n) 3 = 0 :=
  by decide

/-!
Exercise 8.4.3. Recover a sequence from its running sums. Prove that multiplying the cumulative series by 1 − x returns the original series.

Hint. Look at the difference of neighboring cumulative coefficients.

Solution. At index zero the cumulative sum is the first coefficient. At index n + 1 the cumulative sum consists of the previous cumulative sum plus one new term. Subtracting the previous sum leaves exactly that term.
-/

theorem recover (a : Series) : factor 1 (cumulative a) = a := by
  funext n
  cases n with
  | zero => rfl
  | succ n => rw [factor, cumulative, Int.one_mul]; omega

/-!
Exercise 8.4.4. Determine the inverse uniquely. If multiplication by 1 − rx gives the constant series one, show that the coefficient at every n equals r to the power n.

Hint. Start at the constant term, then solve for the next coefficient.

Solution. Reading the constant term forces the first coefficient to be one. Every higher output coefficient vanishes, forcing a(n + 1) = r a(n). The induction hypothesis and the power recursion then give the next required power.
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

end MathBooks.Discrete.S8_4

/-!
Running sums in reverse. Starting with coefficients 3,−1,4 produces running sums 3,2,6. Multiplication by 1 − x keeps the initial 3 and forms the differences 2 − 3 and 6 − 2 thereafter. This recovers the original coefficients, including the negative one.

Reading note. The operation factor implements multiplication by a specific linear polynomial. Its constant coefficient is one. That fact lets us determine each unknown coefficient from earlier ones without solving a division problem.

### 8.5 · Correcting a double count

Suppose each entry of a data set may pass two tests. Adding individual pass counts includes entries that pass both tests twice. Inclusion–exclusion corrects this by subtracting their overlap. We count entries of a list, so repeated values represent separate observations. For a finite set one can list each element once. The Boolean test at a single entry is converted to a natural number by an indicator.

Counting repeated values. On the list \[1,2,2,3,5\], the even test gives 0,1,1,0,0 and the size test gives 1,1,1,0,0. Each occurrence of 2 contributes to both tests. Subtracting the overlap of two leaves three passing positions, even though they display only two distinct values.
-/

namespace MathBooks.Discrete.S8_5

def bit (b : Bool) : Nat := if b then 1 else 0
def hits (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => bit (p x) + hits p xs

/-!
Theorem 8.5.1. Two tests. The count passing either test plus the count passing both equals the sum of the two individual counts.

Proof. No entries give zero on each side. At the head, neither test may pass, just one may pass, or both may pass. The contributions to each side are respectively zero, one and two. Add these equal contributions to the identity for the remaining list. The additive form keeps all quantities natural.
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
Example 8.5.2. Repeated observations. How many entries of \[1, 2, 2, 3, 5\] are even or at most two?

Solution. The two even entries also meet the size restriction. The entry one meets only the size restriction. Thus two plus three minus the overlap of two leaves three observations.
-/

theorem repeated :
    hits (fun n => n % 2 == 0 || n ≤ 2) [1,2,2,3,5] = 3 :=
  by decide

/-!
Exercise 8.5.3. Counting failures. Show that the success and failure counts for one test sum to the list length.

Hint. Classify the head of the list according to its test outcome.

Solution. Each entry contributes exactly one to the two counts together. The empty list has both counts zero. Removing the head decreases the total and the length by one, so the equality follows by induction.
-/

theorem partition (p : Nat → Bool) (xs : List Nat) :
    hits p xs + hits (fun x => !(p x)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [hits, List.length_cons]
    cases h : p x <;> simp [bit] <;> omega

/-!
Exercise 8.5.4. A third test. Prove the three-test inclusion–exclusion identity for a single entry, with all pair indicators moved to the left.

Hint. Separate the eight rows of the truth table.

Solution. With zero or one positive tests, no pair contributes. With two, the union contributes one and the one passing pair adds one. With three, the union and the three pairs give four, matched by the three singles and the triple. The code checks all eight assignments.
-/

theorem triple (a b c : Bool) :
    bit (a || b || c) + bit (a && b) + bit (b && c) +
      bit (a && c) = bit a + bit b + bit c + bit (a && b && c) := by
  cases a <;> cases b <;> cases c <;> decide

end MathBooks.Discrete.S8_5

/-!
From one row to a list. An entry passing all three tests contributes one union hit and three pair hits. The other side contains three single hits and one triple hit. Both totals are four. Adding the row identity to the identity for the remaining list establishes the formula by induction.

Reading note. A pointwise identity can be summed across observations. For three events, subtracting every pair removes a triple intersection three times, so one copy of the triple must be restored.

### 8.6 · A sieve for periodic schedules

Two maintenance tasks occupy every third day and every fifth day, starting on days three and five. Day numbers start at one. Count days free of both tasks among days one through n. A recursive counter adds one precisely when the new day is available. We connect it to three separate counters for multiples. A simultaneous task occurs exactly on a multiple of fifteen.

The four kinds of day. In days one through fifteen, days 3,6,9,12 belong only to the first task and days 5,10 only to the second. Day 15 belongs to both. The other eight days are free. The first common positive day is fifteen because three and five are coprime.
-/

namespace MathBooks.Discrete.S8_6

def mult (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mult d n + if (n+1) % d = 0 then 1 else 0
def freeDays : Nat → Nat
  | 0 => 0
  | n+1 => freeDays n +
      if (n+1) % 3 ≠ 0 ∧ (n+1) % 5 ≠ 0 then 1 else 0

/-!
Theorem 8.6.1. Correcting for simultaneous tasks. For every n, the free count plus the counts of multiples of three and five equals n plus the count of multiples of fifteen.

Proof. On a free day only the free counter increases. On a day with one task only its counter increases. Both cases add one to each side. When both tasks occur, both individual counters increase. The day count and the overlap count then increase together. The initial values are all zero.
-/

theorem sieve (n : Nat) :
    freeDays n + mult 3 n + mult 5 n = n + mult 15 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [freeDays, mult]
    split <;> split <;> split <;> split <;> omega

/-!
Example 8.6.2. One cycle. How many days are free during the first fifteen days?

Solution. There are five multiples of three, three multiples of five and one day shared by the schedules. Seven days are occupied, so eight remain free. The recursive count checks this directly.
-/

theorem cycleDays : freeDays 15 = 8 := by decide

/-!
Exercise 8.6.3. A counter in closed form. Prove that the three-day task has occurred exactly n divided by three times, rounded down.

Hint. Compare the remainders before and after the next day.

Solution. The quotient starts at zero. The quotient for n + 1 exceeds the quotient for n by one exactly when n + 1 is divisible by three. Otherwise the quotients agree. This is precisely the update rule for the counter.
-/

theorem thirds (n : Nat) : mult 3 n = n/3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mult, ih]; split <;> omega

/-!
Exercise 8.6.4. No simulation required. Derive an exact formula using floor division for all three counters in the sieve.

Hint. Replace each counter by a quotient. Restore days counted twice.

Solution. Repeat the quotient argument for five and fifteen. Replace each counter by its quotient in the sieve identity. The free count can now be found using three divisions, independently of how many days are requested.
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

end MathBooks.Discrete.S8_6

/-!
Counting by the quotient. For positive period d, write n = dq + r with 0 ≤ r < d. The positive multiples through day n are exactly d,2d,…,qd, giving q occurrences even when q is zero. Applying this count to periods three, five and fifteen yields the schedule formula.

Reading note. For periods sharing a factor, the overlap period is their least common multiple. Periods four and six would first coincide on day twelve, well before their product.

### 8.R · A generating function for tilings

Return to square and domino tilings. Let T be the integer coefficient sequence beginning with 1, 1 and continuing by adding the last two terms. A recurrence becomes a short polynomial identity when its shifts align. Define op to multiply a formal series by 1 − x − x². At index zero both shifted series vanish. At index one only the single shift contributes. These two boundary terms encode the initial data.

The same recurrence over integers. Convert the natural count of tilings to an integer at each index. The converted sequence starts with 1,1 and preserves addition, so induction identifies it with t. The subtraction in the polynomial operator now takes place in the integers, where cancellation works without truncation.
-/

namespace MathBooks.Discrete.S8_R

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
Theorem 8.7.1. A rational generating function. Multiplying the tiling series by 1 − x − x² gives the constant series one.

Proof. The first coefficient stays one. The second becomes 1 − 1 = 0. For every index n + 2, subtracting the previous two coefficients gives zero by the defining recurrence. Thus the product equals one coefficient by coefficient, the formal meaning of writing T = 1/(1 − x − x²).
-/

theorem identity : op t = delta := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 => rw [op, t, delta]; omega

/-!
Example 8.7.2. Recover an individual count. How many tilings correspond to the coefficient of degree seven?

Solution. Starting at degrees zero and one with 1, 1, the next entries are 2, 3, 5, 8, 13 and 21. Index seven therefore gives 21. The coefficient includes the all-square tiling.
-/

theorem seven : t 7 = 21 := by decide

/-!
Exercise 8.7.3. Reverse the calculation. Prove that any series whose product is one must equal T at every index.

Hint. Read off the first two coefficients before using recurrence uniqueness.

Solution. The equations at zero and one force both initial values to be one. At any later index the zero coefficient of the product forces the new value to equal the sum of its two predecessors. Apply induction to those two values.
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
Exercise 8.7.4. Cut a strip. Prove T(m + n + 2) = T(m + 1)T(n + 1) + T(m)T(n).

Hint. Separate tilings according to whether a tile straddles the cut.

Solution. Cut between two pieces of lengths m + 1 and n + 1. With no crossing domino the pieces tile independently. A crossing domino leaves lengths m and n, also independent. The code certifies this split algebraically by induction on n, using the recurrence twice in the step.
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
Theorem 8.7.5. The generating series counts the same strips. For every index n, the integer coefficient in §8.R equals the natural count from §8.1 after conversion to integers.

Proof. The first two values are one for both definitions. At every later index each value is the sum of its two predecessors. Replace both integer terms by the induction hypotheses and use preservation of addition under the natural-to-integer conversion.
-/

theorem coefficientCount : ∀ n : Nat, t n = (MathBooks.Discrete.S8_1.count n : Int)
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [t, MathBooks.Discrete.S8_1.count, coefficientCount (n+1), coefficientCount n]
    simp

end MathBooks.Discrete.S8_R

/-!
Cutting after two cells. For a strip of length four, a cut at the middle leaves two independent strips of length two whenever no domino crosses it. This gives four possibilities. A crossing domino forces squares on the two outer cells, adding exactly one more tiling.

Reading note. A formula discovered by cutting objects can be checked by solving a recurrence. For a fixed left length, both expressions as functions of the right length obey the same second-order rule.

## 9. Relations

[Read chapter 9](books/Discrete.pdf#page=95)

Prerequisites. Sets as predicates and composition of functions.

Keep track of which objects can follow one another. We examine what happens when two tables are joined, every walk becomes a relation, or equivalent objects are grouped together.

Workshop. In §9.R replace both endpoints by vertices reachable in both directions. Check what happens to a route.

Scope. Relations use explicit witnesses. Statements about equivalence classes are expressed by equality of predicates.

### 9.1 · How far does symmetry take us?

A binary relation R on a type A assigns a truth value to each ordered pair. Write x R y when the pair belongs to R. Think of a register of people who share a project. Symmetry reverses a pair, transitivity chains two pairs, and reflexivity requires every diagonal pair. The register may miss people with no project. To separate membership in the register from membership in A, call x active when it has at least one outgoing pair.

Two kinds of closure. Suppose the only original arrows are a → b and b → c. Transitivity forces a → c. Requiring reflexivity as well adds a → a, b → b and c → c. These last pairs represent staying put, an option independent of the two-step journey.

A misleading example of symmetry. Ana shares a project with Bo, and Bo shares another with Cy. Ana and Cy need never work together. Sharing a project is symmetric, yet this example prevents us from assuming transitivity. The support theorem explicitly needs the ability to chain two related pairs.
-/

namespace MathBooks.Discrete.S9_1

variable {A : Type} {R : A → A → Prop}
def Active (R : A → A → Prop) (x : A) := ∃ y, R x y
def Nearby (x y : Nat) := x ≤ y + 1 ∧ y ≤ x + 1

/-!
Lemma 9.1.1. Reflexivity on the active part. If R is symmetric and transitive, then x is active exactly when x R x.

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
Example 9.1.2. Neighbors on a line. Declare two natural numbers related when their distance is at most one. Show symmetry.

Solution. There are two inequalities because either endpoint could be larger. Reversing the pair interchanges these inequalities. Swap the two pieces of the given conjunction.
-/

theorem flipNearby (x y : Nat) (h : Nearby x y) : Nearby y x :=
  ⟨h.2, h.1⟩

/-!
Exercise 9.1.3. A broken chain. Find a three-term chain showing that Nearby fails transitivity.

Hint. Choose consecutive labels with non-neighboring endpoints.

Solution. Move from 0 to 1 and then to 2. Each step has size one, but the jump from 0 to 2 has size two. In the last comparison, 2 ≤ 0 + 1 fails.
-/

theorem broken : Nearby 0 1 ∧ Nearby 1 2 ∧ ¬ Nearby 0 2 := by
  unfold Nearby
  decide

/-!
Exercise 9.1.4. A missing diagonal. On natural numbers take R a b to mean a = 1 and b = 1. Prove symmetry and transitivity, and exhibit the missing diagonal at zero.

Hint. Test reflexivity away from the single active label.

Solution. Exchanging the equalities proves symmetry. For a chain from a to c, retain the first equality of its first pair and the second equality of its last pair. A pair starting at zero would force 0 = 1.
-/

theorem isolated :
    let S := fun a b : Nat => a = 1 ∧ b = 1
    (∀ a b, S a b → S b a) ∧
    (∀ a b c, S a b → S b c → S a c) ∧ ¬ S 0 0 := by
  exact ⟨fun _ _ h => ⟨h.2, h.1⟩,
    fun _ _ _ h k => ⟨h.1, k.2⟩, fun h => Nat.zero_ne_one h.1⟩

end MathBooks.Discrete.S9_1

/-!
One active vertex. If the sole related pair is (1,1), the active set consists of 1 alone. Every existing pair can be reversed or chained with itself. Neither operation creates a pair starting at zero. This explains how both laws can hold while global reflexivity fails.

Reading note. When a proof starts by choosing a neighbor, locate the hypothesis that supplies it. Omitting that one witness turns the valid support theorem into a false global assertion.

### 9.2 · Projecting and rejoining a table

A table with n columns is an n-ary relation. Take three columns for a student, a course and a room. In the projection SC, a student and course survive if some room completes the row. The projection CR hides the student instead. Their natural join recombines entries agreeing on the course. A course determines its room if any two rows sharing that course also share their room. That dependency can make this decomposition lossless.

A row created by projection. Consider rows (false,true,false) and (true,true,true). Keeping the first two fields of the first row and the last two fields of the second creates (false,true,true). The shared middle value licenses the join, yet the first and last bits now disagree.
-/

namespace MathBooks.Discrete.S9_2

variable {A B C : Type}
def Joined (T : A → B → C → Prop) (a : A) (b : B) (c : C) :=
  (∃ z, T a b z) ∧ (∃ x, T x b c)
def Lab (a _b c : Bool) := a = c

/-!
Theorem 9.2.1. Lossless join under a dependency. Suppose the middle column of T determines the last. Then each proposed triple is in the join exactly when it is in T.

Proof. From the two projections obtain rows (a,b,z) and (x,b,c). They agree on b, so the dependency gives z = c. Substitute in the first row to recover the proposed triple. Conversely, any actual row gives both projections, with witnesses c and a.
-/

theorem lossless (T : A → B → C → Prop)
    (fd : ∀ a x b z c, T a b z → T x b c → z = c)
    (a : A) (b : B) (c : C) : Joined T a b c ↔ T a b c := by
  constructor
  · rintro ⟨⟨z, h⟩, ⟨x, k⟩⟩
    exact fd a x b z c h k ▸ h
  · exact fun h => ⟨⟨c, h⟩, ⟨a, h⟩⟩

/-!
Example 9.2.2. One student per room label. Let Lab require only that the student and room bits agree. Does the join contain (false,true,true)?

Solution. The first projection has a supporting row ending in false. The second projection has another row starting in true. Together they supply both required witnesses.
-/

theorem inJoin : Joined Lab false true true :=
  ⟨⟨false, rfl⟩, ⟨true, rfl⟩⟩

/-!
Exercise 9.2.3. Detecting a fabricated row. Prove that the proposed row in the example fails the original table predicate.

Hint. Check the original three coordinates together.

Solution. Lab ignores the course bit. Comparing the student and room would require equality of the two distinct Boolean constructors. This refutes the row even though its projections exist.
-/

theorem fabricated : ¬ Lab false true true := by
  unfold Lab
  decide

/-!
Exercise 9.2.4. Changing the determining column. Prove lossless reconstruction when the middle column determines the first instead of the last.

Hint. Use the common middle entry to identify the other two witnesses on the determined side.

Solution. Use the very same pair of supporting rows. The new dependency identifies a with x. Start with the second row, which already carries the desired last coordinate, and replace x by a.
-/

theorem otherKey (T : A → B → C → Prop)
    (fd : ∀ a x b z c, T a b z → T x b c → a = x)
    (a : A) (b : B) (c : C) : Joined T a b c ↔ T a b c := by
  constructor
  · rintro ⟨⟨z, h⟩, ⟨x, k⟩⟩
    rw [fd a x b z c h k]
    exact k
  · exact fun h => ⟨⟨c, h⟩, ⟨a, h⟩⟩

end MathBooks.Discrete.S9_2

/-!
Which row can we keep?. The witnesses give rows (a,b,z) and (x,b,c). If the course b determines the room, z = c makes the first row the desired one. If it determines the student, x = a makes the second row work. Either dependency suffices for lossless reconstruction.

Reading note. This model treats a relation as a set of rows. A database that retains duplicate rows can also change multiplicities during a join. The proofs concern membership alone.

### 9.3 · Matrices of possible moves

Index rows by starting states and columns by ending states. The entry R x y is true exactly when a move from x to y is permitted. On a finite index set, Boolean matrix multiplication takes an OR over intermediate indices of an AND of entries. The logical formula for that OR is an existential quantifier. This gives a useful definition of composition even when the states cannot all be listed.

Two ways through the middle. Suppose both intermediate states 0 and 1 permit a route from x to z. Ordinary matrix multiplication with zero-one entries counts two routes. Boolean multiplication records true because at least one route exists. Here the starting state labels the row, so the left factor acts first.
-/

namespace MathBooks.Discrete.S9_3

variable {A : Type}
def Then (R S : A → A → Prop) (x z : A) := ∃ y, R x y ∧ S y z
def Rev (R : A → A → Prop) (x y : A) := R y x
def Tick (x y : Nat) := y = x + 1

/-!
Theorem 9.3.1. Transpose reverses the order of multiplication. Form the composite that takes an R step followed by an S step. Its transpose agrees at every entry with a transposed S step followed by a transposed R step.

Proof. A reversed composite gives some y with R z y and S y x. Keep y, read the second fact as a reversed S step, and read the first as a reversed R step. Swapping the two facts back proves the converse.
-/

theorem transpose (R S : A → A → Prop) (x z : A) :
    Rev (Then R S) x z ↔ Then (Rev S) (Rev R) x z := by
  constructor <;> rintro ⟨y, h, k⟩ <;> exact ⟨y, k, h⟩

/-!
Example 9.3.2. An entry of a square. Tick advances a counter by one. Show that the row 6, column 8 entry of its Boolean square is true.

Solution. Choose the intermediate index 7. Both equalities reduce directly to equality of numerals. Other entries in the row need no inspection.
-/

theorem twoTicks : Then Tick Tick 6 8 := ⟨7, rfl, rfl⟩

/-!
Exercise 9.3.3. Recovering the entire square. Determine exactly which entries of the square of Tick are true.

Hint. Find an intermediate label for each surviving two-step entry.

Solution. Both steps force their endpoints. Substitute y = x + 1 into z = y + 1 to get z = x + 2. In reverse, when that equality holds, use x + 1 as the middle state.
-/

theorem square (x z : Nat) : Then Tick Tick x z ↔ z = x + 2 := by
  unfold Then Tick
  constructor
  · rintro ⟨y, rfl, rfl⟩
    rfl
  · exact fun h => ⟨x + 1, rfl, h⟩

/-!
Exercise 9.3.4. Regrouping three factors. Show that the two parenthesizations of three successive relations agree entry by entry.

Hint. Keep both intermediate witnesses and change only their grouping.

Solution. Unpack the first composite to expose both intermediate indices u and v. The three facts describe x to u, u to v and v to z. Retain the indices in this order and nest the last two facts together. Reverse the nesting for the other direction.
-/

theorem regroup (R S T : A → A → Prop) (x z : A) :
    Then (Then R S) T x z ↔ Then R (Then S T) x z := by
  constructor
  · rintro ⟨v, ⟨u, h, k⟩, l⟩
    exact ⟨u, h, v, k, l⟩
  · rintro ⟨u, h, v, k, l⟩
    exact ⟨v, ⟨u, h, k⟩, l⟩

end MathBooks.Discrete.S9_3

/-!
Regrouping a path. Trace x → u → v → z. Grouping the first two arrows uses u as their internal witness and v to attach the final arrow. Grouping the last two uses v internally and u to attach the first arrow. The path itself stays unchanged.

Reading note. Fix the row convention before composing relations. With the convention here, the factor on the left acts first. A column-vector convention can reverse the order seen on paper.

### 9.4 · Closing a relation under walks

Suppose R records direct transfers between stations. We want a second relation that permits any finite sequence of transfers, including a trip of length zero. Build a witness by either staying put or appending one R step to an existing trip. Lean generates an induction principle from these two constructors. To recognize the resulting relation as the reflexive transitive closure, check that it contains R, has both properties, and fits inside any competitor.

What makes a closure least?. Stationary trips give reflexivity, and a single extension includes each original edge. Concatenation supplies transitivity. Finally, induction shows every competing reflexive transitive relation containing the original edges contains all these trips. These four facts together characterize the closure.
-/

namespace MathBooks.Discrete.S9_4

variable {A : Type} {R : A → A → Prop} {x y z : A}
inductive Trip (R : A → A → Prop) : A → A → Prop
  | stay (a) : Trip R a a
  | extend {a b c} : Trip R a b → R b c → Trip R a c

/-!
Lemma 9.4.1. Least possible enlargement. Every reflexive, transitive relation S containing R contains each Trip R pair.

Proof. Induct on the trip. A stay belongs to S by reflexivity. For an extension, the shorter trip belongs to S by induction, and the final edge belongs to S by containment. Chain these two S facts using transitivity.
-/

theorem least (S : A → A → Prop) (reflS : ∀ a, S a a)
    (chain : ∀ a b c, S a b → S b c → S a c)
    (inc : ∀ a b, R a b → S a b) (p : Trip R x y) : S x y := by
  induction p with
  | stay => exact reflS _
  | extend _ edge ih => exact chain _ _ _ ih (inc _ _ edge)

/-!
Example 9.4.2. A single transfer. Embed any direct edge into the closure.

Solution. A stay at the source gives a trip whose end is the source. It can therefore be extended by the specified edge. This also handles a direct loop.
-/

theorem direct (h : R x y) : Trip R x y :=
  .extend (.stay x) h

/-!
Exercise 9.4.3. Concatenating two trips. Prove transitivity of Trip R.

Hint. Induct over the second trip while holding the first fixed.

Solution. Hold the first trip ready and induct on the second. An empty second trip leaves the first unchanged. Otherwise append the final edge of the second trip to the shorter concatenation obtained by induction. Generalizing the start permits the induction hypothesis to accept any compatible first trip.
-/

theorem appendTrip (p : Trip R x y) (q : Trip R y z) :
    Trip R x z := by
  induction q generalizing x with
  | stay => exact p
  | extend _ edge ih => exact .extend (ih p) edge

/-!
Exercise 9.4.4. A barrier to travel. For natural-number stations whose direct transfers strictly increase, show that no trip travels from a larger station to a smaller one.

Hint. Identify the order invariant preserved by every step.

Solution. Use the non-strict order as S. It contains every strictly increasing transfer and allows a stay. The least-enlargement theorem forces the start to be at most the end, contradicting the proposed strict drop.
-/

theorem noDrop {m n : Nat} (h : n < m) :
    ¬ Trip (fun a b : Nat => a < b) m n := by
  intro p
  exact Nat.not_le.mpr h (least (· ≤ ·) Nat.le_refl
    (fun _ _ _ => Nat.le_trans) (fun _ _ => Nat.le_of_lt) p)

/-!
Theorem 9.4.5. A monotone rank along a trip. If a natural-valued rank never decreases on any permitted edge, no trip can end at a strictly smaller rank.

Proof. Compare two stations by their ranks. This comparison is reflexive and transitive because the natural order has both properties. The hypothesis gives containment of every direct edge. Apply the least-enlargement lemma to the resulting comparison.
-/

theorem rankBarrier (r : A → Nat)
    (step : ∀ a b, R a b → r a ≤ r b) (p : Trip R x y) :
    r x ≤ r y :=
  least (fun a b => r a ≤ r b) (fun _ => Nat.le_refl _)
    (fun _ _ _ => Nat.le_trans) step p


end MathBooks.Discrete.S9_4

/-!
A barrier for increasing networks. Suppose each permitted edge goes from a smaller natural number to a larger one. Every edge then lies in the relation ≤, which also allows stationary trips and composes transitively. Leastness puts every trip inside ≤. Restricting the allowable increases cannot create a downward route.

Reading note. Choosing a convenient larger relation often proves impossibility faster than listing trips. To rule out reachability, find a preserved condition that holds at the start and fails at the destination.

### 9.5 · Classifying by a shared label

An equivalence relation is reflexive, symmetric and transitive. Its class at x consists of all elements related to x. A familiar construction takes a labeling function f and relates two elements whenever their labels coincide. Equality supplies all three laws. To see the geometry of the classes, try drawing two that overlap in just one member. The equivalence laws force the overlap to spread through both classes.

A shared clock label. The numbers 5,17 and 29 all carry label 5 modulo twelve. Any number related to 17 therefore belongs to the class of 29 as well. In the converse proof for arbitrary equivalence relations, reflexivity supplies the shared member when two classes agree.
-/

namespace MathBooks.Discrete.S9_5

variable {A B : Type} {R : A → A → Prop}
def Same (f : A → B) (x y : A) := f x = f y
def ClassOf (R : A → A → Prop) (x z : A) := R x z

/-!
Theorem 9.5.1. Overlapping classes coincide. For an equivalence relation R, two classes share a member exactly when they have the same members.

Proof. Let w be shared by the classes of x and y. Reverse y R w and chain it with x R w to get x R y. Reverse this new pair as needed to transport each membership proof. Conversely, if the classes agree, x itself lies in both by reflexivity and agreement.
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
Example 9.5.2. Labels on a clock. With hours labeled by their remainders modulo 12, place 29 and 5 in a common class.

Solution. Both labels reduce to 5. In particular, 29 consists of two complete twelve-hour cycles and a further five hours.
-/

theorem clock : Same (fun n : Nat => n % 12) 29 5 := rfl

/-!
Exercise 9.5.3. Checking the three laws. Show that equality of labels defines an equivalence relation for every function f.

Hint. Translate each relation into an equality of images.

Solution. At each point its label equals itself. Reverse an equality to obtain symmetry. If two successive equalities share the middle label, compose them to obtain transitivity.
-/

theorem laws (f : A → B) :
    (∀ x, Same f x x) ∧ (∀ x y, Same f x y → Same f y x) ∧
    (∀ x y z, Same f x y → Same f y z → Same f x z) :=
  ⟨fun _ => rfl, fun _ _ h => Eq.symm h,
   fun _ _ _ h k => Eq.trans h k⟩

/-!
Exercise 9.5.4. Forgetting information. Prove that replacing f by g after f preserves every pair already classified together.

Hint. Apply the second function to an equality of labels.

Solution. If x and y have equal f-labels, applying the same function g to those labels gives equal outputs. Lean calls this operation congrArg. A constant g illustrates why a reverse implication would require more.
-/

theorem coarsen {C : Type} (f : A → B) (g : B → C)
    (x y : A) (h : Same f x y) : Same (g ∘ f) x y :=
  congrArg g h

end MathBooks.Discrete.S9_5

/-!
Coarsening a partition. Label each natural by its remainder modulo four. Reducing that label modulo two merges the classes of 0 and 2, which were previously separate. Every old match survives. If the second labeling is injective on the original labels, equality after relabeling also implies equality before it.

Reading note. The overlap argument gives the disjointness part of a partition. Reflexivity gives coverage, since each element belongs to its own class. Unused labels contribute no classes.

### 9.6 · Ordering resource requests

A partial order is reflexive, antisymmetric and transitive. Antisymmetry says that comparisons in both directions force equality. To order requests for processors and memory, compare the two coordinates separately. A common upper bound is a machine large enough for either request considered alone. A least upper bound, or join, must also fit within every other such machine. It can combine the largest requirements from different requests.

Two resource coordinates. Take processors as the first coordinate and gigabytes of memory as the second. Requests (6,4) and (2,9) are incomparable. Their common lower corner is (2,4), and their upper corner is (6,9). Each request contributes a different coordinate to the least sufficient machine.
-/

namespace MathBooks.Discrete.S9_6

abbrev Request := Nat × Nat
def Fits (x y : Request) := x.1 ≤ y.1 ∧ x.2 ≤ y.2
def Join (x y : Request) : Request := (max x.1 y.1, max x.2 y.2)

/-!
Theorem 9.6.1. Coordinatewise comparison is a partial order. Verify the three partial-order laws for Fits.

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
Example 9.6.2. Incomparable jobs. Compare (6,4) and (2,9). Compute their join.

Solution. The first job needs more processors, and the second needs more memory. Neither dominates. Taking the larger coordinate in each slot gives (6,9).
-/

theorem jobs : ¬ Fits (6,4) (2,9) ∧ ¬ Fits (2,9) (6,4) ∧
    Join (6,4) (2,9) = (6,9) := by
  unfold Fits Join
  decide

/-!
Exercise 9.6.3. Testing a proposed machine. Show that the join fits a machine exactly when both requests fit it.

Hint. Unpack each maximum into two coordinate comparisons.

Solution. For each coordinate, a maximum is at most the capacity if and only if both arguments are. Regroup the resulting four inequalities by request. The proof uses arithmetic on natural numbers.
-/

theorem test (x y m : Request) :
    Fits (Join x y) m ↔ Fits x m ∧ Fits y m := by
  unfold Fits Join
  dsimp
  omega

/-!
Exercise 9.6.4. A least upper bound. Prove that Join really is a common upper bound and lies below every common upper bound.

Hint. Test the join criterion first on itself, then on an arbitrary upper bound.

Solution. Feed the join itself into the test. Its reflexive comparison yields both upper-bound obligations at once. For an arbitrary upper bound m, apply the other direction of the test to the two given comparisons.
-/

theorem isLeast (x y : Request) :
    (Fits x (Join x y) ∧ Fits y (Join x y)) ∧
    (∀ m, Fits x m → Fits y m → Fits (Join x y) m) :=
  ⟨(test x y _).mp (orderLaws.1 _),
    fun m h k => (test x y m).mpr ⟨h, k⟩⟩

end MathBooks.Discrete.S9_6

/-!
Separate or simultaneous use?. A machine with six processors and nine gigabytes can handle either job separately. Running both jobs at once with exclusive resources demands eight processors and thirteen gigabytes. The join solves the separate-use problem because each coordinate must dominate both individual requirements.

Reading note. Running both jobs simultaneously with exclusive resources leads to addition. The join answers a different scheduling question, where either job may occupy the whole machine by itself.

### 9.R · From round trips to an order

Imagine a road map with one-way streets. Write R x y for reachability, including zero moves. The only facts we need are reflexivity and transitivity, proved for walks in Section 9.4. Define two locations to be in the same component when each reaches the other. The goal is to compare entire components by testing representatives. We must first prove that changing those representatives cannot change the comparison.

Choosing representatives. Let x and u lie in one mutually reachable component, and y and v in another. Given x → y, chain u → x → y → v to obtain u → v. Reversing the two within-component journeys proves that changing representatives cannot change the comparison.
-/

namespace MathBooks.Discrete.S9_R

variable {A : Type} {R : A → A → Prop}
def Together (R : A → A → Prop) (x y : A) := R x y ∧ R y x
def Ticket (R : A → A → Prop) (x : A) := Together R x

/-!
Theorem 9.7.1. Changing both representatives. If x and u are together and y and v are together, then x reaches y exactly when u reaches v.

Proof. For the forward implication, follow u to x, the given trip from x to y, and then y to v. Transitivity joins the three journeys. For the reverse implication, start at x and use the opposite directions within both components.
-/

theorem stable (t : ∀ a b c, R a b → R b c → R a c)
    {x u y v : A} (h : Together R x u) (k : Together R y v) :
    R x y ↔ R u v :=
  ⟨fun e => t u y v (t u x y h.2 e) k.1,
   fun e => t x v y (t x u v h.1 e) k.2⟩

/-!
Example 9.7.2. Two floors of a building. Number rooms from zero, ten per floor. If travel can stay level or move up, compare rooms 16 and 19 and test whether room 20 can reach room 16.

Solution. The floors are 1, 1 and 2. The first pair can travel both ways. A trip back from room 20 would require 2 ≤ 1.
-/

theorem floors :
    let F := fun a b : Nat => a / 10 ≤ b / 10
    Together F 16 19 ∧ ¬ F 20 16 := by
  unfold Together
  decide

/-!
Exercise 9.7.3. Chaining mutual trips. Show that being together is transitive whenever reachability is transitive.

Hint. Compose the forward trips and the backward trips in opposite orders.

Solution. Follow the two forward routes in the given order. On the way back, begin with the return part of the second pair and end with the return part of the first.
-/

theorem link (t : ∀ a b c, R a b → R b c → R a c)
    {x y z : A} (h : Together R x y) (k : Together R y z) :
    Together R x z :=
  ⟨t x y z h.1 k.1, t z y x k.2 h.2⟩

/-!
Exercise 9.7.4. Antisymmetry on component labels. Let the ticket of x be its entire membership predicate. Prove that mutual reachability forces equality of tickets.

Hint. Use predicate extensionality to compare entire components.

Solution. To prove equality of functions, compare them at an arbitrary z. To prove equality of propositions, give both implications. Travel between x and y in the required direction, then chain with the given mutual trip to z. This proves antisymmetry when locations are identified by their tickets.
-/

theorem equalTickets (t : ∀ a b c, R a b → R b c → R a c)
    {x y : A} (h : R x y) (k : R y x) :
    Ticket R x = Ticket R y := by
  funext z
  exact propext ⟨link t ⟨k, h⟩, link t ⟨h, k⟩⟩

/-!
Theorem 9.7.5. Tickets classify components. For reflexive and transitive reachability, two tickets are equal if and only if their owners can reach each other.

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
An order on components. Compare two realized tickets by reachability of representatives. Equal tickets imply mutual reachability because y belongs to its own ticket and hence to any equal ticket. The representative lemma makes the comparison well defined. Reflexivity and transitivity descend from reachability, and mutual reachability gives equality of tickets, proving antisymmetry.

Reading note. Two distinct rooms may be mutually reachable. Antisymmetry belongs to the component comparison. Reflexivity supplies membership in one’s own component, and the representative theorem makes comparisons unambiguous.

## 10. Graphs

[Read chapter 10](books/Discrete.pdf#page=107)

Prerequisites. Relations, finite lists and induction on walks.

A graph can preserve a direction, forget it, or carry extra information such as a travel cost. We learn to certify a route, rule one out, and place a lower bound on its cost.

Workshop. Count every edge once at each endpoint in §10.R. Test the proposed degree list before trying to draw its edges.

Scope. Each problem specifies its own graph model. Planar bounds use a counting hypothesis or a construction history.

### 10.1 · Turning reports into edges

A graph records vertices and edges. A directed edge remembers its source and target. A simple undirected graph has no loops and records adjacency symmetrically, with at most one edge per unordered pair. Suppose monitoring stations report which neighbors they can hear. A report can be one-sided, a station may hear itself, and duplicate reports carry no extra information. Build the smallest simple graph that preserves every report between distinct stations.

Following an incidence. Choose one of the five edges and mark both its endpoints. This contributes one mark to each of two vertices. Repeating for every edge gives ten marks. Reading the same marks by vertex gives 2 + 3 + 2 + 3, explaining the agreement.

Discarding loops. Station 7 reports itself and station 8. The self-report fails the distinctness test. The report involving 8 creates an undirected edge even though 8 does not report 7. A second copy of the same report leaves the adjacency proposition unchanged.
-/

namespace MathBooks.Discrete.S10_1

variable {V : Type}
def Near (D : V → V → Prop) (x y : V) :=
  x ≠ y ∧ (D x y ∨ D y x)
def Simple (E : V → V → Prop) :=
  (∀ x, ¬ E x x) ∧ (∀ x y, E x y → E y x)
def Hears (x y : Nat) := x ≤ y ∧ y ≤ x + 1

/-!
Theorem 10.1.1. Forgetting direction and removing loops. Near D is simple for every directed report relation D.

Proof. A loop would require x ≠ x, which fails by reflexivity. For symmetry, reverse the inequality of the endpoints and swap the alternatives in the report. The resulting evidence has exactly the type required at the opposite orientation.
-/

theorem simpleNear (D : V → V → Prop) : Simple (Near D) := by
  constructor
  · exact fun _ h => h.1 rfl
  · exact fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩

/-!
Example 10.1.2. One-way hearing. Station x hears itself and its successor. Verify that 8 fails to hear 7 directly but is adjacent to 7.

Solution. The inequality 8 ≤ 7 fails. For the reverse report, 7 ≤ 8 and 8 ≤ 7 + 1 both hold. The endpoints are distinct, so the report gives an undirected edge.
-/

theorem reversed : ¬ Hears 8 7 ∧ Near Hears 8 7 := by
  unfold Near Hears
  decide

/-!
Exercise 10.1.3. Which reports survive? Prove that a report from x to y survives in Near D exactly when the endpoints are distinct.

Hint. Separate the test for distinct endpoints from the reported direction.

Solution. The new relation includes distinctness explicitly. Conversely, combine distinctness with the original forward report, selecting the first branch of the disjunction.
-/

theorem survives {D : V → V → Prop} {x y : V} (h : D x y) :
    Near D x y ↔ x ≠ y :=
  ⟨fun p => p.1, fun p => ⟨p, .inl h⟩⟩

/-!
Exercise 10.1.4. Minimality of the model. Suppose a simple graph E contains every report between distinct stations. Show that it contains every edge of Near D.

Hint. Handle a reversed report using symmetry of the candidate graph.

Solution. Unpack an edge. A forward report goes into E by the containment assumption. A reverse report goes into E with its endpoints reversed, using symmetry of distinctness. Symmetry of E then supplies the desired orientation.
-/

theorem minimal (D E : V → V → Prop) (s : Simple E)
    (keep : ∀ a b, a ≠ b → D a b → E a b) (x y : V)
    (h : Near D x y) : E x y := by
  rcases h with ⟨ne, direct | back⟩
  · exact keep x y ne direct
  · exact s.2 y x (keep y x (Ne.symm ne) back)

end MathBooks.Discrete.S10_1

/-!
Two meanings of communication. An edge defined by either report includes the pair 7,8. Requiring both reports excludes it. In the minimality proof, symmetry of a competing graph is what lets us reverse an accepted report. The absence of loops is already enforced by the distinctness test.

Reading note. When a question asks about both directions of communication, the disjunction used here loses essential data. Requiring both reports gives a different graph on the same vertices.

### 10.2 · Bipartite graphs and forbidden triangles

A neighbor of a vertex shares an edge with it. Its degree in a finite simple graph is the number of such neighbors. A graph is bipartite when the vertices can be split into two parts so that every edge crosses between them. Encode the parts by a Boolean function side. A complete bipartite graph includes every possible crossing edge. Within this model we can detect an obstruction without counting any degrees.

Following two edges. In the terminal example the walk 1 → 5 → 2 crosses the dividing line twice. Endpoints 1 and 2 have equal labels. A general bipartition only restricts where edges can go. The complete bipartite graph also supplies every edge between the two parts.
-/

namespace MathBooks.Discrete.S10_2

variable {V : Type}
def Across (side : V → Bool) (x y : V) := side x ≠ side y
def SplitBy (E : V → V → Prop) (side : V → Bool) :=
  ∀ x y, E x y → Across side x y
def Bank (x : Nat) := decide (x < 3)

/-!
Lemma 10.2.1. Two moves return to the same part. If side splits E and x is adjacent to y and y to z, then x and z have the same side.

Proof. Each endpoint has a bit different from the middle bit. There is only one possible alternative to that bit. Formally, establish the Boolean fact by a finite truth table and instantiate it with the two edges.
-/

theorem twoMoves {E : V → V → Prop} {side : V → Bool}
    (h : SplitBy E side) {x y z : V} (a : E x y) (b : E y z) :
    side x = side z := by
  have bits : ∀ i j k : Bool, i ≠ j → j ≠ k → i = k := by decide
  exact bits _ _ _ (h x y a) (h y z b)

/-!
Example 10.2.2. Two banks of terminals. Put terminals below 3 on one bank and the remaining terminals on the other. In the complete bipartite graph, compare 1 to 5 and 1 to 2.

Solution. The bit for 1 is true and the bit for 5 is false, so they are adjacent. Terminal 2 has the same bit as 1, so that pair is absent.
-/

theorem terminals : Across Bank 1 5 ∧ ¬ Across Bank 1 2 := by
  unfold Across Bank
  decide

/-!
Exercise 10.2.3. Bipartition of a subgraph. Show that deleting any collection of edges preserves a given bipartition.

Hint. Restrict the original color rule to each retained edge.

Solution. Take an edge of the smaller graph. Inclusion makes it an edge of the original graph. Apply the original splitting condition to this very pair.
-/

theorem deletion (D E : V → V → Prop) (side : V → Bool)
    (inc : ∀ a b, D a b → E a b) (h : SplitBy E side) :
    SplitBy D side :=
  fun a b edge => h a b (inc a b edge)

/-!
Exercise 10.2.4. A local obstruction. Prove that three edges forming a triangle exclude every possible bipartition.

Hint. Propagate the color of the first vertex around the triangle.

Solution. Assume a side assignment exists. Follow the first two edges and conclude that the first and third vertices have the same side. The closing edge requires those very sides to differ. The contradiction disqualifies the assignment regardless of other vertices.
-/

theorem triangle {E : V → V → Prop} {x y z : V}
    (a : E x y) (b : E y z) (c : E z x) :
    ¬ ∃ side, SplitBy E side := by
  rintro ⟨side, h⟩
  exact h z x c (twoMoves h a b).symm

end MathBooks.Discrete.S10_2

/-!
A longer obstruction. Number a five-cycle 0,1,2,3,4 in order. Starting at 0, alternating labels forces vertex 4 to have the initial label. The closing edge then fails. This graph has no triangle, so the absence of triangles alone cannot guarantee a bipartition.

Reading note. Triangle detection gives a sufficient obstruction. The underlying argument also explains a five-cycle. Four steps return to the initial side, leaving no legal closing edge.

### 10.3 · Relabeling an adjacency matrix

A graph isomorphism is a bijection of vertices preserving adjacency in both directions. Its effect on an adjacency matrix is to apply the same relabeling to the rows and columns. To certify a bijection, supply an inverse and prove that both compositions are identities. A forward and backward adjacency test prevents edges from appearing or disappearing. The definition works for directed graphs too.

Relabel both axes. Order the labels as false, true. The upward arrow has matrix rows (0,1) and (0,0). Swapping the rows and also the columns produces rows (0,0) and (1,0), the downward arrow. Swapping only the rows would create a loop instead.
-/

namespace MathBooks.Discrete.S10_3

variable {U V W : Type}
def Iso (E : U → U → Prop) (F : V → V → Prop)
    (f : U → V) (g : V → U) :=
  (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
  (∀ x y, E x y ↔ F (f x) (f y))
def Up (x y : Bool) := x = false ∧ y = true
def Down (x y : Bool) := x = true ∧ y = false

/-!
Theorem 10.3.1. Undoing a relabeling. If f with inverse g is an isomorphism from E to F, then g with inverse f is an isomorphism from F to E.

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
Example 10.3.2. Reflecting a single arrow. The graph Up has one arrow from false to true. Down has the opposite arrow. Give an isomorphism.

Solution. Negating both labels sends the source to true and the target to false. Negation undoes itself. Check all four ordered pairs to include the absent loops and reverse arrow.
-/

theorem reflection : Iso Up Down Bool.not Bool.not := by
  unfold Iso Up Down
  decide

/-!
Exercise 10.3.3. An invariant at a vertex. Prove that an isomorphism sends a loop to a loop and reflects its absence.

Hint. Set the two endpoints equal in adjacency preservation.

Solution. Specialize the two-variable adjacency test to the diagonal pair (x,x). Its equivalence covers presence in both directions and therefore absence as well.
-/

theorem loops {E : U → U → Prop} {F : V → V → Prop}
    {f : U → V} {g : V → U} (h : Iso E F f g) (x : U) :
    E x x ↔ F (f x) (f x) := h.2.2 x x

/-!
Exercise 10.3.4. Composing two isomorphisms. Compose f followed by p and determine the order in which the inverse maps must act.

Hint. Write the inverse operations in the order needed to undo the forward operations.

Solution. To return, undo p by q and then undo f by g. Simplify the nested pairs of inverse maps from the inside out. The two adjacency equivalences compose through the middle graph at f x and f y.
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

end MathBooks.Discrete.S10_3

/-!
Testing a diagonal entry. Suppose the relabeled vertex has a loop. The backward implication of the adjacency test gives a loop at the original vertex. If the original vertex was loop-free, this is impossible. The other implication gives the same conclusion for the inverse map.

Reading note. Matching a few invariants can narrow the candidate relabelings. A single failed candidate rules out only that map. An explicit two-sided inverse and all-pairs test certify the entire isomorphism.

### 10.4 · Cuts that rule out a route

A walk is a finite sequence of consecutive edges. Vertices may repeat. In an undirected graph, connectedness means that every two vertices are joined by a walk. To disprove connectedness one can choose a set S with a vertex inside and a vertex outside and show that no edge leaves S. In a directed graph the same test forbids travel from inside to outside, even if return travel is possible.

Where the induction starts. Trip grows by adding the last edge. Walk grows by adding the first. To translate a Walk into a Trip, turn the first edge into a one-step trip and concatenate it with the translated remainder. In reverse, append each final edge to the translated walk by induction on its steps.
-/

namespace MathBooks.Discrete.S10_4

variable {V : Type} {E : V → V → Prop}
inductive Walk (E : V → V → Prop) : V → V → Prop
  | stop (v) : Walk E v v
  | step {u v w} : E u v → Walk E v w → Walk E u w
def Closed (E : V → V → Prop) (S : V → Prop) :=
  ∀ u v, S u → E u v → S v
def Rail (u v : Nat) := u + 2 = v ∨ v + 2 = u

/-!
Theorem 10.4.1. Closed sets trap walks. If S is closed under the edges of E and a walk starts in S, its endpoint also belongs to S.

Proof. Induct on the walk. A stationary walk ends at its start. For a first edge u to v, closure carries the membership fact from u to v. The induction hypothesis on the remaining walk now applies at v.
-/

theorem trapped {S : V → Prop} (h : Closed E S)
    {x y : V} (w : Walk E x y) (hx : S x) : S y := by
  induction w with
  | stop => exact hx
  | step edge _ ih => exact ih (h _ _ hx edge)

/-!
Example 10.4.2. A positive certificate. Rail links natural-number stations at distance two. Exhibit a walk from 1 to 5.

Solution. Insert station 3. Both increases have size two, so each uses the first alternative of Rail. Stop at 5 to finish the recursively built witness.
-/

theorem railTrip : Walk Rail 1 5 :=
  .step (.inl rfl) (.step (.inl rfl) (.stop 5))

/-!
Exercise 10.4.3. An invisible wall. Prove that no Rail walk travels from station 1 to station 4.

Hint. Find a closed side of the partition that contains station one.

Solution. Both directions of a Rail edge preserve the remainder modulo two. Hence the set of odd stations is closed and contains station 1. The endpoint would have to be odd, contradicting the even remainder of 4.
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
Exercise 10.4.4. Every failed route has a cut. Given that x cannot reach y, construct a closed set containing x and excluding y.

Hint. Which vertices cannot reach the destination?

Solution. Use all vertices from which y is unreachable. The assumption places x inside. A stationary walk keeps y outside. If an edge led from inside to a vertex that could reach y, prepend the edge to that trip and contradict membership of its source.
-/

theorem cut {x y : V} (h : ¬ Walk E x y) :
    ∃ S, Closed E S ∧ S x ∧ ¬ S y :=
  ⟨fun u => ¬ Walk E u y,
   fun _ _ hu edge trip => hu (.step edge trip),
   h, fun hy => hy (.stop y)⟩

end MathBooks.Discrete.S10_4

/-!
A complete cut criterion. A route from x to y fails exactly when some edge-closed set contains x and excludes y. One direction uses the set of vertices unable to reach y. The other follows by carrying membership along any proposed walk. For Rail, the odd numbers give a concrete certificate.

Reading note. The cut existence proof uses a set defined by unreachability itself. A parity cut is often better for verification because membership can be computed without solving the original route problem.

### 10.5 · Tracking edges and tracking vertices

An Euler trail uses every edge exactly once. A Hamilton path visits every vertex exactly once. To distinguish these tests, use a small directed graph with vertex list \[0,1,2\] and an arrow each way between the center 0 and each leaf. Represent a route by its start x and the list of later vertices. The function arcs emits each consecutive pair. List.Perm checks equality up to reordering while preserving multiplicities.

Coverage and adjacency. The route 0,1,0,2,0 emits arrows (0,1), (1,0), (0,2) and (2,0). Each required arrow occurs once, although vertex zero appears three times. Testing arrows alone on a route with no steps would give no information about whether its starting vertex belongs to the graph.
-/

namespace MathBooks.Discrete.S10_5

def arcs (x : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | y :: ys => (x,y) :: arcs y ys
def E : List (Nat × Nat) := [(0,1),(1,0),(0,2),(2,0)]
def V : List Nat := [0,1,2]
def Valid (x : Nat) (xs : List Nat) :=
  ∀ e ∈ arcs x xs, e ∈ E

/-!
Lemma 10.5.1. Length of a route certificate. For every starting vertex x, the number of emitted edges equals the length of the list of later vertices.

Proof. An empty list emits nothing. With first destination y, one edge is emitted and the rest of the computation starts from y. Generalize the starting vertex before induction so the shorter statement can be used at that new starting point.
-/

theorem arcCount (x : Nat) (xs : List Nat) :
    (arcs x xs).length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [arcs, List.length_cons, ih]

/-!
Example 10.5.2. A closed Euler trail. Certify the route 0,1,0,2,0 as an Euler trail and show that its vertex list fails the Hamilton test.

Solution. The consecutive pairs come out in the exact order stored in E. The vertex list has length five, whereas V has length three. A permutation cannot change length.
-/

theorem euler : (arcs 0 [1,0,2,0]).Perm E ∧
    ¬ [0,1,0,2,0].Perm V := by
  refine ⟨List.Perm.refl _, ?_⟩
  intro h
  have bad : 5 = 3 := h.length_eq
  contradiction

/-!
Exercise 10.5.3. A short Hamilton path. Verify the route 1,0,2 by checking its arrows and its vertices.

Hint. Check the consecutive pairs separately from the roster of vertices.

Solution. Its arrows are (1,0) and (0,2), both in E. Swapping the first two entries of V gives the route. Thus every vertex occurs exactly once.
-/

theorem hamilton : Valid 1 [0,2] ∧ [1,0,2].Perm V := by
  constructor
  · simp [Valid, arcs, E]
  · exact List.Perm.swap _ _ _

/-!
Exercise 10.5.4. Can one route pass both tests? Prove that no route in this graph can satisfy both the Euler and Hamilton coverage conditions.

Hint. Compare the two required route lengths.

Solution. Edge coverage forces the tail length to equal four by the length theorem. Vertex coverage makes the same length plus one equal three. These conditions contradict each other, even before checking individual adjacencies.
-/

theorem incompatible (x : Nat) (xs : List Nat)
    (a : (arcs x xs).Perm E) (b : (x :: xs).Perm V) : False := by
  have h : (arcs x xs).length = 4 := a.length_eq
  have k : xs.length + 1 = 3 := b.length_eq
  rw [arcCount] at h
  omega

end MathBooks.Discrete.S10_5

/-!
The length obstruction. A route taking m steps has m + 1 vertex visits including the start. Passing both permutation tests therefore requires precisely one more vertex than edge. Here four arrows demand five visits, while the roster allows three. This contradiction needs no search through possible orderings.

Reading note. A Hamilton cycle is often written with the starting vertex repeated at the end. Remove that final copy for the vertex permutation test and check its closing edge separately.

### 10.6 · Lower bounds for shortest paths

One inexpensive route gives an upper bound on the shortest distance. To prove optimality we need a lower bound for all possible routes, including those with repeated vertices. Assign a potential d to each vertex. Check each edge u to v of weight w against d(v) ≤ d(u) + w. A route is a sequence of weighted edges, with cost obtained by adding their weights. Here weights and potentials are natural numbers.

Adding edge bounds. The first edge gives d(1) ≤ d(0) + 3 and the next gives d(2) ≤ d(1) + 4. Substitution yields d(2) ≤ d(0) + 7. Only the endpoints remain in the final bound, even though we checked individual edges.
-/

namespace MathBooks.Discrete.S10_6

variable {V : Type} {E : V → V → Nat → Prop}
inductive Route (E : V → V → Nat → Prop) : V → V → Nat → Prop
  | stop (x) : Route E x x 0
  | step {x y z w c} : E x y w → Route E y z c → Route E x z (w+c)
def Road (u v w : Nat) :=
  (u = 0 ∧ v = 1 ∧ w = 3) ∨ (u = 1 ∧ v = 2 ∧ w = 4) ∨
  (u = 0 ∧ v = 2 ∧ w = 9)
def d (u : Nat) := if u = 0 then 0 else if u = 1 then 3 else 7

/-!
Lemma 10.6.1. Telescoping edge inequalities. If the potential passes every edge test, then each route from x to y of cost c satisfies d(y) ≤ d(x) + c.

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
Example 10.6.2. Taking a detour. Road charges 9 from 0 to 2, or 3 from 0 to 1 and 4 from 1 to 2. Exhibit a route costing 7.

Solution. Take the two edges through 1 and finish with a zero-cost stop. Their combined cost is 3 + (4 + 0).
-/

theorem detour : Route Road 0 2 7 := by
  have a : Road 0 1 3 := .inl ⟨rfl,rfl,rfl⟩
  have b : Road 1 2 4 := .inr (.inl ⟨rfl,rfl,rfl⟩)
  exact Route.step a (Route.step b (.stop 2))

/-!
Exercise 10.6.3. Verifying the potential. Check d with values 0, 3 and 7 at the three road vertices.

Hint. Compare potential increase with cost on each allowed arrow.

Solution. The two edges through 1 are tight. On the direct edge the inequality reads 7 ≤ 9. Split the disjunction defining Road and substitute all three coordinates in each case.
-/

theorem feasible (u v w : Nat) (h : Road u v w) : d v ≤ d u + w := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    decide

/-!
Exercise 10.6.4. Sealing the optimum. Prove that the minimum cost of a route from 0 to 2 is exactly 7.

Hint. Combine the potential bound with one route attaining it.

Solution. Use the detour for attainability. For any competing route the bound reads 7 ≤ 0 + c. Removing the zero leaves the desired lower bound.
-/

theorem optimum : Route Road 0 2 7 ∧
    ∀ c, Route Road 0 2 c → 7 ≤ c := by
  refine ⟨detour, ?_⟩
  intro c r
  have h : 7 ≤ 0 + c := bound d feasible r
  omega

end MathBooks.Discrete.S10_6

/-!
Why eight is too ambitious. Keeping d(0) = 0 and d(1) = 3 but increasing d(2) to 8 violates the edge from 1 to 2, which would require 8 ≤ 7. The feasible potential certifies a lower bound of seven. The detour attains it and thereby proves optimality.

Reading note. The potential certificate is independent of the method that found the route. All edges must pass the test, including those omitted from the proposed optimum.

### 10.7 · Euler counts and planar obstructions

In a plane drawing with no crossings, count vertices v, edges e and faces f, including the unbounded face. Start with one vertex. Attaching a leaf adds one vertex and one edge. Drawing a new edge that splits a face adds one edge and one face. We formalize the count changes as a derivation. This arithmetic model assumes the geometric moves are legitimate. It gives necessary numerical tests, without constructing an embedding.

The role of connectedness. Two isolated vertices in the plane give two vertices, no edges and just the outer face. They violate v + f = e + 2. Starting with one point and attaching leaves or splitting faces preserves connectedness, so these moves never produce that example.
-/

namespace MathBooks.Discrete.S10_7

inductive Counts : Nat → Nat → Nat → Prop
  | point : Counts 1 0 1
  | leaf {v e f} : Counts v e f → Counts (v+1) (e+1) f
  | split {v e f} : Counts v e f → Counts v (e+1) (f+1)

/-!
Theorem 10.7.1. Euler invariant for the two moves. Every triple derived by these rules satisfies v + f = e + 2.

Proof. At the initial point both sides equal two. A leaf increments v and e together. A face split increments f and e together. In either case both sides rise by one, so induction on the derivation preserves the equality.
-/

theorem eulerCount {v e f : Nat} (h : Counts v e f) :
    v + f = e + 2 := by
  induction h with
  | point => rfl
  | leaf _ ih => omega
  | split _ ih => omega

/-!
Example 10.7.2. Closing a triangle. Build the count triple for three vertices joined in a triangle.

Solution. Grow a path by attaching two leaves in succession. Joining its endpoints divides the single face into two. This yields three vertices, three edges and two faces.
-/

theorem cycleThree : Counts 3 3 2 :=
  .split (.leaf (.leaf .point))

/-!
Exercise 10.7.3. A bound from face lengths. Suppose a derived triple also satisfies 3f ≤ 2e. Prove e + 6 ≤ 3v.

Hint. Replace the face count with the value given by Euler’s identity.

Solution. The extra inequality holds when each face boundary contributes at least three edge sides and every edge contributes two sides overall. Multiply Euler’s equation by three. Replacing 3f by its upper bound gives 3e + 6 ≤ 3v + 2e. Cancel 2e.
-/

theorem edgeLimit {v e f} (h : Counts v e f) (sides : 3*f ≤ 2*e) :
    e + 6 ≤ 3*v := by
  have eqn := eulerCount h
  omega

/-!
Exercise 10.7.4. Testing two dense candidates. Exclude the counts (v,e) = (5,10) under the three-side bound and (6,9) under the stronger four-side bound.

Hint. Insert each candidate into the bound with the correct minimum face length.

Solution. The first case requires 16 ≤ 15. In the second, Euler’s equation forces five faces. Four sides per face would require at least twenty edge sides, but only eighteen are available. These are the numerical obstructions associated with the complete graph on five vertices and the complete bipartite graph with parts of size three.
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

end MathBooks.Discrete.S10_7

/-!
Where face bounds enter. In a hypothetical plane drawing of either candidate, each edge belongs to a cycle, ruling out bridges. Simplicity excludes loops and parallel edges. Thus every face has at least three boundary sides. In the bipartite candidate each closed boundary walk has even length, raising that lower bound to four.

Reading note. A count obstruction has hypotheses. The geometric argument that a drawing induces the stated rules and face-length bound is a separate step. A lone edge, for example, has only two boundary sides.

### 10.8 · Coloring a conflict graph

Jobs that need the same tool cannot occupy the same time slot. Give each job a vertex and join conflicting pairs. A proper coloring assigns different colors to adjacent vertices, and the chromatic number is the smallest palette size that works. To establish an exact answer, construct a coloring and rule out smaller palettes. A triangle of conflicts provides a useful lower bound even inside a much larger scheduling problem.

Three jobs force a third slot. Jobs 0 and 1 need distinct Boolean labels. Job 2 conflicts with both, so neither label remains available. This obstruction uses only three jobs and therefore survives in every larger scheduling instance that still contains all three conflicts.
-/

namespace MathBooks.Discrete.S10_8

variable {V C : Type}
def Proper (E : V → V → Prop) (paint : V → C) :=
  ∀ x y, E x y → paint x ≠ paint y
def Conflict (x y : Nat) :=
  x < y ∧ y ≤ x + 2 ∨ y < x ∧ x ≤ y + 2
def Slot (x : Nat) : Fin 3 := ⟨x % 3, Nat.mod_lt _ (by decide)⟩

/-!
Theorem 10.8.1. An obstruction to a two-slot schedule. If three vertices form a triangle of conflicts, then no Boolean coloring is proper.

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
Example 10.8.2. The first three jobs. Job numbers differing by one or two conflict. Show that two time slots cannot suffice.

Solution. Jobs 0, 1 and 2 have pairwise distances 1, 1 and 2. They form a triangle, so the obstruction applies to every proposed two-slot schedule.
-/

theorem noTwo (p : Nat → Bool) : ¬ Proper Conflict p := by
  apply needThree (x := 0) (y := 1) (z := 2) _ _ _ p <;>
    unfold Conflict <;> decide

/-!
Exercise 10.8.3. A repeating schedule. Prove that assigning each natural-numbered job its remainder modulo three yields a proper three-slot coloring.

Hint. Compare the allowed edge gaps with multiples of the period.

Solution. Two distinct numbers with equal remainders differ by at least three. Each alternative of Conflict requires a positive difference at most two. Apply the projection from a finite slot to its natural value to expose the incompatible remainder equality.
-/

theorem schedule : Proper Conflict Slot := by
  intro x y h eq
  have rem : x % 3 = y % 3 := congrArg Fin.val eq
  unfold Conflict at h
  omega

/-!
Exercise 10.8.4. Renaming slots. Show that any injective relabeling of a proper coloring preserves properness.

Hint. An equality of new colors would imply an equality of old colors.

Solution. Consider an edge whose newly assigned labels agree. Injectivity forces its old labels to agree. Properness of the original coloring already excludes that equality.
-/

theorem rename {D : Type} {E : V → V → Prop} {p : V → C}
    (h : Proper E p) (f : C → D) (inj : ∀ a b, f a = f b → a = b) :
    Proper E (f ∘ p) :=
  fun x y edge eq => h x y edge (inj _ _ eq)

end MathBooks.Discrete.S10_8

/-!
A periodic solution. Jobs 0 through 5 occupy slots 0,1,2,0,1,2. Equal slots recur at least three positions apart, beyond the conflict range. A schedule with fewer than three slots could be relabeled injectively by Boolean values, contradicting the triangle obstruction. Hence three slots are optimal.

Reading note. All infinitely many jobs fit the same repeating rule. The lower bound needs just three vertices, since a coloring of the whole graph would restrict to a coloring of that triangle.

### 10.R · Counting every handshake twice

Store an undirected multigraph as a list of endpoint pairs. Flatten each edge into two endpoint occurrences. A vertex has degree equal to its count in this list, so a loop contributes two and repeated edges keep their multiplicities. The roster vs lists the vertices whose degrees we sum. Require that every endpoint appears exactly once on the roster. Isolated vertices make no contribution. We will derive the degree-sum formula by adding endpoints one at a time.

Counting occurrences. Adding a second copy of isolated vertex 2 to the sample roster changes the degree list to 4,2,0,0. Its sum remains six. Repeating vertex 0 instead would count four endpoint occurrences twice. The roster law therefore controls the labels that actually occur in edges.
-/

namespace MathBooks.Discrete.S10_R

abbrev Edges := List (Nat × Nat)
def ends : Edges → List Nat
  | [] => []
  | (u,v) :: es => u :: v :: ends es
def degrees (vs xs : List Nat) := vs.map (fun v => xs.count v)
def total (vs xs : List Nat) := (degrees vs xs).sum
def Roster (vs : List Nat) (es : Edges) :=
  ∀ e ∈ es, vs.count e.1 = 1 ∧ vs.count e.2 = 1

/-!
Lemma 10.9.1. Effect of one endpoint. Prepending x to the endpoint list increases the degree sum by the number of copies of x on the roster.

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
Example 10.9.2. A loop and a double edge. Compute the degree list for roster \[0,1,2\], with one loop at 0 and two parallel edges between 0 and 1.

Solution. The loop gives 0 two occurrences. The parallel edges give both 0 and 1 two more each. Vertex 2 is isolated. The total is six for three edges.
-/

theorem sample :
    degrees [0,1,2] (ends [(0,0),(0,1),(0,1)]) = [4,2,0] := by
  decide

/-!
Exercise 10.9.3. The handshaking lemma. For every valid roster, show that the sum of degrees is twice the edge count.

Hint. Change the order of summation from vertices to edges.

Solution. Remove the first edge. The roster remains valid for the tail, whose degree sum is known by induction. Put back the two endpoints. The bump theorem adds one for each of them, including when they coincide.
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
Exercise 10.9.4. An impossible degree list. Rule out a graph with a valid roster and degrees \[3,3,3,2,2\].

Hint. Check the parity of the proposed degree sum.

Solution. The proposed sum is thirteen. Every graph with a valid roster would instead have degree sum equal to twice a natural number. The parity contradiction applies even if loops and repeated edges are allowed.
-/

theorem impossible (vs : List Nat) (es : Edges) (h : Roster vs es) :
    degrees vs (ends es) ≠ [3,3,3,2,2] := by
  intro eq
  have t := handshake vs es h
  unfold total at t
  rw [eq] at t
  change 13 = 2 * es.length at t
  omega

end MathBooks.Discrete.S10_R

/-!
Parity beyond the example. Write each even degree as twice a natural number and each odd degree as twice a natural number plus one. The total is twice a sum plus the number of odd-degree vertices. Since the handshake identity makes the total even, the number of odd-degree vertices must also be even.

Reading note. The roster condition prevents both omission and double counting of a nonisolated vertex. It deliberately permits repeated isolated vertices, since each corresponding summand is zero.

## 11. Trees

[Read chapter 11](books/Discrete.pdf#page=122)

Prerequisites. Inductive types, powers of two and graph paths.

In a rooted tree, the route to a vertex determines a sequence of decisions. That observation links structural identities, traversal algorithms, spanning trees and binary codes.

Workshop. In §11.R reduce the bit budget below the depth of a branch. Distinguish the surviving slots from all leaves.

Scope. Rooted shapes, rank certificates and bounded code trees have distinct assumptions. The weighted optimization uses three stations.

### 11.1 · How many leaves can a tree have?

A tree is a connected undirected graph without cycles. Choosing a root gives each other vertex a parent, the neighbor on the unique simple path toward that root. In this section each node has zero, one or two children. Call these nodes leaves, links and forks respectively. Section 5.3 treated the full binary case. Do long chains of links disturb its formula relating leaves and forks?

Extending a codeword. At length three the codeword 0 covers 000,001,010,011. The codeword 10 covers 100 and 101, while 11 covers 110 and 111. Each three-bit string reaches exactly one leaf, so these groups partition all eight strings.

Why the parent is unique. Connectivity supplies a path to the root, and repeated portions can be deleted to obtain a simple path. Two different simple paths would diverge and meet again, forming a cycle. Thus the neighbor toward the root is uniquely determined at each nonroot vertex.
-/

namespace MathBooks.Discrete.S11_1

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
Theorem 11.1.1. One extra leaf even with unary nodes. Every finite tree built from these three constructors has exactly one more leaf than it has forks.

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
Example 11.1.2. An uneven split. Compute the numbers of leaves, forks and links when the root has a left leaf and a right child bearing a single leaf.

Solution. The left subtree contributes one leaf. The right subtree contributes one leaf and one link. Include the root to get two leaves, one fork and one link.
-/

theorem small :
    let t := fork leaf (link leaf)
    tips t = 2 ∧ forks t = 1 ∧ links t = 1 := ⟨rfl, rfl, rfl⟩

/-!
Exercise 11.1.3. Counting edges by parents. Prove that the number of edges is twice the number of forks plus the number of links.

Hint. Count outgoing edges at each kind of parent.

Solution. A leaf has no edges. A link contributes one new edge to the count for its child, exactly matching its coefficient. A fork combines two subtrees and creates two additional edges. By induction the existing edges count the old links once and the old forks twice, leaving the two new edges to account for the new fork.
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
Exercise 11.1.4. A tree identity. Show that the edge count plus one is the total vertex count for this class of trees.

Hint. Substitute the relation between leaves and forks into the edge count.

Solution. Partition the vertices into leaves, forks and links. The leaf formula gives twice the number of forks plus the number of links plus one in total. Substituting the edge formula proves the identity.
-/

theorem treeCount (t : Tree) :
    edges t + 1 = tips t + forks t + links t := by
  rw [excess, outgoing]
  omega

end MathBooks.Discrete.S11_1

/-!
Checking a single link. A link above one leaf has one edge, one link, one leaf and no forks. In general, replacing the number of leaves by the number of forks plus one gives total vertices equal to twice the forks plus the links plus one. The first two terms count edges.

Reading note. A chain of links can add an arbitrary number of vertices without changing the leaf count. Only the forks create additional paths that end at different leaves.

### 11.2 · What can binary questions distinguish?

An adaptive interview asks one yes-or-no question at a time. Each answer selects a subtree, so different respondents may face different follow-up questions. A terminal leaf gives one verdict. If every possible case must end at a different leaf, the leaf count bounds the number of cases that can be distinguished. Let the height be the largest number of questions along any root-to-leaf path. A verdict alone has height zero.

From answers to leaves. Each possible cut in a search must lead to a distinct terminal verdict if the procedure always reports the correct cut. Otherwise the same verdict would need to name two different cuts. A depth-two interview has at most four leaves and cannot separate five cuts.
-/

namespace MathBooks.Discrete.S11_2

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
Theorem 11.2.1. Capacity of a bounded interview. If a quiz has depth at most n, it has at most 2ⁿ terminal leaves.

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
Example 11.2.2. Three possible verdicts. Build a quiz with three leaves and depth two.

Solution. Allow an immediate verdict on the yes branch. On the no branch ask a second question with two terminal answers. The longest path contains two questions.
-/

theorem three :
    let q := ask done (ask done done)
    answers q = 3 ∧ depth q = 2 := ⟨rfl, rfl⟩

/-!
Exercise 11.2.3. A lower bound for twenty cases. Prove that any quiz with at least twenty leaves has depth at least five.

Hint. Compare the leaf bound at depth four with twenty.

Solution. A budget of four permits at most sixteen leaves by the capacity theorem. If the depth were below five, it would meet this budget and contradict the required twenty.
-/

theorem twenty (q : Quiz) (h : 20 ≤ answers q) : 5 ≤ depth q := by
  by_cases k : depth q ≤ 4
  · have a : answers q ≤ 16 := capacity q 4 k
    omega
  · omega

/-!
Exercise 11.2.4. Sharpness for every budget. Prove that the complete quiz built by repeating the same shape on both branches has depth n and exactly 2ⁿ leaves.

Hint. Doubling the complete shape doubles its leaf count.

Solution. At zero the depth is zero and there is one leaf. At the next level both subtrees have depth n, so the maximum is n. Their leaf counts add to twice 2ⁿ. This achieves the capacity bound.
-/

theorem sharp (n : Nat) :
    depth (complete n) = n ∧ answers (complete n) = 2^n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [complete, depth, answers, ih.1, ih.2, Nat.pow_succ]
    omega

end MathBooks.Discrete.S11_2

/-!
A capacity of thirty-two. Four questions permit at most sixteen leaves, fewer than the twenty required. Five questions allow a complete tree of thirty-two leaves. Whether the allowed questions can realize the necessary splits is a further issue. Questions with the same answer for all twenty cases cannot separate any pair.

Reading note. Capacity imposes a necessary condition on a decision procedure. If questions are restricted, even a tree with enough leaves might be impossible to realize using the permitted tests.

### 11.3 · Traversal and reflection

Choose an order in which to visit the root and its subtrees. Preorder emits the root before descending left and right. Postorder emits it after both children. Inorder inserts it between them. Here an empty subtree contributes an empty list and each node carries a natural-number label. Reflect a tree by swapping children everywhere. How does changing the tree alter the list emitted by a traversal?

The root moves first. The original tree with root 4 and children 1 and 9 has postorder \[1,9,4\]. Its mirror has preorder \[4,9,1\]. Reversal moves the root to the front and exchanges the two child blocks because reversing a concatenation reverses the order of its pieces.
-/

namespace MathBooks.Discrete.S11_3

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
Theorem 11.3.1. Exchanging preorder and postorder. The preorder of a reflected tree equals the reverse of the original postorder.

Proof. The empty case gives two empty lists. For a node labeled a, reverse the postorder. The final a moves to the front, then come the reversed right and left traversals. By induction those traversals are preorders of the reflected children, in precisely the required order.
-/

theorem swapOrder (t : Tree) : pre (mirror t) = (post t).reverse := by
  induction t with
  | nil => rfl
  | node l a r il ir =>
    simp [mirror, pre, post, il, ir, List.reverse_append]

/-!
Example 11.3.2. Three orders for one tree. Take root 4 with leaf children 1 and 9. Find the three traversals.

Solution. The child labels stay in left-to-right order. Put 4 at the front for preorder, between them for inorder and at the end for postorder.
-/

theorem trace :
    let t := node (node nil 1 nil) 4 (node nil 9 nil)
    pre t = [4,1,9] ∧ mid t = [1,4,9] ∧ post t = [1,9,4] :=
  ⟨rfl, rfl, rfl⟩

/-!
Exercise 11.3.3. Recovering the original shape. Prove that reflecting twice returns the entire original labeled tree.

Hint. Apply the two induction hypotheses after the children return to their original positions.

Solution. At a node the first reflection exchanges the children and the second puts them back in place. Each child has been reflected twice, so both reduce by induction. The labels were untouched.
-/

theorem twice (t : Tree) : mirror (mirror t) = t := by
  induction t with
  | nil => rfl
  | node l a r il ir => simp [mirror, il, ir]

/-!
Exercise 11.3.4. Reflection of inorder. Prove that reflection reverses the inorder traversal.

Hint. Reverse the concatenation in the opposite order.

Solution. Reversing the original list puts the reversed right subtree first and the reversed left subtree last. A singleton containing the root reverses to itself. Apply the two induction hypotheses and reassociate list concatenation.
-/

theorem reflectedMid (t : Tree) : mid (mirror t) = (mid t).reverse := by
  induction t with
  | nil => rfl
  | node l a r il ir =>
    simp [mirror, mid, il, ir, List.reverse_append, List.append_assoc]

end MathBooks.Discrete.S11_3

/-!
What a list can hide. Give two nodes the same label 5. A root with a left child and a root with a right child both have inorder \[5,5\]. The traversal cannot distinguish these shapes. Reflecting twice restores every child position as well as each label, a stronger conclusion.

Reading note. The proofs compare complete lists. Even repeated labels are safe because the argument follows the recursive structure, without trying to recover tree shape from a sequence of values.

### 11.4 · Certifying a spanning tree by ranks

A spanning tree uses all the vertices of a connected graph and selects just enough edges to connect them without a cycle. Choose a root r and let every other vertex select one adjacent parent p(v). Assign each vertex a natural rank d(v) strictly larger than its parent’s. We verify the central connectivity property by tracing parent pointers. The root needs no outgoing edge, even if its parent field stores the root itself.

Reaching a root by ranks. If a vertex has rank k, at most k parent steps can occur before reaching the root. Otherwise the rank would have to become negative. This argument proves termination of the parent chain. To use it inside a graph, each selected parent must also be an adjacent vertex.
-/

namespace MathBooks.Discrete.S11_4

variable {V : Type}
def Falls (r : V) (p : V → V) (d : V → Nat) :=
  ∀ x, x ≠ r → d (p x) < d x
inductive Climbs (p : V → V) (r : V) : V → Prop
  | root : Climbs p r r
  | up {x} : x ≠ r → Climbs p r (p x) → Climbs p r x
def Link (x y : Nat) := x = y + 1 ∨ y = x + 1

/-!
Lemma 11.4.1. Reaching a root by decreasing ranks. Whenever the rank falls on every nonroot parent step, every vertex has a finite chain of parent steps to r.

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
Example 11.4.2. Selecting the predecessor. On the natural-number line, verify that each nonzero vertex is linked to its predecessor and that the vertex number gives a decreasing rank.

Solution. At a positive x, the predecessor plus one equals x, so the first branch of Link holds. Its rank is x − 1, strictly below x. The root zero needs no comparison.
-/

theorem line : (∀ x, x ≠ 0 → Link x (x-1)) ∧
    Falls 0 (fun x => x-1) id := by
  simp only [Falls, Link, id]
  constructor <;> intros <;> omega

/-!
Exercise 11.4.3. Applying the certificate. Show that every natural-numbered vertex reaches zero using only predecessor selections.

Hint. Use the vertex label as the rank that decreases at each parent step.

Solution. Use the second half of the line certificate with the general theorem. The rank bound varies with the starting vertex. No uniform bound over all vertices is needed.
-/

theorem lineClimb (x : Nat) : Climbs (fun y => y-1) 0 x :=
  reaches 0 _ id line.2 x

/-!
Exercise 11.4.4. Ruling out a two-cycle. Show that two nonroot vertices cannot select each other as parents when the rank falls.

Hint. Write the two strict rank comparisons side by side.

Solution. Each selection implies a strict inequality in the opposite direction. Substitute the two parent equalities into the rank comparisons. The resulting pair contradicts transitivity and irreflexivity of the strict order.
-/

theorem noPair (r : V) (p : V → V) (d : V → Nat)
    (h : Falls r p d) (x y : V) (a : x ≠ r) (b : y ≠ r)
    (u : p x = y) (v : p y = x) : False := by
  have i := h x a
  have j := h y b
  rw [u] at i
  rw [v] at j
  omega

end MathBooks.Discrete.S11_4

/-!
Excluding longer cycles. Suppose the selected undirected edges contain a simple cycle. Choose a vertex of greatest rank on it. Both cycle neighbors have strictly lower ranks because each selected edge joins unequal ranks. The vertex would have to select both neighbors as parents, contradicting the single parent choice.

Reading note. For a finite graph each nonroot contributes one selection. Excluding mutual selections ensures these are distinct undirected edges. Verifying adjacency in the original graph remains a separate obligation.

### 11.5 · Optimizing a three-station network

Three stations are linked in a triangle, with edge costs a, b and c. A minimum spanning tree connects all stations at the lowest total cost among spanning trees. Here a single edge leaves one station isolated, any two edges connect all stations without a cycle, and all three form a cycle. Thus every candidate is specified by its one omitted edge. This small setting lets us prove an exchange criterion in both directions.

Three candidates. With edge costs 5,2,8, the costs obtained by omitting the first, second or third edge are 10,13,7 respectively. The three checks exhaust the triangle because every pair of its edges connects the three stations and contains no cycle.
-/

namespace MathBooks.Discrete.S11_5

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
Theorem 11.5.1. Dropping a maximum-cost edge. Omitting the third edge is optimal exactly when its cost c is at least both a and b.

Proof. Compare a + b against b + c. Cancel b to obtain a ≤ c. Comparing with a + c and canceling a gives b ≤ c. Conversely these inequalities give the two required comparisons, and comparison with the same tree is reflexive.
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
Example 11.5.2. A small budget. For costs 5, 2 and 8, certify a tree of minimum cost 7.

Solution. The third edge is at least as expensive as either alternative. Omit it and add the two retained costs, giving 5 + 2 = 7.
-/

theorem budget : Best 5 2 8 third ∧ cost 5 2 8 third = 7 :=
  ⟨(criterion 5 2 8).mpr (by decide), rfl⟩

/-!
Exercise 11.5.3. A tie for the maximum. Find two distinct optimal choices for costs 3, 7 and 7.

Hint. Omit one of the tied edges at a time.

Solution. Omitting either expensive edge leaves one cost of 7 and one of 3. Omitting the cheap edge leaves 14. The two expensive edges have the same weight but correspond to different choices of tree.
-/

theorem tie : Best 3 7 7 second ∧ Best 3 7 7 third ∧ second ≠ third := by
  refine ⟨?_, (criterion _ _ _).mpr (by decide), by intro h; cases h⟩
  intro s
  cases s <;> decide

/-!
Exercise 11.5.4. When the optimum is unique. If a and b are strictly smaller than c, prove that every optimal tree omits the third edge.

Hint. Compare the cost of each tree retaining the most expensive edge with the one omitting it.

Solution. Compare a proposed optimum with the tree omitting c. Omitting a would require b + c ≤ a + b, contradicting a < c. Omitting b gives the other contradiction. The remaining choice is exactly the claimed tree.
-/

theorem unique (a b c : Nat) (ha : a < c) (hb : b < c)
    (t : Omit) (h : Best a b c t) : t = third := by
  have cmp := h third
  cases t <;> simp only [cost] at cmp <;> first | rfl | omega

end MathBooks.Discrete.S11_5

/-!
Three ways to tie. If every edge costs four, all three choices cost eight. If the costs are 3,7,7, exactly two choices cost ten. A uniquely largest edge, by contrast, must be omitted because retaining it and dropping either cheaper edge strictly raises the total.

Reading note. For a graph with more edges, an exchange must preserve both connectivity and acyclicity. On a triangle every exchange between retained and omitted edges has this property automatically.

### 11.R · A capacity law for binary codes

Label a left branch 0 and a right branch 1. Each leaf in the resulting code tree represents the word read along its path. No codeword can be a proper prefix of another because a leaf has no children. Fix a budget n at least as large as the height. A leaf at depth k occupies 2 raised to the power n − k possible length-n extensions. Count these extensions recursively and recover the binary Kraft equality in integer form.

Counting extensions by leaf. A leaf at depth k ≤ n fixes its first k bits and leaves n − k free. Its contribution is two raised to the number of free bits. These contributions are disjoint because paths to distinct leaves diverge. In a finite full binary tree every sufficiently long word reaches a leaf.
-/

namespace MathBooks.Discrete.S11_R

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
Theorem 11.6.1. Exact filling of a binary code tree. If height t ≤ n, then slots t n = 2ⁿ.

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
Example 11.6.2. A variable-length code. For words 0, 10 and 11, calculate each branch contribution and the total at budget three.

Solution. After the first bit the leaf on the left has two bits free, giving four strings. The right branch splits into two leaves with one free bit each, giving two plus two. Together they account for all eight strings.
-/

theorem sample : slots word 2 = 4 ∧ slots (branch word word) 2 = 4 ∧
    slots (branch word (branch word word)) 3 = 8 :=
  ⟨rfl, rfl, rfl⟩

/-!
Exercise 11.6.3. An insufficient budget. Show that the same tree occupies only one slot at budget one.

Hint. Stop the recursion as soon as the bit budget reaches zero.

Solution. The left codeword fits exactly, so the leaf contributes one. The right subtree still requires a branch with zero remaining bits and contributes zero. This demonstrates the role of the height hypothesis.
-/

theorem short : slots (branch word (branch word word)) 1 = 1 := rfl

/-!
Exercise 11.6.4. Bounding incomplete counts. Prove slots t n ≤ 2ⁿ for every budget, including those below the tree height.

Hint. Induct on the budget, allowing the tree to vary.

Solution. Use structural induction again. The leaf case is unchanged. With no remaining bits a branch contributes zero. With positive budget each subtree contributes at most half the total by induction. Adding the two inequalities proves the bound.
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

end MathBooks.Discrete.S11_R

/-!
An incomplete code. The code consisting of 0 and 10 is prefix-free. At budget two it covers 00,01,10 and misses 11. Its fractional total is 1/2 + 1/4 = 3/4. The equality for full binary trees uses the presence of both children at every branch.

Reading note. To recover the familiar fractional form, divide the equality by 2ⁿ. Each leaf at depth k contributes a share of 1/2ᵏ, and all those shares sum to one.

## 12. Boolean algebra

[Read chapter 12](books/Discrete.pdf#page=133)

Prerequisites. Boolean values, truth tables and list recursion.

We work from complete truth tables towards compact gate networks. The chapter ends by composing a one-bit adder into a circuit whose arithmetic meaning we can prove for every length.

Workshop. Follow a true carry through a string of equal-length inputs in §12.R. Keep both incoming carry possibilities in the induction.

Scope. Bit operations act on Boolean inputs. The adder theorem counts the outgoing carry as part of the value.

### 12.1 · Functions on bits

A Boolean function assigns one output bit to each input word. A truth table lists these values in a fixed order. With two inputs there are four rows, ordered here as 00, 01, 10, 11. In Lean, Bool is a data type and an equality such as f x = true is a proposition about that data. The distinction matters when switching from evaluating a circuit to proving that two circuits agree.

Two output wires. Read the output as a two-bit numeral with the carry on the left. Inputs 1 and 1 produce carry 1 and low bit 0, so the numeral 10 represents two. The same rule gives the value low + 2·carry in each row.

Four rows suffice. In the order 00,01,10,11, the equality detector produces 1,0,0,1. Any proposed implementation with the same four outputs agrees on every possible input pair. Function extensionality then turns those individual equalities into a single equality of Boolean functions.
-/

namespace MathBooks.Discrete.S12_1

def agree (x y : Bool) : Bool := (x && y) || (!x && !y)

/-!
Theorem 12.1.1. Extensionality for a two-input table. Two functions of two bits are equal if they agree at 00, 01, 10 and 11.

Proof. Equality of functions follows from equality at every input. Select arbitrary input bits x and y, then split on both. In each branch exactly one supplied row gives the needed equality. This justifies using a four-row table as a complete certificate for this arity.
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
Example 12.1.2. An equality detector. Prove that agree computes the Boolean equality comparison.

Solution. The first conjunction accepts 11 and the second accepts 00. At 01 and 10 neither accepts. The four values are therefore true, false, false, true, exactly the table of equality.
-/

theorem equalityGate : agree = (fun x y : Bool => x == y) :=
  table _ _ rfl rfl rfl rfl

/-!
Exercise 12.1.3. Input exchange. Show that exchanging the two inputs leaves the equality detector unchanged.

Hint. Inspect the two off-diagonal rows.

Solution. Swapping bits exchanges rows 01 and 10 and fixes the diagonal rows. The two exchanged values are both false, so all four rows are preserved.
-/

theorem symmetric (x y : Bool) : agree x y = agree y x := by
  cases x <;> cases y <;> rfl

/-!
Exercise 12.1.4. Classifying unary functions. Prove that a function of one bit is constant or takes the form identity or negation.

Hint. The two output bits determine the entire function.

Solution. Read the two outputs in order. The patterns 00 and 11 are the constants. The pattern 01 returns the input and 10 flips it. To formalize the classification, split on both recorded results and use function extensionality in each case.
-/

theorem unary (f : Bool → Bool) :
    f = (fun _ => false) ∨ f = id ∨ f = Bool.not ∨
    f = (fun _ => true) := by
  cases a : f false <;> cases b : f true
  · left; funext x; cases x <;> assumption
  · right; left; funext x; cases x <;> assumption
  · right; right; left; funext x; cases x <;> assumption
  · right; right; right; funext x; cases x <;> assumption

end MathBooks.Discrete.S12_1

/-!
The four unary tables. Record the values at false and true in that order. The patterns 00 and 11 give constants, 01 gives identity and 10 gives negation. Two inputs raise the number of rows to four, yielding sixteen functions because each output bit can be chosen independently.

Reading note. Count the rows before enumerating outputs. Two input bits produce four rows. A choice of one output at each row then gives sixteen possible functions.

### 12.2 · From a table to a formula

A literal is an input bit or its negation. A minterm is a conjunction containing one literal for each input. It selects a single row. Taking the disjunction of selected rows gives disjunctive normal form. Another representation uses a selector. The expression mux s a b means choose a when s is false and b when s is true. Both constructions turn a table into a circuit without guessing a formula.

Selecting the XOR rows. Exclusive OR accepts precisely rows 01 and 10. The first row contributes the term “not x and y”, and the second contributes “x and not y”. Grouping by x gives a selector whose low branch passes y and whose high branch flips it.
-/

namespace MathBooks.Discrete.S12_2

def mux (s a b : Bool) := (!s && a) || (s && b)
def rows (f : Bool → Bool → Bool) (x y : Bool) :=
  (!x && !y && f false false) || (!x && y && f false true) ||
  (x && !y && f true false) || (x && y && f true true)

/-!
Theorem 12.2.1. Expansion in one input. Let F be any Boolean-valued function of a bit and a parameter of type A. It can be recovered by selecting between its two restrictions at false and true.

Proof. When the selector is false, its negation activates the low branch and the high branch contributes false. When it is true the roles reverse. The parameter is never inspected, so it can encode an entire remaining word of arbitrary length.
-/

theorem expand {A : Type} (F : Bool → A → Bool) (s : Bool) (z : A) :
    F s z = mux s (F false z) (F true z) := by
  cases s <;> simp [mux]

/-!
Example 12.2.2. An exclusive choice. Build exclusive OR using one selector, y and its negation.

Solution. When x is false the output should be y. When x is true the output should be its complement. Feeding these two signals to the respective branches gives precisely the requested table.
-/

theorem xorMux (x y : Bool) : (x ^^ y) = mux x y (!y) := by
  cases x <;> cases y <;> rfl

/-!
Exercise 12.2.3. All four minterms. Prove that the formula rows reconstructs any two-input Boolean function.

Hint. At a fixed input only one minterm can contribute.

Solution. Fix x and y. Exactly one input pattern matches the literals in a minterm. Its coefficient is f x y. The other three terms contain a false literal and contribute false, so the disjunction has the desired value.
-/

theorem normalForm (f : Bool → Bool → Bool) : rows f = f := by
  funext x y
  cases x <;> cases y <;> simp [rows]

/-!
Exercise 12.2.4. Recognizing a redundant input. Assume the restrictions F false and F true coincide. Prove that F s is the same function for every selector value s.

Hint. Split on the Boolean selector s.

Solution. At the low setting this is reflexivity. At the high setting use the assumed equality in the reverse direction. This is equality of functions on the remaining parameter, so one proof removes the selector for every input.
-/

theorem irrelevant {A : Type} (F : Bool → A → Bool)
    (h : F false = F true) (s : Bool) : F s = F false := by
  cases s
  · rfl
  · exact h.symm

end MathBooks.Discrete.S12_2

/-!
A wire we can remove. Take F(s,z) = z. Both restrictions are the identity on the second input, so either branch returns z. More generally, if the restrictions agree as functions, the selector can be replaced by their common output for every parameter value at once.

Reading note. The expansion works with entire subfunctions. If two restrictions coincide, a circuit can reuse the same signal. In a large decision diagram this saves every node below a duplicated branch.

### 12.3 · A universal gate and a half adder

An AND gate produces true exactly when both inputs are true. A NAND gate negates this result. A family of gates is functionally complete when it can express every Boolean function of positive finite arity. Section 12.2 gives a construction from literals, conjunctions and disjunctions. We first realize those three operations using NAND, then combine four NAND gates to produce the low bit of a sum. A wire may feed several gates.

From gates to arbitrary tables. For each accepting row, form a conjunction using each input positively for a one and negated for a zero. Disjoin these row tests. If no row is accepted, combine one input with its negation by AND. For any positive arity, the three NAND identities implement every operation in this construction.
-/

namespace MathBooks.Discrete.S12_3

def nand (x y : Bool) := !(x && y)
def low (x y : Bool) :=
  let t := nand x y
  nand (nand x t) (nand y t)
def bit (x : Bool) : Nat := if x then 1 else 0

/-!
Theorem 12.3.1. A basis from NAND. For every pair of bits, NAND realizes negation by tying its inputs, AND by negating a NAND, and OR by applying NAND to the two negations.

Proof. Tying the inputs computes ¬(x ∧ x), which reduces to ¬x. Negating ¬(x ∧ y) gives the conjunction. Finally, ¬(¬x ∧ ¬y) is true when at least one original input is true. The Lean proof checks these three equations together on the four input pairs.
-/

theorem basis (x y : Bool) :
    nand x x = (!x) ∧ nand (nand x y) (nand x y) = (x && y) ∧
    nand (nand x x) (nand y y) = (x || y) := by
  cases x <;> cases y <;> decide

/-!
Example 12.3.2. One evaluation. Trace the shared wire and output of low at x = y = true.

Solution. The shared signal t is false. Both middle gates receive a false input and therefore return true. The last gate receives two true inputs, producing false. The sum of one and one has low bit zero.
-/

theorem trace11 : nand true true = false ∧ low true true = false :=
  ⟨rfl, rfl⟩

/-!
Exercise 12.3.3. Identify the low bit. Show that low computes exclusive OR.

Hint. Compare the low bit on equal and unequal inputs.

Solution. When the inputs differ, t is true. One middle output is true and the other false, giving final output true. Equal inputs make both middle outputs true, so the last gate returns false.
-/

theorem lowXor (x y : Bool) : low x y = (x ^^ y) := by
  cases x <;> cases y <;> rfl

/-!
Exercise 12.3.4. Value of a half adder. Prove that the sum of input values equals the low bit plus twice the value of the AND output.

Hint. Check the carry weight on the row with two true inputs.

Solution. The possible totals are zero, one and two. Only total two sets the carry, while exactly total one sets the low bit. Hence the pair, interpreted with weights two and one, represents the original sum in every case.
-/

theorem half (x y : Bool) :
    bit x + bit y = bit (low x y) + 2 * bit (x && y) := by
  cases x <;> cases y <;> rfl

end MathBooks.Discrete.S12_3

/-!
Sharing a wire. The Boolean comparison for unequal inputs and exclusive OR both give the row pattern 0,1,1,0. A four-gate circuit uses its first NAND output twice. Negating that shared output with one more NAND supplies the carry, giving a complete half adder.

Reading note. Counting gates requires keeping track of shared signals. In low, the name t denotes one gate feeding two others. Expanding it twice as text can overestimate the hardware cost.

### 12.4 · Removing redundant gates

Each product in a sum-of-products formula covers a set of truth-table rows. Dropping a literal doubles the covered block when that input was previously fixed. A valid simplification must keep every required one and introduce no forbidden one. A Karnaugh map arranges neighboring cells so that adjacent labels differ in one bit. This makes pairs of minterms that can be merged easy to find. We work directly with their formulas.

Adjacent cells. Order the yz columns as 00,01,11,10. Adjacent columns differ in one bit, including the wraparound pair. In the row x = 1, columns 11 and 10 merge into the condition x and y. Their opposite values of z no longer affect membership.
-/

namespace MathBooks.Discrete.S12_4

def wide (x y z : Bool) := (x && y) || (!x && z) || (y && z)
def slim (x y z : Bool) := (x && y) || (!x && z)

/-!
Theorem 12.4.1. The consensus identity. For all x, y and z, wide and slim agree. In particular, the product y ∧ z is redundant.

Proof. If x is true, the first product equals y, which already covers every row with y and z true. If x is false, the second product equals z and covers those rows. Thus the last product never adds a new one. No other row changes on deleting it.
-/

theorem consensus (x y z : Bool) : wide x y z = slim x y z := by
  cases x <;> cases y <;> cases z <;> rfl

/-!
Example 12.4.2. Merge two adjacent cells. Simplify (x ∧ y ∧ z) ∨ (x ∧ y ∧ ¬z).

Solution. Both rows require x and y. If those are true, one of z and its complement always fires. The result is simply x ∧ y, independent of z.
-/

theorem merge (x y z : Bool) :
    ((x && y && z) || (x && y && !z)) = (x && y) := by
  cases x <;> cases y <;> cases z <;> rfl

/-!
Exercise 12.4.3. Can the first term go? Exhibit a row where removing x ∧ y from slim changes its value.

Hint. Make the removed product true and the other product false.

Solution. Set x and y true and z false. The first product alone is true and the second contains ¬x. Deleting the first product changes the result to false. This one witness rules out the proposed deletion.
-/

theorem needFirst :
    ∃ x y z, slim x y z ≠ (!x && z) :=
  ⟨true, true, false, by decide⟩

/-!
Exercise 12.4.4. A lower bound on inputs. Show that no function of y and z alone agrees with slim on every row.

Hint. Fix y and z, then vary x until the outputs differ.

Solution. Hold y true and z false. The output is now exactly x. If a function of the two fixed bits agreed on both possible x values, it would return false and true on the same pair. This contradicts determinism.
-/

theorem needsX :
    ¬ ∃ f : Bool → Bool → Bool, ∀ x y z, slim x y z = f y z := by
  rintro ⟨f, h⟩
  have e := (h false true false).trans (h true true false).symm
  exact Bool.false_ne_true e

end MathBooks.Discrete.S12_4

/-!
Testing each input. With y true and z false, the output equals x. With x true, the output equals y. With x false, the output equals z. In each case changing just the selected input can change the answer, so any equivalent circuit must depend on all three.

Reading note. An irredundant expression can still have a cheaper equivalent in another basis. A global minimum requires a specified cost model and a lower bound that applies to all candidate circuits.

### 12.R · A verified ripple-carry adder

A full adder reads bits x, y and a carry c. Its low output is their parity and its high output records whether at least two inputs are true. Cascading stages from the least significant end lets each carry feed the next position. We model aligned inputs by a list of bit pairs. Two projections give their values, and the evaluator returns the entire result including any final carry. Our specification will work at every word length.

Following a carry. In the addition 3 + 1, the low stage receives (1,1,0) and returns low bit zero with carry one. The next receives (1,0,1) and returns the same output. The final carry has value four, so the natural-number result includes the overflow.
-/

namespace MathBooks.Discrete.S12_R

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
Lemma 12.5.1. The local conservation law. The three input values sum to the low output plus twice the high output.

Proof. The totals zero through three correspond respectively to output pairs (high, low) equal to 00, 01, 10 and 11. The second term of hi handles the case of one true data bit and an incoming carry. The first handles two true data bits. All eight rows are covered.
-/

theorem stage (x y c : Bool) :
    v x + v y + v c = v (lo x y c) + 2 * v (hi x y c) := by
  cases x <;> cases y <;> cases c <;> rfl

/-!
Example 12.5.2. A long carry. Evaluate the two-bit addition 3 + 1 with no incoming carry.

Solution. The low position adds one to one and emits a zero with carry one. The second position adds one to zero with that carry, again emitting zero with carry one. The final carry has weight four. The output is therefore 100 in binary.
-/

theorem overflowExample :
    ripple [(true,true), (true,false)] false = 4 := rfl

/-!
Exercise 12.5.3. All word lengths. For every input word and carry, prove that ripple returns the sum of both projected values and the incoming carry.

Hint. Strengthen the induction hypothesis to permit either incoming carry.

Solution. Induct on the word while leaving the carry arbitrary. On the empty word only the carry contributes. On a head pair, apply the induction hypothesis to the tail with the newly computed high bit. The stage equation replaces the low bit and twice that carry by the three input values. Collect the two doubled tail values with their respective head bits.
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
Exercise 12.5.4. Effect of the incoming carry. For one fixed pair of words, prove that changing the incoming carry from false to true adds exactly one to the output.

Hint. Compare the two specifications with the same words.

Solution. Apply the correctness theorem at the two carry values. The projected word values are identical. Only the last term changes, from zero to one. The evaluator preserves overflow, so this also holds for an all-ones input.
-/

theorem oneMore (w : Word) : ripple w true = ripple w false + 1 := by
  rw [correct, correct]
  simp [v]

end MathBooks.Discrete.S12_R

/-!
Why the carry stays arbitrary. Even if the initial carry is false, two true input bits force the tail call to start with a true carry. The induction hypothesis must therefore accept the computed high bit. Keeping the last carry explains why changing the initial carry always raises the result by exactly one.

Reading note. The stronger induction hypothesis is the key step. Even if the original task starts with a zero carry, the recursive call may start with a one. Generalizing c keeps both possibilities available.

## 13. Models of computation

[Read chapter 13](books/Discrete.pdf#page=142)

Prerequisites. Induction on words, transition functions and predicates.

Which distinctions between past inputs matter for the future? A machine stores some of them in its state. We use that observation to build recognizers and prove a limit on finite memory.

Workshop. Append the same block of ones to two all-zero prefixes in §13.R. Ask which final answer the states must share.

Scope. The impossibility argument assumes a collision property. Section E.4 proves it for Fin n and E.6 bounds the length of an error.

### 13.1 · Words, grammars and derivations

A word is a finite list of symbols. Concatenation joins two words and the empty word ε acts as an identity. A language is a set of words. A grammar describes how to build its members by production rules. Use false for an opening parenthesis and true for a closing one. Our grammar S → ε \| (S) \| SS generates expressions by nesting and joining. Lean stores a derivation as evidence of membership in an inductive predicate.

State before each input. For input 0110 starting from zero, the remembered bits just before the four updates are 0,0,1,1. Compare them with 0,1,1,0 in order. Disagreement occurs in positions two and four, yielding output 0101.

A derivation has a shape. Start with the empty word. Wrapping twice gives (()), whereas joining two separately wrapped empty words gives ()(). Both lengths are four, yet the first derivation ends with one child and the second with two. The last construction determines the available induction hypotheses.
-/

namespace MathBooks.Discrete.S13_1

inductive Balanced : List Bool → Prop where
  | empty : Balanced []
  | wrap {w} : Balanced w → Balanced (false :: (w ++ [true]))
  | join {u v} : Balanced u → Balanced v → Balanced (u ++ v)

/-!
Theorem 13.1.1. A length invariant. Every word derived by this grammar has length twice a natural number.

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
Example 13.1.2. Nested pairs. Give a derivation of the word (()).

Solution. Start at ε. One application of wrap yields (). The next application adds an outer pair, giving (()). In Lean the resulting lists reduce to the target by computation.
-/

theorem nested : Balanced [false, false, true, true] :=
  .wrap (.wrap .empty)

/-!
Exercise 13.1.3. Two pairs side by side. Give a derivation of ()().

Hint. Concatenate two copies of the shortest nonempty balanced word.

Solution. Build the two copies of () by wrapping the empty word separately. Join the two results. The intermediate lists specify the split point, which is not uniquely determined by the output of concatenation.
-/

theorem adjacent : Balanced [false, true, false, true] := by
  have p : Balanced [false, true] := .wrap .empty
  exact Balanced.join p p

/-!
Exercise 13.1.4. Ruling out a word. Show that the word (() cannot be derived.

Hint. Check the parity of the length under wrapping and joining.

Solution. Assume a derivation exists and apply the length invariant. The input has length three, so the witness would satisfy 3 = 2k. No natural number has this property.
-/

theorem oddWord : ¬ Balanced [false, false, true] := by
  intro h
  obtain ⟨k, hk⟩ := evenSize h
  change 3 = 2 * k at hk
  omega

end MathBooks.Discrete.S13_1

/-!
Even length is insufficient. The word “)(” has length two. Every nonempty derived word starts with an opening parenthesis, since a wrap places one first and a join begins with its first nonempty child. Induction on the derivation therefore rules out this even-length word.

Reading note. The induction variable here is a derivation. Joining may introduce two subderivations even when a word itself has only one head and tail. The grammar determines the proof shape.

### 13.2 · A transducer that remembers one bit

A Mealy machine emits a symbol as each input arrives. Its output depends on the state before the transition and on the incoming symbol. Consider an edge detector. Its state is the preceding bit, its new state is the current bit, and it emits true exactly when the two differ. At the start we must supply an initial preceding bit. The empty input produces no output.

Recovering the signal. Starting from zero, read the change bits 0101. A zero preserves the preceding signal and a one toggles it. The reconstructed bits are 0,1,1,0. After each step the decoder remembers exactly the bit the encoder used as its next state.
-/

namespace MathBooks.Discrete.S13_2

def changes : Bool → List Bool → List Bool
  | _, [] => []
  | p, x :: xs => (p ^^ x) :: changes x xs
def undo : Bool → List Bool → List Bool
  | _, [] => []
  | p, d :: ds => (p ^^ d) :: undo (p ^^ d) ds

/-!
Theorem 13.2.1. Reconstructing a signal. For every initial state p and input word w, applying undo to changes p w with the same p recovers w.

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
Example 13.2.2. Tracing a run. Start at false and feed the word 0110. What is emitted?

Solution. The input stays low, rises, stays high, then falls. Mark the changes by one and the other positions by zero. The result is 0101.
-/

theorem traceSignal :
    changes false [false,true,true,false] = [false,true,false,true] :=
  rfl

/-!
Exercise 13.2.3. No lost positions. Prove that the output and input have the same length for every starting state.

Hint. Count how many symbols each transition emits.

Solution. Both empty lists have length zero. Each transition adds one output bit and consumes one input bit. By induction on the remaining input, lengths match after that transition at the new starting state.
-/

theorem lengthLaw (w : List Bool) (p : Bool) :
    (changes p w).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons x xs ih => rw [changes, List.length_cons, ih, List.length_cons]

/-!
Exercise 13.2.4. Unknown initial state. Exhibit different inputs with identical outputs when the starting state can differ.

Hint. Change the first input along with the initial bit.

Solution. Take a single zero following zero and a single one following one. Neither changes, so both output a single zero. The inputs differ in their only position. The reconstruction theorem needs a common initial state.
-/

theorem ambiguity :
    changes false [false] = changes true [true] ∧
    [false] ≠ [true] := by decide

end MathBooks.Discrete.S13_2

/-!
Missing initial information. A previous zero followed by zero and a previous one followed by one both produce the change bit zero. Knowing the previous bit removes that ambiguity. With a fixed starting state, applying the decoder to two equal outputs recovers equal input words, establishing injectivity.

Reading note. A transducer may be reversible given its initial state while the raw output alone is ambiguous. Include that state in the specification of any decoding interface.

### 13.3 · Recognizers and concatenation

A deterministic finite automaton has a finite state set, an initial state, a transition for each state and input symbol, and a set of accepting states. Each symbol updates the state without producing an output word. Acceptance depends on the final state. We first define execution for an arbitrary state type Q. The theorem needs no finiteness assumption and therefore also applies to every finite automaton.

Expanding a fold. On two symbols a and b, folding from q first produces the intermediate state s(q,a), then s(s(q,a),b). Pausing after a preserves exactly the information needed for b. The library lemma List.foldl\_append states this same fact for arbitrary prefixes and suffixes.
-/

namespace MathBooks.Discrete.S13_3

def run {Q A : Type} (step : Q → A → Q) (q : Q) (w : List A) :=
  w.foldl step q
def toggle (q a : Bool) := q ^^ a

/-!
Lemma 13.3.1. The concatenation law. Running uv from q has the same result as first running u from q, then running v from that intermediate state.

Proof. Induct on u. At ε both computations run v from q. If u starts with a, the first transition sends q to step q a on both sides. Apply the induction hypothesis to the tail from that state. This is precisely the standard fold-left concatenation identity.
-/

theorem splitRun {Q A : Type} (s : Q → A → Q) (q : Q)
    (u v : List A) : run s q (u ++ v) = run s (run s q u) v :=
  List.foldl_append

/-!
Example 13.3.2. A two-state run. Use toggle from false and accept at true. Does 1011 pass?

Solution. The states after the four symbols are true, true, false and true. Each one flips the state and zero leaves it alone. The terminal state is accepting.
-/

theorem oddTrace : run toggle false [true,false,true,true] = true :=
  rfl

/-!
Exercise 13.3.3. An invisible prefix. Show that any two consecutive ones at the beginning of a word may be removed without changing the ending state of toggle.

Hint. Follow what two consecutive one transitions do to the state.

Solution. The pair sends false to true and back, or true to false and back. Thus the original state is restored before the rest of the input is read. The suffix is arbitrary.
-/

theorem erasePair (q : Bool) (v : List Bool) :
    run toggle q (true :: true :: v) = run toggle q v := by
  cases q <;> rfl

/-!
Exercise 13.3.4. Indistinguishable futures. If two prefixes take a deterministic machine from the same start to equal states, show that adding any common suffix preserves equality.

Hint. Resume the two computations with the same suffix.

Solution. Split each combined run at the boundary before the suffix. By hypothesis their intermediate states coincide. Substitution makes the two remaining executions identical.
-/

theorem sameFuture {Q A : Type} (s : Q → A → Q) (q : Q)
    (u v w : List A) (h : run s q u = run s q v) :
    run s q (u ++ w) = run s q (v ++ w) := by
  rw [splitRun, splitRun, h]

end MathBooks.Discrete.S13_3

/-!
Finding a distinguishing suffix. Start the toggle machine at false and compare the empty prefix with the prefix 1. Appending a common 1 produces the words 1 and 11, ending at true and false respectively. The prefixes must already have led to different states.

Reading note. To prove that two prefixes require different states, find one suffix on which their acceptance differs. This is the contrapositive of indistinguishability, and it drives lower bounds on state counts.

### 13.4 · Combining language recognizers

A language over A can be represented by a predicate on lists of A. For two deterministic recognizers, run both on the same word and store the pair of current states. The resulting product machine can recognize an intersection by accepting when both coordinates accept. Changing only that final test gives a union. We verify the central fact that makes this construction work for every word.

Following both coordinates. Starting at (0,0), the input 1101 produces the successive pairs (1,1), (0,1), (0,0), (1,1). The first coordinate records parity and the second remembers the last symbol. On empty input both coordinates keep their specified initial values.
-/

namespace MathBooks.Discrete.S13_4

variable {Q R A : Type}
def pairStep (s : Q → A → Q) (t : R → A → R)
    (p : Q × R) (a : A) := (s p.1 a, t p.2 a)
def parity (q a : Bool) := q ^^ a
def lastBit (_q a : Bool) := a

/-!
Theorem 13.4.1. Product simulation. The pair machine started at (q,r) ends in the pair of the separate final states for every input w.

Proof. On empty input all three runs keep their initial states. Assume the assertion holds for a tail and arbitrary starting states. On reading a, the first coordinate updates to s q a and the second to t r a. Apply the induction hypothesis from those states to settle the tail.
-/

theorem productRun (s : Q → A → Q) (t : R → A → R)
    (q : Q) (r : R) (w : List A) :
    w.foldl (pairStep s t) (q,r) = (w.foldl s q, w.foldl t r) := by
  induction w generalizing q r with
  | nil => rfl
  | cons a w ih => exact ih (s q a) (t r a)

/-!
Example 13.4.2. Two simultaneous tests. Start both bits at false. For input 1101, track the parity of ones and the last bit.

Solution. Three ones give odd parity. The final symbol is one, so the second coordinate also ends at true. The pair satisfies the intersection test.
-/

theorem bothPass :
    [true,true,false,true].foldl (pairStep parity lastBit)
      (false,false) = (true,true) := rfl

/-!
Exercise 13.4.3. Intersection. For state predicates P and T, show that testing both final coordinates is equivalent to acceptance by both separate machines.

Hint. Project the product run before applying the conjunction.

Solution. Name the final pair p. The simulation theorem lets us replace p by the ordered pair of independent results. The two projections then reduce to those results, leaving the same conjunction on each side.
-/

theorem intersection (s : Q → A → Q) (t : R → A → R)
    (P : Q → Prop) (T : R → Prop) (q : Q) (r : R) (w : List A) :
    let p := w.foldl (pairStep s t) (q,r)
    P p.1 ∧ T p.2 ↔ P (w.foldl s q) ∧ T (w.foldl t r) := by
  rw [productRun]

/-!
Exercise 13.4.4. Union. Prove the analogous recognition rule when either separate machine may accept.

Hint. Keep the same product run and change the final predicate.

Solution. The transition function and initial state stay fixed. Replace the final conjunction by a disjunction, apply the same simultaneous simulation, and reduce both projections. This includes the case where both machines accept.
-/

theorem unionRule (s : Q → A → Q) (t : R → A → R)
    (P : Q → Prop) (T : R → Prop) (q : Q) (r : R) (w : List A) :
    let p := w.foldl (pairStep s t) (q,r)
    P p.1 ∨ T p.2 ↔ P (w.foldl s q) ∨ T (w.foldl t r) := by
  rw [productRun]

end MathBooks.Discrete.S13_4

/-!
One transition, two languages. For input 11, the number of ones is even and the last bit is one. The parity and last-bit machine ends at (false,true), so union accepts while intersection rejects. Changing the final test leaves every transition and every intermediate state unchanged.

Reading note. Finiteness matters when calling the product a finite automaton. If the component spaces have m and n states, the pair space has mn possibilities, some of which may never be reached.

### 13.5 · A tape, a head and a transition

A Turing machine separates finite control from an unbounded tape. A transition reads the scanned symbol, writes a replacement, changes control state and moves the head. Model a two-way tape as a function from integers to bits, with false as blank. No tape boundary is needed. A configuration stores a tape and a head position. We focus on the tape part of a transition and verify that moving the head does not shift the stored data.

Writing before moving. Before the transition, cells −1,0,1 are all blank. Writing true at zero and moving left leaves their contents false,true,false. The head now reads the blank at −1. The model describes this tape operation separately from any control rule that chooses it.
-/

namespace MathBooks.Discrete.S13_5

structure Config where
  tape : Int → Bool
  head : Int
def tick (c : Config) (b : Bool) (right : Bool) : Config :=
  ⟨fun i => if i = c.head then b else c.tape i,
   if right then c.head + 1 else c.head - 1⟩

/-!
Theorem 13.5.1. A local write. For either direction, a tick stores b at the previous head position and leaves every other cell unchanged.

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
Example 13.5.2. Crossing zero. Begin on a blank tape at zero. Write true and move left. Verify the new position and the symbols at zero and at the new position.

Solution. The head reaches −1. The old coordinate zero stores true, while −1 retains the original blank. A natural-number head would fail to represent this move.
-/

theorem leftStep :
    let c := tick ⟨fun _ => false, 0⟩ true false
    c.head = -1 ∧ c.tape 0 = true ∧ c.tape (-1) = false := by
  decide

/-!
Exercise 13.5.3. Returning to the origin. Prove that a right tick followed by a left tick restores the initial head position for arbitrary writes.

Hint. Track the signed displacement over the two ticks.

Solution. The positions advance from h to h + 1 to (h + 1) − 1. Integer cancellation returns h. Neither the old tape nor the written bits enter this coordinate calculation.
-/

theorem headBack (c : Config) (a b : Bool) :
    (tick (tick c a true) b false).head = c.head := by
  simp [tick]

/-!
Exercise 13.5.4. Remembering the first write. In this two-step run, prove that the symbol written first survives at the original position.

Hint. Check which tape cell the second transition can overwrite.

Solution. The second write targets h + 1, which differs from h. Apply locality at the second step to reduce the cell value to its value after the first step. The first clause of locality then returns a.
-/

theorem survives (c : Config) (a b : Bool) :
    (tick (tick c a true) b false).tape c.head = a := by
  have h : c.head ≠ (tick c a true).head := by
    simp [tick]
    omega
  rw [(locality _ b false).2 _ h, (locality c a true).1]

end MathBooks.Discrete.S13_5

/-!
Returning to a changed tape. Begin on a blank tape at zero. Write true, move right, write false and move left. The head returns to zero, where the first true bit still remains. The second write affected only cell one, so equality of head positions does not imply equality of tapes.

Reading note. A transition theorem describes one operation on an arbitrary tape. Termination of a machine requires another argument about the control states and how successive configurations evolve.

### 13.R · Why a fixed memory cannot count unboundedly

Consider a recognizer for words with equally many zeros and ones, regardless of order. Feed it a prefix consisting entirely of zeros. How much does it need to remember? A suffix containing only ones can test the exact number of preceding zeros. We prove that every distinct prefix length requires a distinct state. This gives a lower bound independent of any particular transition table.

Why blocks suffice. The word 10 has equally many zeros and ones even though it places the one first. A recognizer for all equal-count words must also handle the smaller family consisting of zeros followed by ones. That family alone supplies enough tests to distinguish all-zero prefixes of different lengths.
-/

namespace MathBooks.Discrete.S13_R

def zeros (i : Nat) := List.replicate i false
def ones (i : Nat) := List.replicate i true
def EqualCounts (w : List Bool) := w.count false = w.count true
def Recognizes {Q : Type} (s : Q → Bool → Q) (q : Q)
    (P : Q → Prop) := ∀ w, P (w.foldl s q) ↔ EqualCounts w

/-!
Lemma 13.6.1. A family of distinguishing suffixes. A block of i zeros followed by a block of j ones has equal counts exactly when i = j.

Proof. Counts add across concatenation. The zero block contributes i to the count of false and nothing to the count of true. The one block contributes exactly the reverse, with j as its size. The condition reduces to i = j, even when either block is empty.
-/

theorem blocks (i j : Nat) :
    EqualCounts (zeros i ++ ones j) ↔ i = j := by
  simp [EqualCounts, zeros, ones, List.count_append, List.count_replicate]

/-!
Example 13.6.2. A separating word. Show that a suffix of four ones distinguishes prefixes of four and six zeros.

Solution. Four zeros followed by four ones has balanced counts. Six zeros followed by the same four ones leaves two unmatched zeros. Apply both directions of the block theorem to obtain the positive and negative verdicts.
-/

theorem distinction : EqualCounts (zeros 4 ++ ones 4) ∧
    ¬ EqualCounts (zeros 6 ++ ones 4) := by
  rw [blocks, blocks]
  decide

/-!
Exercise 13.6.3. Distinct prefix states. Suppose the recognizer is correct on every word. Prove that equal states after i and j zeros imply i = j.

Hint. Append a suffix matching the shorter zero prefix.

Solution. Append i ones to both prefixes. The first extended word is accepted by the block theorem. Equal intermediate states make both final states equal by the fold law. The second word is therefore accepted too. Correctness translates this back to j = i, which we reverse.
-/

theorem separate {Q : Type} (s : Q → Bool → Q) (q : Q)
    (P : Q → Prop) (h : Recognizes s q P) (i j : Nat)
    (e : (zeros i).foldl s q = (zeros j).foldl s q) : i = j := by
  have a := (h _).mpr ((blocks i i).mpr rfl)
  rw [List.foldl_append, e, ← List.foldl_append] at a
  exact ((blocks j i).mp ((h _).mp a)).symm

/-!
Exercise 13.6.4. An explicit finiteness condition. Call Q finite if every map from Nat to Q identifies two distinct inputs. Under this condition prove that no machine on Q recognizes EqualCounts.

Hint. Apply the collision assumption to the map sending a length to its prefix state.

Solution. Use the assumed collision property on the function sending i to the state after i zeros. It returns distinct numbers i and j with equal prefix states. The previous exercise forces them equal, contradicting their distinctness. This is the pigeonhole formulation of finiteness.
-/

theorem noMachine {Q : Type}
    (finiteQ : ∀ f : Nat → Q, ∃ i j, i ≠ j ∧ f i = f j)
    (s : Q → Bool → Q) (q : Q) (P : Q → Prop) :
    ¬ Recognizes s q P := by
  intro h
  obtain ⟨i, j, ne, e⟩ := finiteQ (fun i => (zeros i).foldl s q)
  exact ne (separate s q P h i j e)

end MathBooks.Discrete.S13_R

/-!
Choosing the suffix last. Take any two distinct lengths i and j of all-zero prefixes. The suffix of i ones makes the first word balanced and the second unbalanced. It is legitimate to choose this suffix after seeing the pair. Extension E.4 supplies the missing collision argument for finitely many numbered states.

Reading note. Each pair of distinct all-zero prefixes here is distinguishable by some suffix. The suffix can depend on the pair of prefixes. Requiring one universal suffix for all pairs would give a much stronger and generally false condition.

## 14. Mathematical toolkit

[Read chapter 14](books/Discrete.pdf#page=152)

Prerequisites. Order, powers and bit strings. Use these tools when they first occur.

These three appendices isolate the order laws behind cancellation, the exact meaning of a binary logarithm, and the connection between loop pseudocode and a recursive program.

Workshop. In Appendix C pause the register between two words. Predict the place value of the first word after the second is read.

Scope. Natural subtraction stops at zero. The register reads most significant bits first, unlike the decoder in §4.2.

### A · Order, arithmetic and assumptions

Real arithmetic often relies on a few explicit laws. For example, adding the same number on both sides preserves strict order, and a strict inequality rules out equality. Natural numbers satisfy those laws too, although subtraction behaves differently. Instead of assuming an entire theory of the real numbers, we first isolate the order properties needed to prove cancellation. Our abstract type X carries a comparison lt, a totality condition and a map f that preserves strict comparisons.

Choosing a tool. Appendix A explains the cancellation used with numerical witnesses. Appendix B converts a search budget into a binary interval, with 13 lying between 8 inclusive and 16 exclusive. Appendix C reads a word from the opposite end to the decoder of Section 4.2.

What cancellation requires. On a two-element set with no strict comparisons, a constant function preserves every strict comparison vacuously. It is still unable to distinguish the two inputs. Comparability of distinct inputs supplies the step that rules this out, and irreflexivity rules out a strict comparison of equal images.
-/

namespace MathBooks.Discrete.SA

variable {X : Type}
def StrictMap (lt : X → X → Prop) (f : X → X) : Prop :=
  ∀ x y, lt x y → lt (f x) (f y)

/-!
Theorem 14.1.1. Cancellation from order. Assume distinct points are comparable in at least one direction, no point is strictly below itself, and f preserves strict comparisons. Then f is injective.

Proof. Suppose f x = f y but x and y differ. Comparison gives either x below y or y below x. Strict preservation gives a strict comparison of the two images. Replacing one by the other contradicts irreflexivity in each case. This proof also applies to a strictly increasing map unrelated to addition.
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
Example 14.1.2. A positive scaling. Show that the function n ↦ 3n + 2 on natural numbers preserves strict order.

Solution. From x < y we have x + 1 ≤ y. Multiply by three and add two to both sides. The gap between the images is at least three, and in particular positive.
-/

theorem scale : StrictMap Nat.lt (fun x => 3*x + 2) := by
  intro x y h
  change x < y at h
  change 3*x + 2 < 3*y + 2
  omega

/-!
Exercise 14.1.3. Cancel an offset. Deduce that x + k = y + k implies x = y for natural numbers.

Hint. View addition of the offset as a strictly increasing map.

Solution. Apply the abstract theorem to the map sending t to t + k. Distinct naturals are comparable, none is below itself, and adding a fixed number preserves strict comparison. The stated equality then gives the desired conclusion.
-/

theorem offset (x y k : Nat) (e : x+k = y+k) : x = y := by
  apply cancel (· < ·) (fun n : Nat => n+k) _ _ _ x y e
  · intros; omega
  · intros; omega
  · intro a b h
    change a+k < b+k
    omega

/-!
Exercise 14.1.4. Subtraction at the boundary. Find distinct natural numbers with equal results after subtracting two.

Hint. Choose two inputs at or below the common subtrahend.

Solution. Choose zero and one. Their differences from two would be negative in the integers. Natural subtraction truncates both results to zero. This supplies a specific failure of injectivity.
-/

theorem truncated :
    ∃ x y : Nat, x ≠ y ∧ x - 2 = y - 2 :=
  ⟨0, 1, by decide, rfl⟩

end MathBooks.Discrete.SA

/-!
Repairing subtraction. For natural x and y both at least two, equality of x − 2 and y − 2 implies x = y by adding two back. Below that threshold, 0 and 1 already give the same result. Strict order preservation fails precisely where truncation flattens the output.

Reading note. An abstract law is a hypothesis passed to a theorem. The concrete instance must supply evidence for it. No assumption about completeness of the real numbers is needed for cancellation.

### B · Powers and integer logarithms

The floor of the logarithm to base two of a positive integer n is the unique exponent k with 2ᵏ ≤ n < 2ᵏ⁺¹. It is the index of the highest occupied binary position when indexing starts at zero. Lean calls this function Nat.log2. The library gives it a value at zero to keep it total. We explicitly require a nonzero argument whenever the mathematical interpretation needs one.

One step across a boundary. The highest occupied position of 1023 is nine because 512 ≤ 1023 < 1024. Adding one carries into position ten. Counting from position zero gives binary lengths ten and eleven. This also explains why a search among cuts 0 through 1023 has 1024 candidates.
-/

namespace MathBooks.Discrete.SB

/-!
Theorem 14.2.1. The unique binary interval. For every positive natural n and every k, the equality n.log2 = k holds exactly when 2ᵏ ≤ n < 2ᵏ⁺¹.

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
Example 14.2.2. A boundary crossing. Compute the integer logarithms of 1,023 and 1,024.

Solution. The first number is in the interval from 512 inclusive to 1,024 exclusive. The next is exactly the left endpoint of the following interval. Thus the results are nine and ten.
-/

theorem crossing : Nat.log2 1023 = 9 ∧ Nat.log2 1024 = 10 :=
  by decide

/-!
Exercise 14.2.3. Doubling. Show that doubling a positive integer increases its floor logarithm by exactly one.

Hint. Shift the bounding powers up by one exponent.

Solution. Double both inequalities of the interval containing n. Their endpoints become the next two powers of two. Use the reverse implication of the interval theorem at 2n to identify its logarithm.
-/

theorem double (n : Nat) (hn : n ≠ 0) :
    (2*n).log2 = n.log2 + 1 := by
  apply (interval _ _ (by omega)).mpr
  have h := (interval n n.log2 hn).mp rfl
  rw [Nat.pow_succ 2 (n.log2+1), Nat.pow_succ 2 n.log2]
  omega

/-!
Exercise 14.2.4. Bit budget. Prove that a positive integer n satisfies n < 2ʷ exactly when its binary length log₂ n + 1 is at most w.

Hint. Compare the bounding exponents using monotonicity of powers.

Solution. The capacity inequality is equivalent to log₂ n < w by the strict comparison rule. For natural numbers that is exactly the successor inequality log₂ n + 1 ≤ w. The statement even handles a zero-bit budget, for which both conditions fail.
-/

theorem fits (n w : Nat) (hn : n ≠ 0) :
    n < 2^w ↔ n.log2 + 1 ≤ w :=
  (Nat.log2_lt hn).symm

end MathBooks.Discrete.SB

/-!
A budget of zero bits. The empty bit string represents zero, so a zero-bit budget accommodates no positive number. With one bit the largest value is one, and with two it is three. In general the first excluded value is two raised to the available width.

Reading note. The largest unsigned value with w bits is 2ʷ − 1. The factor of two separating neighboring powers explains why one more bit doubles the number of representable words.

### C · From pseudocode to recursion

Consider a loop over a list of instructions. Start with a natural register r. For each bit b, double r and add one when b is true. Return r after the final bit. A recursive function implements the instruction stream with a parameter for the current register. Each recursive call consumes one bit. This process reads a binary numeral from its most significant end, reversing the input convention of Section 4.2.

Testing the digit order. A palindrome such as 101 conceals a reversed reading convention. Starting the register at zero and feeding 110 gives successive values 1,3,6. The low-bit-first interpretation of that same list gives three. Choosing unequal end bits makes this difference visible.
-/

namespace MathBooks.Discrete.SC

def run : List Bool → Nat → Nat
  | [], r => r
  | b :: bs, r => run bs (2*r + if b then 1 else 0)

/-!
Lemma 14.3.1. A register invariant. For any word w and register r, execution returns (2^length(w)) · r + run(w, 0).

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
Example 14.3.2. Trace from a nonzero seed. Start at three and feed the word 101. Find the final register.

Solution. The intermediate states are seven after the first one, fourteen after the zero, then twenty-nine. The formula agrees since 8·3 + 5 = 29.
-/

theorem traceSeed : run [true,false,true] 3 = 29 := rfl

/-!
Exercise 14.3.3. Pause and resume. Show that pausing after a prefix and using its register to process the suffix gives the same final result as one unbroken run.

Hint. Induct on the prefix with the starting register arbitrary.

Solution. Induct on the prefix. The empty prefix causes no register update. With a first bit present, both procedures begin with the same update. Apply the induction hypothesis to the remaining prefix at this new register.
-/

theorem resume (u v : List Bool) (r : Nat) :
    run (u ++ v) r = run v (run u r) := by
  induction u generalizing r with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, run, ih]

/-!
Exercise 14.3.4. Compose two numerals. Evaluate the concatenation of two bit strings starting at zero in terms of their separate values.

Hint. Track the multiplier applied to the old register over the suffix.

Solution. First apply the pause law. The second word starts in a register holding the first word’s value. The invariant for the second word shifts that value by the length of the suffix and adds the suffix’s own value.
-/

theorem joinWords (u v : List Bool) :
    run (u ++ v) 0 = 2^v.length * run u 0 + run v 0 := by
  rw [resume, affine v (run u 0)]

end MathBooks.Discrete.SC

/-!
Joining two numerals. The prefix 10 represents two and the suffix 01 represents one. Appending two positions multiplies the prefix value by four, then adds one, giving nine. The initial zero of the suffix matters because it contributes to the shift even though its own digit value is zero.

Reading note. Keeping the register general allows us to reuse the same proof at every loop entry. Compare this with the stack and continuation parameters in the compiler of Chapter 5.

## 15. Further proofs

[Read chapter 15](books/Discrete.pdf#page=157)

Prerequisites. Induction, finite counting, powers and the machines of Chapter 13.

We revisit primes, the binomial theorem and Fibonacci identities. Two final proofs connect earlier chapters by verifying a binary input conversion and bounding the length of a word that a finite machine misclassifies.

Workshop. In §E.6 find the two colliding prefix lengths. Compare the lengths after appending the same suffix and check the strict bound.

Scope. The finite-state error bound allows the misclassified word to depend on the machine. An initial state requires n positive.

### E.1 · A prime beyond every bound

Could a list contain every prime? Euclid’s idea is to construct a number that leaves remainder one when divided by any prime on the proposed list. First we need a prime divisor of that new number. We use the definition from Section 4.3 with divisors ranging over all naturals. This gives the same test because a divisor of a positive number cannot exceed it. The factorial N! multiplies the positive integers through N, with 0! = 1.

Why a collision is forced. If five inputs had distinct outputs in four boxes, each box would hold at most one input. The total could then be at most four. Extension E.4 gives a proof that also identifies the bounded range in which two matching indices must occur.

Two prime tests agree. For a candidate p ≥ 2, every natural divisor d of p satisfies d ≤ p because p is positive. Thus d determines a valid index in Fin (p + 1). Conversely, every index in that type supplies a natural divisor candidate. Both tests reject p below two.
-/

namespace MathBooks.Discrete.SE_1

def PrimeN (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

/-!
Lemma 15.1.1. Existence of a prime divisor. Every natural number n ≥ 2 has a prime divisor.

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
Example 15.1.2. A composite surprise. Factor 6! + 1 into two factors larger than six.

Solution. The factorial equals 720. Adding one yields 721, and division by seven gives 103 with remainder zero. Both factors exceed six. The construction can succeed even when the new number is composite.
-/

theorem exampleSix :
    fac 6 + 1 = 7 * 103 ∧ 6 < 7 ∧ 6 < 103 := by decide

/-!
Exercise 15.1.3. One common multiple. Show simultaneously that N! is positive and every positive d ≤ N divides N!.

Hint. For the new factorial factor, separate equality with the new index from the smaller cases.

Solution. At zero the factorial is one and no d qualifies. Multiplying by the next positive integer preserves positivity. That new factor divides the product directly. For any smaller d, compose divisibility of the old factorial with divisibility of the new product.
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
Exercise 15.1.4. Infinitely many primes. For every natural bound N, prove there exists a prime p > N.

Hint. Look for a prime divisor of the factorial plus one.

Solution. Positivity gives N! + 1 ≥ 2, so choose a prime divisor p of this number. If p ≤ N, it also divides N!. It then divides their difference, one. That forces p = 1, contradicting primality. The prime exceeds the proposed bound, whatever its value.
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
Theorem 15.1.5. Testing divisors up to the candidate. A natural number passes the bounded test of Section 4.3 exactly when it satisfies the unrestricted prime definition in this section.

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

end MathBooks.Discrete.SE_1

/-!
Beyond the smallest bound. At N = 0 the construction gives 0! + 1 = 2, already a prime above the bound. For any N, a prime dividing both N! + 1 and N! would divide their difference one. The factorial covers every possible smaller positive candidate, excluding them all.

Reading note. Any finite list of natural numbers has an upper bound. Applying the final theorem to that bound gives a prime absent from the list. The argument includes the empty list by taking bound zero.

### E.2 · The binomial theorem in two variables

In the product of n copies of (x + y), choosing x from i factors contributes x^i y^(n−i) with coefficient C(n,i). To prove this directly from Pascal’s recurrence in Section 6.4, introduce a second index k. Our polynomial H(n,k) adds C(n,i) x^i y^(k−i) for i from zero through k. Increasing k multiplies every old term by y and appends the term C(n,k+1) x^(k+1). The desired sum lies on the diagonal k = n.

What the second index counts. In H(n,k) the term at index i has coefficient C(n,i), exponent i on x and exponent k − i on y. The sum runs from zero through k. Increasing k multiplies every existing term by y and adds the new last term, exactly the recursion defining poly.
-/

namespace MathBooks.Discrete.SE_2

def c : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => c n k + c n (k+1)
def poly (x y n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => y * poly x y n k + c n (k+1) * x^(k+1)

/-!
Lemma 15.2.1. The weighted Pascal identity. For natural x, y, n and k, prove H(n+1,k+1) = x H(n,k) + H(n,k+1).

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
Example 15.2.2. A three-factor expansion. Evaluate H(3,3) at x = 2 and y = 5 using its four terms.

Solution. The coefficients are 1, 3, 3 and 1. In increasing order of the exponent of x, the contributions are 125, 150, 60 and 8. They sum to 343, which equals seven cubed.
-/

theorem cube : poly 2 5 3 3 = 125 + 150 + 60 + 8 ∧
    poly 2 5 3 3 = 7^3 := by decide

/-!
Exercise 15.2.3. Extending a complete row. Prove H(n,n+1) = y H(n,n) for all x, y and n.

Hint. Evaluate the coefficient just beyond the last nonzero entry.

Solution. The recursive rule introduces a final term involving C(n,n+1). Every coefficient beyond its row vanishes. In row zero this is immediate. Pascal’s rule expresses any later out-of-range entry as a sum of two out-of-range entries of the preceding row. This leaves only the multiplication by y.
-/

theorem extend (x y n : Nat) :
    poly x y n (n+1) = y * poly x y n n := by
  have outside (m k : Nat) (h : m < k) : c m k = 0 := by
    induction m generalizing k with
    | zero => cases k <;> first | omega | rfl
    | succ m ih =>
      cases k with
      | zero => omega
      | succ k => rw [c, ih k (by omega), ih (k+1) (by omega)]
  rw [poly, outside n (n+1) (by omega), Nat.zero_mul, Nat.add_zero]

/-!
Exercise 15.2.4. The full expansion. Prove H(n,n) = (x + y)^n for all natural x, y and n.

Hint. Relate successive full rows before invoking the power recursion.

Solution. At n = 0 the sum has just one term, equal to one. In the step use the weighted Pascal identity at k = n. Replace H(n,n+1) by y H(n,n). The two terms factor as (x + y) H(n,n). Substitute the induction hypothesis to obtain the next power.
-/

theorem binomial (x y n : Nat) :
    poly x y n n = (x+y)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shift, extend, ih, ← Nat.add_mul, Nat.pow_succ, Nat.mul_comm]

end MathBooks.Discrete.SE_2

/-!
Reading the diagonal. Set k = n in the weighted Pascal identity. The extended row contributes y times H(n,n), and the other term contributes x times H(n,n). Thus each diagonal step multiplies by x + y. With x and y both one, every step doubles the row total.

Reading note. Setting x = y = 1 recovers the row sum of Section 6.4. The recurrence also handles zero inputs and the empty product, with the convention that a zeroth power equals one.

### E.3 · Fibonacci addition and square sums

Write F(0) = 0, F(1) = 1 and F(n+2) = F(n+1) + F(n). Starting at F(1) gives the strip counts from Section 8.1. Splitting a strip of length n + m suggests an addition law. A tiling either respects the split or has a domino crossing it. The first case gives F(n+1) F(m+1) choices. The second leaves one less cell on each side and gives F(n) F(m) choices, zero when either side is empty.

The shift in Fibonacci indices. The empty strip has one tiling and the one-cell strip also has one. These match F(1) and F(2). If the counts for two consecutive lengths agree with the shifted Fibonacci values, adding them proves agreement at the next length. Hence length n has F(n + 1) tilings.
-/

namespace MathBooks.Discrete.SE_3

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n
def squares : Nat → Nat
  | 0 => 0
  | n+1 => squares n + fib (n+1)^2

/-!
Lemma 15.3.1. The Fibonacci addition formula. Prove F(n+m+1) = F(n+1) F(m+1) + F(n) F(m) for all natural n and m.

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
Example 15.3.2. A split after three cells. Count the tilings of a strip of length seven using a split into lengths three and four.

Solution. The two independent strips give 3·5 = 15 tilings. A crossing domino leaves lengths two and three, giving another 2·3 = 6. Hence F(8) equals 21. The addition formula checks the split and computation checks the total.
-/

theorem splitSeven : fib 8 = 21 := by
  rw [show 8 = 3+4+1 by decide, addition]
  decide

/-!
Exercise 15.3.3. Odd-index doubling. Express F(2n+1) as the sum of two consecutive Fibonacci squares.

Hint. Use the same index on both sides of the addition formula.

Solution. Split evenly by setting m = n in the addition law. Both products become squares. Reorder the resulting sum to place the smaller index first. This also handles n = 0 because the term F(0)² vanishes.
-/

theorem oddDouble (n : Nat) :
    fib (2*n+1) = fib n^2 + fib (n+1)^2 := by
  rw [show 2*n = n+n by omega, addition, Nat.pow_two, Nat.pow_two]
  exact Nat.add_comm _ _

/-!
Exercise 15.3.4. A rectangle of squares. Prove that the sum of F(i)² for i from one through n equals F(n) F(n+1).

Hint. Compare the product at neighboring indices by the Fibonacci recurrence.

Solution. At zero the empty sum is zero. Assume the rectangle at stage n has sides F(n) and F(n+1). Appending a square of side F(n+1) increases the shorter side to F(n) + F(n+1), which is F(n+2). Thus its area becomes F(n+1) F(n+2).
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
Theorem 15.3.5. Shifting the Fibonacci index. The number of tilings of a strip of length n in §8.1 equals the Fibonacci number F(n+1) of §E.3 for every natural n.

Proof. The empty strip counts once, as does a single square. These are F(1) and F(2). The recurrence for a strip of length n + 2 now gives F(n + 2) + F(n + 1), which is F(n + 3).
-/

theorem fibonacciCount : ∀ n : Nat, MathBooks.Discrete.S8_1.count n = fib (n+1)
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [MathBooks.Discrete.S8_1.count, fibonacciCount (n+1), fibonacciCount n]
    rfl

end MathBooks.Discrete.SE_3

/-!
Making the next rectangle. The squares with sides 1,1,2 fill a rectangle of sides two and three. Attach a square of side three along the three-unit edge. The new rectangle has sides three and five, so the area rises from six to fifteen, exactly the added nine.

Reading note. The addition law and the rectangle formula use different induction patterns. Adding indices needs two previous values. The rectangle argument stores the required pair in its single induction hypothesis.

### E.4 · Pigeonholes for finite state spaces

Section 13.R used the hypothesis that every sequence of states repeats. We now prove it for Fin n, the type of naturals strictly smaller than n. In fact the first n + 1 states already contain a collision. Remove the first state and its label a, then close the gap in the numbering. Labels below a stay put while labels above a decrease by one. This reduces both the number of inputs and the number of available labels.

Why the deleted label matters. Delete label two from the list 0,1,2,3,4. The surviving labels 0,1,3,4 compress to 0,1,2,3. If two had been retained, it would compress to one and collide with the unchanged one. Injectivity therefore needs the exclusion on both inputs.
-/

namespace MathBooks.Discrete.SE_4

def closeGap (a x : Nat) : Nat := if x < a then x else x-1

/-!
Lemma 15.4.1. Deleting a label without losing information. For a, x and y below n + 1 with x ≠ a and y ≠ a, show that the compressed label of x is below n and that equal compressed labels imply x = y.

Proof. For x < a, the label is unchanged and is strictly below a ≤ n. For x > a, subtracting one leaves a value between a and n − 1. Thus the two ranges do not overlap. On either same-side branch, cancel the common shift to recover equality. The excluded label matters even at a = 0, where natural subtraction truncates.
-/

theorem compress (n a x y : Nat) (ha : a < n+1)
    (hx : x < n+1) (hy : y < n+1) (nx : x ≠ a) (ny : y ≠ a) :
    closeGap a x < n ∧ (closeGap a x = closeGap a y → x = y) := by
  unfold closeGap
  split <;> split <;> omega

/-!
Example 15.4.2. Skipping the middle label. Delete label 2 from the five labels 0 through 4. Compute the surviving labels in order.

Solution. The original labels 0 and 1 stay put. Labels 3 and 4 move down to 2 and 3. The four outputs remain distinct and exhaust the new range.
-/

theorem relabel :
    [0,1,3,4].map (closeGap 2) = [0,1,2,3] := rfl

/-!
Exercise 15.4.3. Finite pigeonhole principle. Let f assign labels below n to the indices 0 through n. Prove that some i < j ≤ n have the same label.

Hint. If no later label equals the first, delete that first label and compress the others.

Solution. At n = 0 the hypothesis demands f(0) < 0, which is impossible. In the step, if a later label repeats f(0) we are done. Otherwise delete f(0) and compress the labels on the remaining indices. Induction finds a repeated compressed label. By injectivity away from the deleted value, the original labels also agree. Add one to both indices to undo the shift.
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
Exercise 15.4.4. The missing finiteness hypothesis. Prove that every function f from Nat to Fin n takes equal values at two distinct indices.

Hint. Apply the bounded-label statement to the numerical values of the finite indices.

Solution. Use the preceding theorem on the natural values of the labels. Each bound comes from the Fin type itself. The strict inequality gives distinct indices. Equality of their underlying naturals implies equality in Fin n, which is precisely the collision required by Section 13.R.
-/

theorem collision (n : Nat) :
    ∀ f : Nat → Fin n, ∃ i j, i ≠ j ∧ f i = f j := by
  intro f
  obtain ⟨i, j, lt, _, eq⟩ :=
    finite n (fun i => (f i).val) (fun i _ => (f i).isLt)
  exact ⟨i, j, Nat.ne_of_lt lt, Fin.ext eq⟩

end MathBooks.Discrete.SE_4

/-!
A collision after compression. Take the four labels 2,0,1,0 in three boxes. The first label never repeats. Delete it and compress to the two available labels 0 and 1. The tail repeats zero at its positions zero and two, which correspond to original positions one and three.

Reading note. For n = 0 no function from Nat to Fin 0 exists. The universal statement still holds. For n positive the proof locates a collision without ever examining positions beyond n.

### E.5 · Three readings of one binary word

In Section 4.2 a decoder starts at the least significant bit. The power algorithm in Section 5.4 uses that bit to decide whether to multiply the squared tail result by the base. Appendix C instead updates a register from the most significant end. They agree once the input order is right. Here we import all three definitions and prove their equivalence. The short prefixes S4\_2, S5\_4 and SC identify the sections inside the Discrete namespace.

Putting the modules together. In the live manuscript, S4\_2 names the low-bit decoder, S5\_4 the power algorithm and SC the register loop. Reading 110 from the high end gives six. Reversing it to 011 before the low-bit decoder gives the same six, since the nonzero weights are two and four.
-/

namespace MathBooks.Discrete.SE_5

open MathBooks.Discrete

/-!
Theorem 15.5.1. Reversing the input. For every bit list w, running the register on the reversed list from zero yields the low-bit-first value of w.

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
Example 15.5.2. Choosing a direction. For the list 110, compute the result of reading it directly into the register and the result of decoding it low bit first.

Solution. The register visits one, three and six. The low-bit-first interpretation assigns weights one and two to the two nonzero bits, so it returns three. This example catches a missing reversal that a symmetric word would hide.
-/

theorem orderMatters :
    SC.run [true,true,false] 0 = 6 ∧
    S4_2.value [true,true,false] = 3 := ⟨rfl, rfl⟩

/-!
Exercise 15.5.3. Two low-bit decoders. Prove that the exponent decoder in Section 5.4 equals the numerical decoder in Section 4.2 for every input.

Hint. Follow the two decoders through one head bit and a common tail.

Solution. Induct on the shared list. For a false head both recurrences double the tail value. For a true head, one adds one on the left and the other on the right. The induction hypothesis identifies the tail values and commutativity identifies the answers.
-/

theorem sameBits (w : List Bool) : S5_4.decode w = S4_2.value w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [S5_4.decode, S4_2.value, S4_2.bit, ih, Nat.add_comm]

/-!
Exercise 15.5.4. A verified input adapter. For an exponent supplied most significant bit first, prove that reversing the word before calling power computes x raised to the register value.

Hint. Reverse twice when passing from the register to the exponent.

Solution. Apply the specification of repeated squaring. Translate decode to value using the preceding exercise, and replace value by the register on the reverse of the reversed word. Reversal twice is the identity. The proof covers x = 0 and an empty exponent.
-/

theorem adapter (x : Nat) (w : List Bool) :
    S5_4.power x w.reverse = x ^ SC.run w 0 := by
  rw [S5_4.powerSpec, sameBits, ← reverseValue, List.reverse_reverse]

end MathBooks.Discrete.SE_5

/-!
An adapter test. Supply 110 most significant bit first and choose base two. The register reads six, so the expected power is 64. Reversing the list before calling the low-bit-first algorithm gives this result. Omitting the reversal would give exponent three and output eight.

Reading note. A convention about data order belongs in a theorem when two components meet. The adapter proof uses only their interfaces and the relationship between the two representations.

### E.6 · Every finite recognizer fails on some short input

Combine the prefix argument from Section 13.R with the finite pigeonhole principle of E.4. A machine with n states cannot recognize the language of equally many zeros and ones. We can even bound the length of an input on which it must fail. Model the states as Fin n and the transition as a function taking a state and a bit. The acceptance test P can be any predicate on the states.

A two-state collision. A toggle machine leaves its state unchanged on a zero. The prefixes of lengths zero and one therefore collide immediately. A different two-state machine might separate those prefixes, but among lengths zero, one and two some pair must still reach a common state.

The smallest unavoidable error. A one-state machine must either accept both the empty word and 0 or reject both. Only the empty word has equal counts. Thus an error occurs at length zero or one, strictly below two. For n states, the two candidate lengths are 2i and j + i with i < j ≤ n.
-/

namespace MathBooks.Discrete.SE_6

open MathBooks.Discrete.S13_R
variable {n : Nat}

/-!
Theorem 15.6.1. A repeated prefix state. From any initial state q, there are i < j ≤ n such that the machine reaches the same state on i zeros and on j zeros.

Proof. Consider the n + 1 zero prefixes of lengths zero through n. Read the underlying natural index of each resulting state. Every index is below n. Apply the finite pigeonhole theorem to find a repeated index, and lift its equality to equality of states.
-/

theorem repeatState (s : Fin n → Bool → Fin n) (q : Fin n) :
    ∃ i j, i < j ∧ j ≤ n ∧
      (zeros i).foldl s q = (zeros j).foldl s q := by
  obtain ⟨i, j, h, k, e⟩ := MathBooks.Discrete.SE_4.finite n
    (fun i => ((zeros i).foldl s q).val) (fun i _ => Fin.isLt _)
  exact ⟨i, j, h, k, Fin.ext e⟩

/-!
Example 15.6.2. One state. Give the two different length prefixes for a one-state machine.

Solution. The only possible pair is zero and one. The state reached on either prefix has index zero. Equality of those indices proves equality of states independently of the transition.
-/

theorem singleton (s : Fin 1 → Bool → Fin 1) (q : Fin 1) :
    (zeros 0).foldl s q = (zeros 1).foldl s q := by
  apply Fin.ext
  omega

/-!
Exercise 15.6.3. No exact recognizer. Prove the impossibility of exact recognition on Fin n without taking the collision property as an additional hypothesis.

Hint. Use the bounded collision theorem on the states reached after zero prefixes.

Solution. Supply the collision theorem of E.4 as the finiteness argument of Section 13.R. This instantiates the result for every n. At n = 0 no starting state can be given. For every positive n the result rules out all transitions and accepting sets.
-/

theorem impossible (s : Fin n → Bool → Fin n) (q : Fin n)
    (P : Fin n → Prop) : ¬ Recognizes s q P :=
  noMachine (MathBooks.Discrete.SE_4.collision n) s q P

/-!
Exercise 15.6.4. A length bound on a mistake. For every such machine and accepting set, show that some word of length strictly less than 2n is misclassified.

Hint. Choose a common suffix and compare the two resulting lengths with twice the state count.

Solution. Choose i and j from the prefix lemma. Append i ones to each prefix. Both words finish at the same state, yet only the first has equal counts. If that state is accepting, take the second word. Otherwise take the first. Their lengths are j + i and 2i. Both are below 2n since i < j ≤ n.
-/

theorem shortError (s : Fin n → Bool → Fin n) (q : Fin n)
    (P : Fin n → Prop) : ∃ w : List Bool,
    w.length < 2*n ∧ ¬ (P (w.foldl s q) ↔ EqualCounts w) := by
  obtain ⟨i, j, lt, le, e⟩ := repeatState s q
  by_cases a : P ((zeros i ++ ones i).foldl s q)
  · refine ⟨zeros j ++ ones i, ?_, ?_⟩
    · simp [zeros, ones]; omega
    · intro h
      rw [List.foldl_append, e, ← List.foldl_append] at a
      exact (Nat.ne_of_lt lt) ((blocks j i).mp (h.mp a)).symm
  · refine ⟨zeros i ++ ones i, ?_, ?_⟩
    · simp [zeros, ones]; omega
    · exact fun h => a (h.mpr ((blocks i i).mpr rfl))

end MathBooks.Discrete.SE_6

/-!
The smallest unavoidable error. A one-state machine must either accept both the empty word and 0 or reject both. Only the empty word has equal counts. Thus an error occurs at length zero or one, strictly below two. For n states, the two candidate lengths are 2i and j + i with i < j ≤ n.

Following a proof method. Extensionality appears first when two sets agree on every element in Section 2.1. It returns when two Boolean functions agree on four rows in Section 12.1. In each proof the problem changes from equality of objects to equality of their values at an arbitrary input.

Following a construction. A left inverse first recovers inputs in Section 2.3. The same idea explains reversible encoding in Section 4.6 and signal reconstruction in Section 13.2. In the last example the initial bit must stay fixed for the decoder to undo the encoder.

Reading the evidence. Each of the 94 lessons pairs a main result and a worked example with two solved exercises. Additional lemmas link some of these results. The proof index gives the exact declaration to inspect. For example, the planar count argument begins with explicit arithmetic hypotheses about the drawing.

Reading note. The bound is uniform over the machine, but the offending word may depend on its transitions and acceptance rule. The order of these quantifiers connects the last proof to Section 1.5.
-/
