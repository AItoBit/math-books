import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Reverse Mathematics

A machine reads one bit at a time. Every possible input eventually makes its lamp flash. Can an engineer put a single deadline on the first flash, before seeing any of the input?

There is a trap in this question. The flash may be brief. It might occur only at the first step on some inputs and only at the third step on others. A deadline must record what has happened so far. Looking at the lamp when the clock runs out can lose the evidence.

We shall translate the deadline problem into a question about paths in a binary tree. Then we shall reverse the translation. Finally we shall prove the path principle from stronger resources and identify exactly where those resources enter. This order matters. A proof that quietly used the stronger argument at the outset would obscure what the two problems have in common.

## Guide to the working edition

This is volume F20 of the AItoBit research series. The original six chapters begin with Cantor space and ask how a single bound can replace a family of local witnesses. Chapters 7 to 16 ask which sets must be available to carry out the constructions. A final problem seminar brings the two readings together.

The intended reader knows basic proof theory and topology at the level of F13 and G1. For the first part, induction and elementary logic will suffice. The second part assumes familiarity with formal theories, the soundness of first-order logic, elementary computability and rational limits. We recall how to read a number code, an oracle computation and a set parameter where they enter the proofs.

For a first pass, read Chapters 1 to 3, then 6 to 9. Try to reconstruct the tree in Chapter 9 without looking at the definition. If your switches disagree at a node with no infinite extension, inspect the tie rule. For a seminar on analysis, follow Chapters 5, 7 and 11 to 13. For a computability seminar, compare Chapters 4, 9, 14 and 15. Chapter 10 can be read directly after Chapter 9. Chapter 16 uses the model distinction in Chapter 15.

## How to check a proof

Keep two columns of notes. In the first write the mathematical object being constructed. In the second record the operation licensing its existence. A finite search through a coded rectangle, a choice among infinitely many future outcomes and the formation of the set of all positive rows can look much alike in prose. Their justifications differ.

In each exercise cover the hint and solution first. In the illustrated editions the difficulty markers run from one for a definition check to five for a synthesis problem. Find the witness before writing the proof. Then compare the quantifier order in your answer with the formal statement. In particular, “for every input there is a stage” and “there is a stage for every input” make different demands.

## Reading the formal text

The source is a Lean 4 module with Verso documentation. An arrow between propositions expresses implication. The symbol ↔ gives a pair of implications. In a conjunction, the projections numbered one and two recover its two components. A term in angle brackets supplies components of a conjunction or a witness and its evidence. The tactic omega handles elementary linear arithmetic on natural numbers. The word noncomputable marks definitions for which the construction supplies no executable program.

The code works in Lean with its standard library. Its proofs range from complete reductions for stream predicates to narrower lemmas about particular steps in the metamathematics. The English proofs over weak systems include coding and comprehension analyses. We have not mechanized a formal proof calculus for those systems. In particular, a Lean equivalence between two propositions must not be mistaken for a derivability equivalence over RCA₀. The final guide identifies the limits of this edition.

## Notation

Natural numbers start at zero. The letters i and j usually denote positions, s and t denote stages, and n or N denotes a depth or a bound. A bit is either zero or one. The notation x(i) evaluates a stream. A pair of inputs to a predicate such as T(n,x) is written without parentheses in the Lean text. We use ∀ for every, ∃ for some, ¬ for negation, ∧ for conjunction, ∨ for disjunction and ⊢ for formal derivability.
-/

namespace F20

/-!
## 1. Information at a finite stage

### The space of inputs

A bit is either 0 or 1. In the formal text these are false and true. An input, or stream, is a function from the natural numbers to the bits. The space of all streams is called Cantor space. Positions begin at zero, so the first n bits occupy precisely the positions i with i < n.

Two streams agree to depth n when they have the same first n bits. The cylinder of depth n about x consists of every stream agreeing with x to that depth. At depth zero the cylinder is the entire space. At depth two there are four cylinders, determined by the words 00, 01, 10 and 11.

A finite word can be represented by a depth and any stream extending it. For instance, 01000… and 01111… represent the same word at depth two. We need a safeguard so that a statement about a word cannot depend on the particular extension used.

### A test that respects the clock

A test assigns a truth value B(n,x) to a stage n and a stream x. Call the test local when agreement to depth n makes B(n,x) and B(n,y) equivalent. This permits the test to distinguish 00 from 01 at stage two, but forbids that distinction at stage one.

Lemma 1.1. Agreement to a given depth implies agreement to every smaller depth. It is also symmetric.

Proof. If i is less than m and m is at most n, then i is less than n. Use the original equality at that position. Reading each equality in the opposite direction proves symmetry.
-/

abbrev Stream := Nat → Bool
abbrev Test := Nat → Stream → Prop

def Agree (n : Nat) (x y : Stream) : Prop :=
  ∀ i, i < n → x i = y i

def Local (B : Test) : Prop :=
  ∀ n x y, Agree n x y → (B n x ↔ B n y)

theorem shorten {m n : Nat} {x y : Stream}
    (a : Agree n x y) (h : m ≤ n) : Agree m x y :=
  fun i hi => a i (Nat.lt_of_lt_of_le hi h)

theorem turn {n : Nat} {x y : Stream} (a : Agree n x y) :
    Agree n y x :=
  fun i hi => (a i hi).symm

/-!
### A laboratory with two clocks

Say that an input has been hit by stage N if some stage n at most N satisfies the test. A bar is a test that hits every stream eventually. A uniform bound N hits every stream by stage N. Compare the quantifiers. In the definition of a bar, the stream comes first and the hitting time can depend on it. For a uniform bound, a single deadline must work against any stream.

Exercise 1.2. A lamp flashes at stage one if the first bit is 0. If the first bit is 1, it flashes at stage three instead. Prove locality and determine every possible uniform deadline.

Hint. To exclude a proposed deadline, a single input suffices. To establish a deadline, split the entire space by the first bit.

Solution. Stage zero never flashes. At a positive stage, streams agreeing to that depth have identical first bits. Thus the test is local. The constant stream of ones can flash only at three, forcing the deadline to be at least three. Conversely each input falls into one of the two stated cases and flashes by three. This proves that the possible deadlines are precisely the integers N with N ≥ 3.
-/

def Hit (B : Test) (N : Nat) (x : Stream) : Prop :=
  ∃ n, n ≤ N ∧ B n x

def Bar (B : Test) : Prop := ∀ x, ∃ n, B n x

def Bounds (B : Test) (N : Nat) : Prop := ∀ x, Hit B N x

def lamp : Test := fun n x =>
  (n = 1 ∧ x 0 = false) ∨ (n = 3 ∧ x 0 = true)

theorem lamp_local : Local lamp := by
  intro n x y a
  cases n with
  | zero => simp [lamp]
  | succ n => simp only [lamp, a 0 (Nat.succ_pos n)]

theorem lamp_deadlines (N : Nat) : Bounds lamp N ↔ 3 ≤ N := by
  constructor
  · intro h
    obtain ⟨n, hn, e⟩ := h (fun _ => true)
    rcases e with ⟨_, h0⟩ | ⟨rfl, _⟩
    · contradiction
    · exact hn
  · intro h x
    cases e : x 0 with
    | false => exact ⟨1, Nat.le_trans (by decide : 1 ≤ 3) h, .inl ⟨rfl, e⟩⟩
    | true => exact ⟨3, h, .inr ⟨rfl, e⟩⟩

/-!
Exercise 1.3. Is there a single stage when the lamp flashes on every input?

Hint. Compare the two constant streams at the proposed common time.

Solution. A constant zero input would force that stage to equal one. A constant one input would force it to equal three. The contradiction explains the difference between a simultaneous flash and a common deadline. We will need the distinction when we build a tree.
-/

theorem no_simultaneous_flash : ¬ ∃ n, ∀ x, lamp n x := by
  rintro ⟨n, h⟩
  have a := h (fun _ => false)
  have b := h (fun _ => true)
  simp [lamp] at a b
  omega

/-!
## 2. From a deadline to a path

### A tree of unfinished business

A binary tree is a local test T with a further condition. If a word belongs to T, then every shorter initial part of the word belongs as well. Write T(n,x) for membership of the word consisting of the first n bits of x. A tree is infinite here if every depth has at least one word. This agrees with ordinary infinitude because each level has only finitely many words. A path is a stream whose initial words all belong to T.

Here are the two principles that we will compare. Weak König’s lemma says that every infinite binary tree has a path. The uniform bar principle says that every local bar has a uniform bound. Each starts with data varying with a parameter. The path must work at all depths. The deadline must work for all streams.

For the moment we take neither principle for granted. The definitions of WKL and UniformBars below merely name propositions.
-/

structure Tree (T : Test) : Prop where
  respects : Local T
  down : ∀ {m n x}, m ≤ n → T n x → T m x

def EveryLevel (T : Test) : Prop := ∀ n, ∃ x, T n x
def Path (T : Test) (x : Stream) : Prop := ∀ n, T n x

def WKL : Prop := ∀ T, Tree T → EveryLevel T → ∃ x, Path T x

def UniformBars : Prop := ∀ B, Local B → Bar B → ∃ N, Bounds B N

/-!
### The first construction

Given a test B, retain a word of length n precisely when the lamp has never flashed along it, including at stages zero and n. Call the resulting predicate Avoid. Simply retaining words for which B fails right now could bring a previously discarded branch back into the tree. The two-clock lamp supplies an example at stages one and two.

Lemma 2.1. Avoid is a binary tree whenever B is local.

Proof. Suppose x and y agree to depth n. For any possible witness i ≤ n they agree to depth i by Lemma 1.1. A hit on one stream at i transfers to the other at exactly i. Consequently having no hit is independent of the extension. For closure, a hit by an earlier deadline would also be a hit by any later deadline. Thus survival at a later deadline implies survival at every earlier one.
-/

def Avoid (B : Test) : Test := fun n x => ¬ Hit B n x

theorem hit_transfer {B : Test} (loc : Local B)
    {n : Nat} {x y : Stream} (a : Agree n x y) :
    Hit B n x → Hit B n y := by
  rintro ⟨i, hi, hb⟩
  exact ⟨i, hi, (loc i x y (shorten a hi)).mp hb⟩

theorem avoidance_tree {B : Test} (loc : Local B) : Tree (Avoid B) := by
  constructor
  · intro n x y a
    exact ⟨fun hx hy => hx (hit_transfer loc (turn a) hy),
           fun hy hx => hy (hit_transfer loc a hx)⟩
  · intro m n x le survives
    rintro ⟨i, hi, hb⟩
    exact survives ⟨i, Nat.le_trans hi le, hb⟩

/-!
Theorem 2.2. Weak König’s lemma implies the uniform bar principle.

Proof. Let B be a local bar. Suppose no deadline works. For each N there must be some stream without a hit by N. Otherwise N would work. Thus the avoidance tree has a word at every level. Weak König’s lemma gives a path x through it. Because B is a bar, some stage i hits x. Yet the word on the path at depth i has survived through that very stage. This contradiction supplies the desired existence of a bound.

Notice exactly where the path principle entered. For every N we had a possibly different witness x. The path principle allows us to replace those unrelated finite escapes by one stream that escapes forever.
-/

theorem uniform_of_wkl (w : WKL) : UniformBars := by
  intro B loc bar
  apply Classical.byContradiction
  intro fail
  have levels : EveryLevel (Avoid B) := by
    intro n
    have h : ¬ ∀ x, Hit B n x := fun ok => fail ⟨n, ok⟩
    exact Classical.not_forall.mp h
  obtain ⟨x, path⟩ := w _ (avoidance_tree loc) levels
  obtain ⟨i, hi⟩ := bar x
  exact path i ⟨i, Nat.le_refl i, hi⟩

/-!
### The reverse construction

Theorem 2.3. The uniform bar principle implies weak König’s lemma.

Proof. Take an infinite tree T and suppose that it has no path. Every stream must leave the tree at some depth. Let the lamp flash when the current word is outside T. Membership is local, so the lamp is local. The assumption of no path says exactly that it is a bar, by classical negation of a universal statement.

Obtain a uniform deadline N. There is a word in T of length N. Choose a stream extending that word. The deadline provides a depth i ≤ N where this stream is outside T. Downward closure puts the same initial word inside T. This is impossible.

The two proofs establish an equivalence in Lean’s classical mathematics. A proof over a specified weak axiom system also has to justify the existence of coded objects used by each translation. Chapter 6 will revisit that issue.
-/

theorem wkl_of_uniform (u : UniformBars) : WKL := by
  intro T tree levels
  apply Classical.byContradiction
  intro none
  let B : Test := fun n x => ¬ T n x
  have loc : Local B := fun n x y a => not_congr (tree.respects n x y a)
  have bar : Bar B := by
    intro x
    have h : ¬ ∀ n, T n x := fun p => none ⟨x, p⟩
    exact Classical.not_forall.mp h
  obtain ⟨N, hN⟩ := u B loc bar
  obtain ⟨x, hx⟩ := levels N
  obtain ⟨i, le, outside⟩ := hN x
  exact outside (tree.down le hx)

theorem path_deadline_equivalence : WKL ↔ UniformBars :=
  ⟨uniform_of_wkl, wkl_of_uniform⟩

/-!
## 3. How much input may a test inspect?

### A promise with a hidden cost

The locality condition in Chapter 1 synchronizes time with the number of bits available. Suppose we allow a different clock. At stage i a test may inspect the first d(i) bits, for some specified function d. No monotonicity condition on d is imposed. Will the deadline argument survive?

Before choosing a clock, consider what happens if an inspection can reach arbitrarily far into the future.

Exercise 3.1. Declare a flash at stage n if the entire stream is zero or if bit n equals one. Show that every stream sees a flash, yet no uniform deadline works. Identify a failure of locality.

Hint. Hide the first one just beyond the candidate bound.

Solution. If all bits are zero, stage zero already works. Otherwise some bit is one, and its position supplies a hitting time. Against a proposed deadline N, take the stream whose only one is at position N + 1. The first clause fails on this stream and no bit up to and including N is one. Finally compare the all-zero stream with the stream whose only one is at position one. At depth zero they agree vacuously, yet only the former passes the test at stage zero. The catch is the cost of asserting that a stream stays zero forever.
-/

def foresight : Test := fun n x => (∀ i, x i = false) ∨ x n = true

def spike (k : Nat) : Stream := fun i => decide (i = k)

theorem foresight_bar : Bar foresight := by
  intro x
  by_cases h : ∀ i, x i = false
  · exact ⟨0, .inl h⟩
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    refine ⟨i, .inr ?_⟩
    cases e : x i with
    | false => exact (hi e).elim
    | true => rfl

theorem spike_escapes (N : Nat) : ¬ Hit foresight N (spike (N + 1)) := by
  rintro ⟨i, hi, allZero | now⟩
  · have h := allZero (N + 1)
    simp [spike] at h
  · simp [spike] at now
    omega

theorem foresight_unbounded : ¬ ∃ N, Bounds foresight N := by
  rintro ⟨N, h⟩
  exact spike_escapes N (h _)

theorem foresight_nonlocal : ¬ Local foresight := by
  intro loc
  have a : Agree 0 (fun _ => false) (spike 1) :=
    fun i hi => (Nat.not_lt_zero i hi).elim
  have h := (loc 0 _ _ a).mp (.inl (fun _ => rfl))
  exact spike_escapes 0 ⟨0, Nat.le_refl 0, h⟩

/-!
### A finite subcover

A family P of tests has a schedule d if the outcome of test i is determined by the first d(i) bits. Think of P(i,x) as saying that x belongs to a particular set. Such a set is a union of cylinders of depth d(i). There are only finitely many words of that depth, so this is a finite union. Its complement is a union of the remaining cylinders. In the topology generated by cylinders, sets that are both open and closed are called clopen.

The family covers the space if every stream belongs to a member. A uniform bound N means that the first N + 1 members suffice. This is equivalent to having a finite subcover. Indeed, take the largest index in any finite subcover and add the intervening sets. An empty family cannot cover the constant zero stream.

Exercise 3.2. Construct a local test that waits for each scheduled test to become available. At what time can it safely announce the success of test i?

Hint. Both the index and the required inspection depth must fit the new clock.

Solution. At stage n accept if there is some successful i with both i ≤ n and d(i) ≤ n. Each admissible i can be checked using the known prefix. Locality follows by transferring the same witness in both directions. If test i succeeds, stage max(i,d(i)) is sufficient. The restriction on the index i matters. Without it one might inspect infinitely many tests even when all of them read very few bits.
-/

def Scheduled (P : Test) (d : Nat → Nat) : Prop :=
  ∀ i x y, Agree (d i) x y → (P i x ↔ P i y)

def Ready (P : Test) (d : Nat → Nat) : Test :=
  fun n x => ∃ i, i ≤ n ∧ d i ≤ n ∧ P i x

theorem ready_transfer {P : Test} {d : Nat → Nat} (h : Scheduled P d)
    {n : Nat} {x y : Stream} (a : Agree n x y) :
    Ready P d n x → Ready P d n y := by
  rintro ⟨i, hi, hd, good⟩
  exact ⟨i, hi, hd, (h i x y (shorten a hd)).mp good⟩

theorem ready_local {P : Test} {d : Nat → Nat} (h : Scheduled P d) :
    Local (Ready P d) :=
  fun _ _ _ a => ⟨ready_transfer h a, ready_transfer h (turn a)⟩

theorem ready_bar {P : Test} (d : Nat → Nat) (h : Bar P) :
    Bar (Ready P d) := by
  intro x
  obtain ⟨i, hi⟩ := h x
  exact ⟨max i (d i), i, Nat.le_max_left _ _, Nat.le_max_right _ _, hi⟩

/-!
Theorem 3.3. Weak König’s lemma is equivalent to the finite subcover principle for scheduled families.

Proof. Assume the path principle. By Theorem 2.2 the local test just constructed has a deadline N whenever P covers the space. Given x, the deadline provides a successful stage n ≤ N. The definition of that stage provides a successful original index i ≤ n. Then i ≤ N. This is the required finite subcover.

Conversely, a local test is already scheduled by the identity function d(i) = i. Apply the finite subcover principle to each local bar, obtaining the uniform bar principle. Theorem 2.3 finishes the reversal.

The agreement argument is semantic. A schedule restricts how much of the stream can matter. In order to run a machine one would also need an effective way to evaluate the tests on the finite data.
-/

def FiniteSubcover : Prop :=
  ∀ P d, Scheduled P d → Bar P → ∃ N, Bounds P N

theorem cover_equivalence : WKL ↔ FiniteSubcover := by
  constructor
  · intro w P d sched cover
    obtain ⟨N, bound⟩ :=
      uniform_of_wkl w _ (ready_local sched) (ready_bar d cover)
    refine ⟨N, ?_⟩
    intro x
    obtain ⟨n, le, i, hi, _, ok⟩ := bound x
    exact ⟨i, Nat.le_trans hi le, ok⟩
  · intro finite
    apply wkl_of_uniform
    intro B loc bar
    exact finite B (fun i => i) loc bar

/-!
## 4. Building a path one bit at a time

### An attractive wrong turn

In this chapter we allow the full classical reasoning available in Lean. We will establish the path principle outright. The earlier reductions did not require this construction.

A tempting rule picks the child ending in 0 whenever that child occurs in the tree. To see the flaw, take the tree of all words consisting only of ones, together with the word 0 of length one. The empty word has both children. The rule chooses a dead end on its first step.

Instead, call a prefix viable if it has compatible witnesses at every depth. More precisely, the depth n prefix of x is viable when, for each m, some y agrees with x up through the first n bits and satisfies T(m,y). For m ≥ n this is exactly a descendant at depth m. Smaller m cause no difficulty because membership descends to shorter words.

Lemma 4.1. The empty prefix is viable whenever every level is occupied. A viable prefix belongs to the tree.

Proof. Any witness at depth m agrees with any stream for zero positions. For the second claim, set m equal to the prefix length. Transfer membership from the witness back to the original stream by locality. This argument also covers the empty word.
-/

def Viable (T : Test) (n : Nat) (x : Stream) : Prop :=
  ∀ m, ∃ y, Agree n x y ∧ T m y

theorem viable_root {T : Test} (levels : EveryLevel T) (x : Stream) :
    Viable T 0 x := by
  intro m
  obtain ⟨y, hy⟩ := levels m
  exact ⟨y, fun i hi => (Nat.not_lt_zero i hi).elim, hy⟩

theorem viable_member {T : Test} {n : Nat} {x : Stream}
    (tree : Tree T) (v : Viable T n x) : T n x := by
  obtain ⟨y, a, hy⟩ := v n
  exact (tree.respects n x y a).mpr hy

/-!
### The two-child argument

Write put(x,n,b) for the stream obtained by setting position n to b. Since we care only about the next prefix, the later bits are immaterial.

Lemma 4.2. Changing position n preserves the first n bits. If y agrees with x to depth n and y has bit b at position n, then y agrees with put(x,n,b) to depth n + 1.

Proof. Every position strictly below n remains unchanged. A position strictly below n + 1 either lies below n, where the old agreement applies, or equals n, where the new bit gives exactly the required value.
-/

def put (x : Stream) (n : Nat) (b : Bool) : Stream :=
  fun i => if i = n then b else x i

theorem put_agrees (x : Stream) (n : Nat) (b : Bool) :
    Agree n x (put x n b) := by
  intro i hi
  simp [put, Nat.ne_of_lt hi]

theorem put_extends {x y : Stream} {n : Nat} {b : Bool}
    (a : Agree n x y) (e : y n = b) : Agree (n + 1) (put x n b) y := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact ((put_agrees x n b) i lt).symm.trans (a i lt)
  · simp [put, e]

/-!
Lemma 4.3. If a prefix is viable and its zero child is not, its one child is viable.

Proof. Failure of viability on the left gives a particular depth k at which no compatible witness exists. Fix any requested depth m on the right. Ask the parent for a witness at depth max(m,k). Downward closure gives membership at k and at m for this same witness. If its next bit were zero, Lemma 4.2 would make it compatible with the forbidden left child at k. Its bit is therefore one. Another use of Lemma 4.2 gives the required witness on the right at m.

This maximum is where finite branching does work. To eliminate several unsuccessful children one can test beyond all their failure depths. An infinite list of such depths might have no common upper bound.
-/

theorem right_viable {T : Test} {n : Nat} {x : Stream}
    (tree : Tree T) (v : Viable T n x)
    (dead : ¬ Viable T (n + 1) (put x n false)) :
    Viable T (n + 1) (put x n true) := by
  unfold Viable at dead
  obtain ⟨k, hk⟩ := Classical.not_forall.mp dead
  intro m
  obtain ⟨y, a, hy⟩ := v (max m k)
  have right : y n = true := by
    cases e : y n with
    | false =>
      exact (hk ⟨y, put_extends a e, tree.down (Nat.le_max_right m k) hy⟩).elim
    | true => rfl
  exact ⟨y, put_extends a right, tree.down (Nat.le_max_left m k) hy⟩

/-!
### Choices that remain valid

At stage n, choose the zero child if it is viable and the one child otherwise. Begin with the all-zero stream as a convenient representative of the empty word. Let stage n denote the representative after n choices.

Proposition 4.4. In an infinite tree the prefix selected after n choices is viable. Regardless of the tree, every position below n retains its value in the next representative.

Proof. The initial assertion is Lemma 4.1. Given viability at n, a viable zero child works by hypothesis of the first case. If this child fails, Lemma 4.3 guarantees the other. In both cases the operation changes at most position n. Lemma 4.2 then gives the preservation claim.

The word noncomputable in the formal text marks an important cost. The test for viability asks about all future depths. Classical logic permits a case distinction on that proposition even when no finite inspection procedure is available.
-/

noncomputable def advance (T : Test) (n : Nat) (x : Stream) : Stream := by
  classical
  exact if Viable T (n + 1) (put x n false)
        then put x n false else put x n true

noncomputable def stage (T : Test) : Nat → Stream
  | 0 => fun _ => false
  | n + 1 => advance T n (stage T n)

theorem stage_viable {T : Test} (tree : Tree T) (levels : EveryLevel T)
    (n : Nat) : Viable T n (stage T n) := by
  induction n with
  | zero => exact viable_root levels _
  | succ n ih =>
    rw [stage]
    unfold advance
    split
    · assumption
    · exact right_viable tree ih (by assumption)

theorem stage_step (T : Test) (n : Nat) :
    Agree n (stage T n) (stage T (n + 1)) := by
  rw [stage]
  unfold advance
  split <;> exact put_agrees _ _ _

/-!
Exercise 4.5. A bit fixed at position i after i + 1 choices must still have that value after any larger number of choices. Give the exact induction needed to pass from consecutive stages to arbitrary later ones.

Hint. Fix the earlier stage and induct on the inequality to the later one.

Solution. Fix the starting stage m and argue by induction on the evidence that m ≤ n. When n = m every position agrees with itself. To move from n to n + 1, take i < m. Then i < n, so the step agreement preserves bit i. Chain this equality with the one obtained by induction.
-/

theorem stage_agrees (T : Test) {m n : Nat} (le : m ≤ n) :
    Agree m (stage T m) (stage T n) := by
  induction le with
  | refl => exact fun _ _ => rfl
  | @step n h ih =>
    intro i hi
    exact (ih i hi).trans (stage_step T n i (Nat.lt_of_lt_of_le hi h))

/-!
Theorem 4.6. Every infinite binary tree in this model has a path.

Proof. Define the output at position i to be the value of position i after i + 1 choices. Given a depth n, take any i < n. Because i + 1 ≤ n, Exercise 4.5 shows that our output bit equals position i of stage n. Hence the output and stage n agree to depth n. Proposition 4.4 and Lemma 4.1 give membership at depth n for stage n. Locality transfers it to the output. Since n was arbitrary, the output is a path.

Feed this path theorem into Theorem 2.2 for deadlines and the forward direction of Theorem 3.3 for finite subcovers. Both conclusions now share the same choice of viable children.
-/

noncomputable def branch (T : Test) : Stream :=
  fun i => stage T (i + 1) i

theorem branch_prefix (T : Test) (n : Nat) :
    Agree n (branch T) (stage T n) := by
  intro i hi
  exact stage_agrees T (show i + 1 ≤ n from hi) i (Nat.lt_succ_self i)

theorem branch_path {T : Test} (tree : Tree T) (levels : EveryLevel T) :
    Path T (branch T) := by
  intro n
  apply (tree.respects n _ _ (branch_prefix T n)).mpr
  exact viable_member tree (stage_viable tree levels n)

theorem classical_wkl : WKL :=
  fun T tree levels => ⟨branch T, branch_path tree levels⟩

theorem classical_uniform : UniformBars :=
  uniform_of_wkl classical_wkl

theorem classical_finite_cover : FiniteSubcover :=
  cover_equivalence.mp classical_wkl

/-!
## 5. Reversing a boundedness theorem

### A function that settles down

Think of a function f from streams to natural numbers as a display that eventually gives a final answer. We say the answer has settled at depth n on x if every stream y agreeing to depth n gives f(y) = f(x). A continuous function, in this setting, is one whose answer settles at some finite depth on each input. The depth may depend on the input.

There are two plausible global conclusions. A single depth could determine the value everywhere. Alternatively, the values themselves could have a common upper bound. These are different demands. The constant function with value one million settles at depth zero. Conversely the bit at position one million, read as a natural number, never exceeds one and is determined once one million and one bits have been read.

Lemma 5.1. A settled answer stays settled at greater depths. If a depth works at x, the same depth works at any y in that cylinder.

Proof. Agreement at greater depth implies agreement at the given depth. For the second assertion, let z agree with y to the given depth. Equality at each position is transitive, so z also agrees with x. Both y and z have the same answer as x. They therefore agree in value with each other.
-/

def Settled (f : Stream → Nat) (n : Nat) (x : Stream) : Prop :=
  ∀ y, Agree n x y → f y = f x

def Continuous (f : Stream → Nat) : Prop :=
  ∀ x, ∃ n, Settled f n x

theorem settles_later {f : Stream → Nat} {m n : Nat} {x : Stream}
    (h : Settled f m x) (le : m ≤ n) : Settled f n x :=
  fun y a => h y (shorten a le)

theorem settles_nearby {f : Stream → Nat} {n : Nat} {x y : Stream}
    (h : Settled f n x) (a : Agree n x y) : Settled f n y := by
  intro z b
  have c : Agree n x z := fun i hi => (a i hi).trans (b i hi)
  exact (h z c).trans (h y a).symm

/-!
### One deadline controls both quantities

Theorem 5.2. Assuming weak König’s lemma, every continuous natural-valued function on Cantor space has a number N that bounds its values and is also a settling depth everywhere.

Proof. Flash at stage n when the answer has settled and is at most n. By Lemma 5.1 the first condition transfers to any stream in the cylinder. The answer has the same value there, so the inequality transfers too. Thus the test is local.

For each x take a settling depth m. The larger of m and f(x) gives a flash, proving that the test is a bar. Theorem 2.2 produces a deadline N. For each x the actual flash may have occurred earlier at some i. Transfer settlement from i to N by Lemma 5.1 and use f(x) ≤ i ≤ N to finish.

The test in this proof contains a quantifier over streams. We have established that its truth is constant on each cylinder. This does not supply a finite algorithm for deciding whether the answer has settled.
-/

def Display (f : Stream → Nat) : Test :=
  fun n x => Settled f n x ∧ f x ≤ n

theorem display_transfer {f : Stream → Nat} {n : Nat} {x y : Stream}
    (a : Agree n x y) (h : Display f n x) : Display f n y := by
  refine ⟨settles_nearby h.1 a, ?_⟩
  rw [h.1 y a]
  exact h.2

theorem common_bound (w : WKL) {f : Stream → Nat} (c : Continuous f) :
    ∃ N, ∀ x, Settled f N x ∧ f x ≤ N := by
  have loc : Local (Display f) := fun _ _ _ a =>
    ⟨display_transfer a, display_transfer (turn a)⟩
  have bar : Bar (Display f) := by
    intro x
    obtain ⟨m, hm⟩ := c x
    exact ⟨max m (f x), settles_later hm (Nat.le_max_left _ _),
           Nat.le_max_right _ _⟩
  obtain ⟨N, bound⟩ := uniform_of_wkl w _ loc bar
  refine ⟨N, ?_⟩
  intro x
  obtain ⟨i, le, hi, small⟩ := bound x
  exact ⟨settles_later hi le, Nat.le_trans small le⟩

/-!
### Why the first hit matters

To reverse the theorem, assume only that continuous functions have bounded values. Given a local bar, we would like to turn a stream into the time of a flash. Choosing an arbitrary flash can spoil continuity. Consider a lamp that flashes at every stage. If the stream contains only zeros choose time zero, and otherwise choose time one. Every choice is legal. Yet no finite prefix settles the choice on the all-zero stream, since a one could appear beyond the inspected prefix.

Exercise 5.3. Show that for any nonempty collection of natural numbers there is a least member. Explain why making the least choice avoids the difficulty just described.

Hint. Start from an arbitrary witness. Is there a smaller one?

Solution. Take a witness m. By strong induction, assume that the existence of any smaller witness would already yield a least member of the entire collection. If there is a smaller witness, use this induction hypothesis. If there is none, every member is at least m, so m itself is least. For flash times the least choice is forced by the record up to the first flash. All future flashes are irrelevant.
-/

theorem least_witness (P : Nat → Prop) (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := earlier
      exact ih m lt hm
    · refine ⟨n, hn, ?_⟩
      intro m hm
      exact Nat.le_of_not_gt (fun lt => earlier ⟨m, lt, hm⟩)

noncomputable def firstFlash {B : Test} (bar : Bar B) (x : Stream) : Nat :=
  Classical.choose (least_witness (fun i => B i x) (bar x))

theorem first_spec {B : Test} (bar : Bar B) (x : Stream) :
    B (firstFlash bar x) x ∧ ∀ i, B i x → firstFlash bar x ≤ i :=
  Classical.choose_spec (least_witness (fun i => B i x) (bar x))

/-!
Lemma 5.4. For a local bar the first-flash function is continuous. Its own value on x is a settling depth at x.

Proof. Write n for the first hit on x and let y agree with x to depth n. The flash at n transfers to y, so the first hit m on y satisfies m ≤ n. The two streams therefore agree to depth m as well. Transferring the hit at m back to x gives n ≤ m. The hitting times coincide. No additional bit beyond the initial n is needed, even when n is zero.
-/

theorem first_settled {B : Test} (loc : Local B) (bar : Bar B) (x : Stream) :
    Settled (firstFlash bar) (firstFlash bar x) x := by
  intro y a
  have hit := (loc _ _ _ a).mp (first_spec bar x).1
  have le := (first_spec bar y).2 _ hit
  have back := (loc _ _ _ (shorten a le)).mpr (first_spec bar y).1
  exact Nat.le_antisymm le ((first_spec bar x).2 _ back)

/-!
Theorem 5.5. The assertion that every continuous natural-valued function on Cantor space has a bounded range is equivalent here to weak König’s lemma.

Proof. Theorem 5.2 supplies the forward mathematical application of the path principle. Conversely, apply boundedness to the first-flash function of a local bar. Lemma 5.4 supplies the required continuity. Its upper bound is a deadline for the bar, since the first-flash function always returns a genuine hitting time. Theorem 2.3 gives a path in every infinite binary tree.

The reversal used only the bound on the range. It recovered the path principle without asking for a common settling depth. One can now apply Theorem 5.2 to recover the stronger conclusion.
-/

def BoundedOutputs : Prop :=
  ∀ f, Continuous f → ∃ N, ∀ x, f x ≤ N

theorem bounded_equivalence : WKL ↔ BoundedOutputs := by
  constructor
  · intro w f c
    obtain ⟨N, h⟩ := common_bound w c
    exact ⟨N, fun x => (h x).2⟩
  · intro bounded
    apply wkl_of_uniform
    intro B loc bar
    have cont : Continuous (firstFlash bar) :=
      fun x => ⟨firstFlash bar x, first_settled loc bar x⟩
    obtain ⟨N, bound⟩ := bounded _ cont
    exact ⟨N, fun x => ⟨firstFlash bar x, bound x, (first_spec bar x).1⟩⟩

/-!
## 6. Finite consistency and the choice of a base theory

### A false shortcut

A tempting simplification of the path theorem drops downward closure. Suppose that the requirements at every individual stage can be satisfied and each requirement uses only the bits available then. Can a single stream satisfy all the requirements?

Exercise 6.1. At depth zero accept everything. At depth one require a one in position zero. At all greater depths require a zero in that position. Prove that the resulting test is local, is satisfiable at every level, has no path, and fails downward closure.

Hint. Test levels one and two separately before imposing both requirements.

Solution. At a positive depth agreement includes the first bit. At depth zero both streams qualify automatically. At each depth n a constant stream equal to the requested bit works. A path would have opposite first bits at stages one and two. For a witness to the failure of closure take the zero stream at stage two. Its prefix of length one is rejected.
-/

def torn : Test := fun n x => n = 0 ∨ x 0 = decide (n = 1)

theorem torn_local : Local torn := by
  intro n x y a
  cases n with
  | zero => simp [torn]
  | succ n => simp only [torn, a 0 (Nat.succ_pos n)]

theorem torn_levels : EveryLevel torn :=
  fun n => ⟨fun _ => decide (n = 1), .inr rfl⟩

theorem torn_no_path : ¬ ∃ x, Path torn x := by
  rintro ⟨x, hx⟩
  have h1 := hx 1
  have h2 := hx 2
  simp [torn] at h1 h2
  exact Bool.noConfusion (h1.symm.trans h2)

theorem torn_not_tree : ¬ Tree torn := by
  intro tree
  have h : torn 2 (fun _ => false) := .inr rfl
  have bad := tree.down (by decide : 1 ≤ 2) h
  simp [torn] at bad

/-!
### A repair that costs only bounded search

Given any local test P, keep the word at depth n when it passes every requirement through n. Call this tree Core. Say the requirements are finitely consistent if, for every n, some stream satisfies the first n + 1 requirements simultaneously. This is exactly the assertion that Core has a word at every depth. It also entails satisfiability of any finite selection because that selection has an upper bound.

Lemma 6.2. Core is a tree, and a stream is a path in Core exactly when it passes every original test.

Proof. Transfer a passing record at depth n from x to y one requirement at a time. The requirement at i ≤ n is local at i, and agreement at n implies agreement at i. For downward closure simply keep a shorter record. Finally, the record through n contains the original requirement at n. Conversely, if every requirement holds, one can restrict the given proof to the indices at most n for each n.
-/

def Core (P : Test) : Test := fun n x => ∀ i, i ≤ n → P i x

theorem core_tree {P : Test} (loc : Local P) : Tree (Core P) := by
  constructor
  · intro n x y a
    constructor
    · exact fun h i hi => (loc i x y (shorten a hi)).mp (h i hi)
    · exact fun h i hi => (loc i x y (shorten a hi)).mpr (h i hi)
  · intro m n x h pass i hi
    exact pass i (Nat.le_trans hi h)

theorem core_path (P : Test) (x : Stream) :
    Path (Core P) x ↔ Path P x :=
  ⟨fun h n => h n n (Nat.le_refl n), fun h _ i _ => h i⟩

/-!
Theorem 6.3. The assertion that every finitely consistent sequence of local requirements has a common solution is equivalent to weak König’s lemma.

Proof. Given the path principle, apply it to Core and project the records back to single requirements by Lemma 6.2. In the reverse direction use membership in the given tree as the sequence of requirements. A witness at depth n is automatically a witness to every shallower requirement by downward closure. Thus finite consistency holds, and a common solution is exactly a path.

The example in Exercise 6.1 isolates the change in the order of the quantifiers. There may be an individual witness for each requirement. Finite consistency demands a single witness for each whole initial segment, with a new witness allowed when the segment grows.
-/

def ConsistencyPrinciple : Prop :=
  ∀ P, Local P → (∀ n, ∃ x, ∀ i, i ≤ n → P i x) → ∃ x, Path P x

theorem consistency_equivalence : WKL ↔ ConsistencyPrinciple := by
  constructor
  · intro w P loc finite
    obtain ⟨x, h⟩ := w (Core P) (core_tree loc) finite
    exact ⟨x, (core_path P x).mp h⟩
  · intro compact T tree levels
    apply compact T tree.respects
    intro n
    obtain ⟨x, hx⟩ := levels n
    exact ⟨x, fun _ le => tree.down le hx⟩

/-!
### Where reverse mathematics begins

A reversal measures the resources allowed in the proof. In the usual language of second-order arithmetic, one sort of variable ranges over natural numbers and another over sets of natural numbers. Finite words have number codes. A tree can be given by the set of codes of its members. A stream can be given by the set of positions at which its bit is one. A base theory specifies which numbers and sets one may construct and which induction arguments one may use.

The usual base theory RCA₀ includes restricted induction and a comprehension principle for predicates admitting suitably equivalent existential and universal arithmetical descriptions with bounded matrices. Comprehension is the step from a condition on numbers to the existence of the set of all numbers satisfying it. One asks whether the base theory can prove each translation, including the existence of every set it uses.

For a concrete comparison, give the empty word code one. Give the children of code c the codes 2c and 2c + 1. Reading a word after a leading binary one gives exactly this rule. Deleting the final bit is division by two rounded down. If membership in the original tree of words is supplied by a set of codes, membership in Core can be tested by querying only the current code and its finitely many ancestors. The viability test in Chapter 4, by contrast, quantifies over arbitrarily great depths. The same finite search does not decide it.

The formal results so far use predicates on streams in Lean. Locality places a restriction on their values. It does not turn all such predicates into sets of number codes in a weak theory. In particular the display test of Chapter 5 and the classical choice of representatives require a fresh analysis when the language changes. In Chapter 8 we revisit an equivalence with its number codes exposed. Chapter 15 will exhibit a separation by a model.
-/

/-!
## 7. What exists in a weak theory?

### A set hiding in a proof

Suppose a clerk receives one natural number each morning. She can answer a question about yesterday by consulting the ledger. Can she prepare a directory that, for every number, says whether it will ever arrive? The complete sequence of deliveries may be available as an oracle. She may ask for the entry on any particular day. There is still no last day on which to check for an absent number.

To see how the directory enters a proof, let R be the record of deliveries. Write R(i,s) when item i appears on day s. A proposed directory D is correct if for every i, D(i) holds exactly when some s satisfies R(i,s). Each right side is a proposition. Collecting all its answers into an available set is the extra step we will measure.

### Two sorts and three kinds of question

A number variable ranges over the arithmetic domain. A set variable ranges over a specified family of sets of numbers in the structure being studied. Membership connects the sorts. Equality of sets abbreviates agreement on every input. A formula is arithmetical if its bound variables are all number variables. Set parameters are allowed. In particular one can ask whether a program halts relative to an already given oracle.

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

/-!
### The rule for reading a reversal

For sentences P and Q, the notation RCA₀ ⊢ P ↔ Q abbreviates two derivations. In the forward direction, work in the base augmented by P and derive Q. For the reverse direction throw away P, add Q and reconstruct P. If P is a scheme, reconstruction must work for each instance, including arbitrary allowed parameters. A single sentence can thus stand in for many axioms.

Take the proposed inference from the statement that every infinite binary tree has a path to the statement that every local bar is bounded. The first question is how to pass the bar to the path theorem. A predicate mentioning all streams may be meaningful yet fail to yield a coded tree. We need an explicit translation from the set of marked words to the set of words still alive. Chapter 8 constructs it using a loop with a fixed stopping point.

An interpretation also matters when we test a theorem in a model. An ω-model has the ordinary natural numbers and a selected collection of sets. Inside such a model, a bar need only meet the streams belonging to that collection. A stream outside the model can escape it. We shall see an example in Chapter 15.

Exercise 7.3. A clerk accepts item i if there is a matching delivery on some day no later than i. Show how to represent this decision by an exhaustive race without any promise about future entries.

Hint. Each of the new lists can issue its entire decision for i on day i. Write down the negative certificate as well as the positive one.

Solution. Search through day i. If successful, enter i on the first list that day. Otherwise enter it on the second. Either judgment is bounded relative to the original ledger. Both judgments cannot hold since the negative one denies the very witness required by the positive one. This proves all the hypotheses of Lemma 7.1. □
-/

def ByDay (R : Ledger) (i n : Nat) : Prop :=
  ∃ s, s ≤ n ∧ R i s

def issue (P : Nat → Prop) : Ledger :=
  fun i s => s = i ∧ P i

theorem issue_seen (P : Nat → Prop) (i : Nat) :
    Seen (issue P) i ↔ P i :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨i, rfl, h⟩⟩

theorem cutoff_race (R : Ledger) :
    let P := fun i => ByDay R i i
    TotalRace (issue P) (issue (fun i => ¬ P i)) ∧
      Exclusive (issue P) (issue (fun i => ¬ P i)) := by
  let P := fun i => ByDay R i i
  constructor
  · intro i
    by_cases h : P i
    · exact .inl ⟨i, rfl, h⟩
    · exact .inr ⟨i, rfl, h⟩
  · rintro _ ⟨_, _, h⟩ ⟨_, _, hn⟩
    exact hn h

/-!
## 8. The cost of a finite record

### A number for each node

Write a leading 1 followed by the bits of a word and read the result in base two. This convention assigns a number even to a string of zeros. The empty word has code 1. Appending bit b to code c gives 2c + b. Deleting the final bit takes the integer quotient by two. The code 0 is reserved. If a proposed input set contains 0 we ignore that entry.

Example 8.1. Follow the path in Figure 1. The word 010 has successive codes 1, 2, 5, 10. Its sibling 011 has code 11. To test whether 010 has already been marked, inspect 10, 5, 2 and 1. If the marked codes are 5 and 11, the first mark on 010 is at depth two. Testing only code 10 gives the wrong survival verdict.

Figure 1. Binary word codes through depth three. The highlighted chain reads 010. At each step the leading digit stays in place and the new bit is appended on the right.

The following arithmetic fact supplies unique decoding. If 2a + b equals 2c + d with b and d bits, then a equals c and b equals d. Indeed, a strictly larger parent would increase the doubled value by at least two, which changing the last bit could offset by at most one. Interchanging the parents excludes the other strict inequality. Cancel twice the common parent to recover the bit. □
-/

def digit (b : Bool) : Nat := if b then 1 else 0

def word (x : Stream) : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * word x n + digit (x n)

theorem child_unique {a c : Nat} {b d : Bool}
    (eq : 2 * a + digit b = 2 * c + digit d) :
    a = c ∧ b = d := by
  cases b <;> cases d <;> simp [digit] at eq ⊢ <;> omega

theorem word_positive (x : Stream) (n : Nat) : 0 < word x n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [word]; omega

theorem decode_step (x : Stream) (n : Nat) :
    word x (n+1) / 2 = word x n := by
  rw [word]
  have b : digit (x n) ≤ 1 := by cases x n <;> decide
  omega

/-!
### When do two representatives have the same code?

Lemma 8.2. At a fixed depth n, equality of codes is equivalent to agreement through the first n positions.

Proof. At zero every representative has code 1 and agreement makes no demands. For the successor step, split an equality of children into the equality of the parents and equality of the final bits. Apply induction to the first equality. Each position below the new depth is either below the old one or equal to it. In the other direction shorten agreement by one, use induction for the parent codes and substitute the equal last bits in the recurrence. □

Equality at a fixed depth suffices for transferring tests. A number code for a word must also determine the depth when the depth is unspecified. The codes at depth n lie in the half-open interval from 2 to the power n up to twice that number. The assertion starts with 1 in the interval from 1 to 2. Doubling the lower endpoint gives the next lower endpoint. Twice the greatest possible old value plus one is one below the new upper endpoint. Thus the intervals for different depths do not overlap.
-/

theorem word_agreement (x y : Stream) (n : Nat) :
    word x n = word y n ↔ Agree n x y := by
  induction n with
  | zero =>
    exact ⟨fun _ i h => (Nat.not_lt_zero i h).elim, fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro e
      rw [word, word] at e
      obtain ⟨p, b⟩ := child_unique e
      intro i hi
      by_cases a : i = n
      · subst i
        exact b
      · exact ih.mp p i (by omega)
    · intro a
      have p := ih.mpr (shorten a (Nat.le_succ n))
      rw [word, word, p, a n (Nat.lt_succ_self n)]

theorem word_interval (x : Stream) (n : Nat) :
    2 ^ n ≤ word x n ∧ word x n < 2 * 2 ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have b : digit (x n) ≤ 1 := by
      cases x n <;> decide
    rw [word, Nat.pow_succ]
    omega

/-!
### The reversal with its codes exposed

Let M be a set of marks on positive word codes. The corresponding test on x at time n asks whether the code of the first n bits belongs to M. Lemma 8.2 proves locality. Define survival of a code c by the following bounded procedure. Reject zero. Starting at c, look for a marked positive ancestor, including c itself. Divide by two at each step, stopping at zero. Accept exactly when no mark has appeared. On positive inputs each division strictly decreases the argument, so c divisions suffice. Equivalently one may use a primitive recursive loop whose length is the number of binary digits.

Theorem 8.3. Over RCA₀, weak König’s lemma is equivalent to the assertion that every set of words meeting each infinite binary sequence meets them all by a common depth.

Proof. The procedure uses only the number c and membership queries to M. Its accepted codes therefore form a set by Δ₁⁰ comprehension. Deleting a last digit discards at most one query, so the accepted codes form a tree. On the code of an n-bit word, exactly the first n + 1 prefixes are tested by repeated use of the quotient calculation. Suppose there is no bound. For every n an escaping sequence supplies an accepted word of length n. Weak König’s lemma gives a path, every prefix of which avoids all marks. This contradicts the covering premise.

Conversely, given an infinite coded tree, take the complement on positive codes. This is a bounded membership test, hence defines a set in the base. If there is no path, these marks meet every sequence. Obtain the common depth n. A word on level n has an extension formed by appending zeros forever, a set available by bounded decoding of the finite word. The marked prefix promised on that extension belongs to the tree by closure. This is a contradiction. □

The Lean comparison below verifies the prefix test and identifies survival with a finite list of negative queries. The preceding proof supplies the separate argument about which comprehension instances are used. Here and in later chapters, an internal derivation in a formal calculus for RCA₀ is outside the Lean implementation.
-/

def marks (M : Nat → Prop) : Test := fun n x => M (word x n)

theorem marks_local (M : Nat → Prop) : Local (marks M) := by
  intro n x y h
  unfold marks
  rw [(word_agreement x y n).mpr h]

theorem survival (M : Nat → Prop) (n : Nat) (x : Stream) :
    Avoid (marks M) n x ↔ ∀ i, i ≤ n → ¬ M (word x i) := by
  constructor
  · exact fun h i hi m => h ⟨i, hi, m⟩
  · rintro h ⟨i, hi, m⟩
    exact h i hi m

/-!
### Removing redundant marks

Exercise 8.4. Keep a mark precisely when no strictly shorter prefix is marked. Prove that the kept test is local, that a stream cannot encounter two kept marks at distinct depths, and that exactly the same deadlines work before and after pruning.

Hint. Fix a stream with a mark by the proposed deadline. Take the least mark on that stream. You do not need a least mark shared by all streams.

Solution. At depth n agreement transports the current positive test and every earlier negative test. If kept hits occur at m and n with m less than n, the mark at m violates the negative condition at n. The opposite order is symmetric. Every kept hit is a hit. Conversely, if a hit occurs by N, the least hit is no later than that witness and has no marked predecessor. It survives pruning. Quantifying over streams gives equality of the deadline conditions. □

At the root this rule leaves a marked root alone and removes all its descendants. At the other extreme an empty marking remains empty. Thus pruning is meaningful even before we know whether we have a bar.
-/

def minimalMark (B : Test) : Test :=
  fun n x => B n x ∧ ∀ i, i < n → ¬ B i x

theorem minimal_local {B : Test} (loc : Local B) :
    Local (minimalMark B) := by
  intro n x y a
  have move : ∀ u v, Agree n u v →
      minimalMark B n u → minimalMark B n v := by
    rintro u v e ⟨h, prev⟩
    refine ⟨(loc n u v e).mp h, ?_⟩
    intro i hi hit
    exact prev i hi ((loc i u v (shorten e (Nat.le_of_lt hi))).mpr hit)
  exact ⟨move x y a, move y x (turn a)⟩

theorem minimal_unique {B : Test} {m n : Nat} {x : Stream}
    (a : minimalMark B m x) (b : minimalMark B n x) : m = n := by
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (fun h => a.2 n h b.1))
    (Nat.le_of_not_gt (fun h => b.2 m h a.1))

theorem minimal_deadline (B : Test) (N : Nat) :
    Bounds (minimalMark B) N ↔ Bounds B N := by
  constructor
  · intro h x
    obtain ⟨n, hn, a⟩ := h x
    exact ⟨n, hn, a.1⟩
  · intro h x
    obtain ⟨n, hn, a⟩ := h x
    obtain ⟨m, hm, least⟩ := least_witness (fun i => B i x) ⟨n, a⟩
    refine ⟨m, Nat.le_trans (least n a) hn, hm, ?_⟩
    intro i hi hit
    exact Nat.not_lt_of_ge (least i hit) hi

/-!
## 9. Separating incompatible demands

### What a separator is allowed to forget

A board has one switch for each natural number. Red requests ask us to set a switch to one. Blue requests ask for zero. A request, once issued, is binding forever. No switch receives requests of both colors. A separator is a completed assignment satisfying every request. Unrequested switches may go either way.

For example let the red requests concern 2 and 5, and the blue ones 1 and 4. The sets consisting of 2 and 5 alone, or of every number other than 1 and 4, both work. A separator cannot in general be read as a directory of red entries. Its ones can include switches that nobody ever mentioned.

Definition 9.1. For ledgers R and S, a stream x separates them when a witness for R at i forces x(i) to be one and a witness for S forces it to be zero. The separation principle for Σ₁⁰ predicates asserts that a separating set exists for every pair of incompatible existential descriptions with bounded matrices, allowing set parameters.

### The square of information

At depth n we can write only the first n bits. We can also limit attention to the first n days. A word is legal when every request in this n by n square is honored. Extending the word brings a new row and a new column into consideration. The old square stays inside the new square.

Lemma 9.2. Legality is local and downward closed. If the ledgers are incompatible then every depth has a legal word.

Proof. Agreement to depth n fixes each tested switch, so legality transfers in either direction. A smaller square asks a subset of the questions about the same bits. At a given depth set a bit to one precisely if the red request has appeared within the square. A blue request then finds a zero, since otherwise there would be two conflicting witnesses. At depth zero there are no requests to check. □

The formal construction uses a classical decision on the bounded existential because Ledger admits arbitrary propositions. When the entries are given by sets of codes, scanning the finite row implements this decision in the base.
-/

def Separates (R S : Ledger) (x : Stream) : Prop :=
  ∀ i, (Seen R i → x i = true) ∧ (Seen S i → x i = false)

def requests (R S : Ledger) : Test :=
  fun n x => ∀ i, i < n → ∀ s, s < n →
    (R i s → x i = true) ∧ (S i s → x i = false)

theorem request_tree (R S : Ledger) : Tree (requests R S) := by
  constructor
  · intro n x y a
    constructor
    · intro h i hi s hs
      rw [← a i hi]
      exact h i hi s hs
    · intro h i hi s hs
      rw [a i hi]
      exact h i hi s hs
  · intro m n x le h i hi s hs
    exact h i (Nat.lt_of_lt_of_le hi le) s (Nat.lt_of_lt_of_le hs le)

theorem request_levels {R S : Ledger} (d : Exclusive R S) :
    EveryLevel (requests R S) := by
  classical
  intro n
  let x : Stream := fun i => decide (∃ t, t < n ∧ R i t)
  refine ⟨x, ?_⟩
  intro i _ s hs
  constructor
  · intro r
    exact decide_eq_true (show ∃ t, t < n ∧ R i t from ⟨s, hs, r⟩)
  · intro b
    have none : ¬ ∃ t, t < n ∧ R i t := by
      rintro ⟨t, _, r⟩
      exact d i ⟨t, r⟩ ⟨s, b⟩
    exact decide_eq_false none

/-!
Lemma 9.3. A path through the request tree is exactly a separator.

Proof. A red request for switch i on day s occurs in the square of side i + s + 1. Apply the path condition at that depth. The same estimate handles a blue request. Conversely a separator honors even the requests outside a given square, so it honors those inside. □

Corollary 9.4. Weak König’s lemma yields separation. Apply it to the tree of Lemma 9.2 and read the resulting path by Lemma 9.3. In RCA₀ the tree code exists by bounded search on a finite square after decoding the word. □
-/

theorem request_path (R S : Ledger) (x : Stream) :
    Path (requests R S) x ↔ Separates R S x := by
  constructor
  · intro h i
    constructor
    · rintro ⟨s, r⟩
      exact (h (i+s+1) i (by omega) s (by omega)).1 r
    · rintro ⟨s, b⟩
      exact (h (i+s+1) i (by omega) s (by omega)).2 b
  · intro h n i _ s _
    exact ⟨fun a => (h i).1 ⟨s, a⟩, fun b => (h i).2 ⟨s, b⟩⟩

def Separation : Prop :=
  ∀ R S, Exclusive R S → ∃ x, Separates R S x

theorem separation_of_wkl (w : WKL) : Separation := by
  intro R S d
  obtain ⟨x, hx⟩ := w _ (request_tree R S) (request_levels d)
  exact ⟨x, (request_path R S x).mp hx⟩

/-!
### The difficulty with two dead children

To recover a path, set up one switch per node. Request the right child if the left child runs out of extensions. Request the left child if the right child runs out. These failures have finite certificates. At a specified depth there are only finitely many possible extensions to examine.

There is a flaw. A node off every path can have two dead children. Although we never intend to visit that node, the separation premise concerns all switches. A single conflict there invalidates the whole application. The remedy is to take the earliest certificate and settle ties in favor of the left failure.

Lemma 9.5. From arbitrary ledgers L and R form a red ledger by accepting L at s if R has no entry strictly before s. Form a blue ledger by accepting R at t if L has no entry at or before t. The new ledgers are incompatible. If exactly one old side ever reports, that side still reports.

Proof. Suppose the accepted reports have times s and t. If t is smaller than s the red report is forbidden. If s is at most t the blue one is forbidden. A report on the only active side passes its extra test because there is no opposing witness at any time. □
-/

def red (L R : Ledger) : Ledger :=
  fun i s => L i s ∧ ∀ t, t < s → ¬ R i t

def blue (L R : Ledger) : Ledger :=
  fun i t => R i t ∧ ∀ s, s ≤ t → ¬ L i s

theorem tie_break (L R : Ledger) : Exclusive (red L R) (blue L R) := by
  rintro i ⟨s, l, first⟩ ⟨t, r, second⟩
  by_cases h : s ≤ t
  · exact second s h l
  · exact first t (Nat.lt_of_not_ge h) r

theorem sole_left {L R : Ledger} {i : Nat}
    (yes : Seen L i) (no : ¬ Seen R i) : Seen (red L R) i := by
  obtain ⟨s, h⟩ := yes
  exact ⟨s, h, fun t _ ht => no ⟨t, ht⟩⟩

theorem sole_right {L R : Ledger} {i : Nat}
    (no : ¬ Seen L i) (yes : Seen R i) : Seen (blue L R) i := by
  obtain ⟨t, h⟩ := yes
  exact ⟨t, h, fun s _ hs => no ⟨s, hs⟩⟩

/-!
### A single table of directions

Theorem 9.6. Over RCA₀, separation for disjoint Σ₁⁰ descriptions implies weak König’s lemma.

Proof. For a node with code i let L(i,s) say that its zero child has no extension s more levels down, counting the child itself at zero. Let R describe its one child in the same way. At invalid codes both tests are false. Checking the given level is bounded by a power of two computed from the depth. The tie rule therefore preserves the required existential form.

Take a separator for the modified ledgers. Start at the empty word and consult its switch, going right at one and left at zero. Repeat at the new word. The sequence of visited codes is obtained by primitive recursion relative to the separator. Reading the chosen bits produces a set in the base.

We prove that the visited node always has arbitrarily long extensions. The root does by the level premise. At a node with that property both children cannot fail. Otherwise at the larger of the two failure depths a long enough extension would have to pass through a child already certified dead. If just the left fails, the red report survives and forces a right turn. If just the right fails, the blue report forces a left turn. If neither fails, both directions work. This induction is on a Π₁⁰ assertion. RCA₀ supports it, as a failure below a given bound could be traced backwards by Σ₁⁰ induction on the number of steps from the failed node. More explicitly, from a failure at n prove failure at n minus j for j at most n, using the contrapositive of the step. This contradicts viability at zero.

Taking an extension and then its initial segment shows that every visited word belongs to the tree. Thus the chosen sequence is a path. □

The finite-certificate part has a useful abstract form. Name children by two functions on nodes. A node is live if a specified predicate holds. At live nodes we assume that absence of a failure report characterizes liveness of the corresponding child, and that at least one child is live. The next declaration verifies the selection argument with exactly those hypotheses. Its conclusion gives a whole table, including arbitrary answers on dead nodes.
-/

def route (child : Nat → Bool → Nat) (x : Stream) (i : Nat) : Nat :=
  child i (x i)

theorem live_table (sep : Separation) (live : Nat → Prop)
    (child : Nat → Bool → Nat) (L R : Ledger)
    (left : ∀ i, live i → (Seen L i ↔ ¬ live (child i false)))
    (right : ∀ i, live i → (Seen R i ↔ ¬ live (child i true)))
    (splitLive : ∀ i, live i →
      live (child i false) ∨ live (child i true)) :
    ∃ x, ∀ i, live i → live (route child x i) := by
  obtain ⟨x, h⟩ := sep _ _ (tie_break L R)
  refine ⟨x, ?_⟩
  intro i hi
  unfold route
  cases b : x i with
  | false =>
    apply Classical.byContradiction
    intro dead
    have other := (splitLive i hi).resolve_left dead
    have no : ¬ Seen R i := fun a => (right i hi).mp a other
    have e := (h i).1 (sole_left ((left i hi).mpr dead) no)
    exact Bool.false_ne_true (b.symm.trans e)
  | true =>
    apply Classical.byContradiction
    intro dead
    have other := (splitLive i hi).resolve_right dead
    have no : ¬ Seen L i := fun a => (left i hi).mp a other
    have e := (h i).2 (sole_right no ((right i hi).mpr dead))
    exact Bool.false_ne_true (e.symm.trans b)

/-!
Exercise 9.7. Suppose both tie tests use a strict comparison. Exhibit a pair of input ledgers that defeats incompatibility. Would two weak comparisons still suffice for the path construction?

Hint. Make both reports arrive at the initial stage. Then check separately what happens at nodes with only one active side.

Solution. Let both input ledgers report at stage zero on every switch. Both strict tests then have empty search ranges, so both sides are accepted. With two weak comparisons, simultaneous reports block one another. For any pair of reports one of the times is at most the other, excluding joint acceptance. A lone reporter still passes. Thus two weak comparisons suffice, even though the modified ledgers can be silent at a dead node. □
-/

theorem strict_conflict :
    let Z : Ledger := fun _ t => t = 0
    ¬ Exclusive (red Z Z) (red Z Z) := by
  let Z : Ledger := fun _ t => t = 0
  have a : Seen (red Z Z) 0 :=
    ⟨0, rfl, fun t ht => (Nat.not_lt_zero t ht).elim⟩
  exact fun h => h 0 a a

theorem weak_ties (L R : Ledger) :
    Exclusive (blue R L) (blue L R) ∧
    ∀ i, Seen L i → ¬ Seen R i → Seen (blue R L) i := by
  constructor
  · rintro _ ⟨s, a, h⟩ ⟨t, b, k⟩
    rcases Nat.le_total s t with st | ts
    · exact k s st a
    · exact h t ts b
  · exact fun _ yes no => sole_right no yes

/-!
### From the table to an actual path

To implement the last step, store a code rather than a whole stream at each stage. Two representatives of the same code must have equal depths. Indeed, the code of any stream increases strictly with depth by positivity and the doubling rule. More strongly, every code one level deeper exceeds every code on the preceding level by the interval bounds of Chapter 8. Iterating gives the assertion for arbitrarily separated levels.

Call a code productive when at every requested depth m there is a stream y whose prefix at some length k has that code and which passes T at m. In applying this definition to code c of length n the witness length k is forced to equal n. Lemma 8.2 now identifies this property with viability. For fixed c and m the test only needs strings through the larger of n and m, even though the Lean representation quantifies over streams.

Define a rejection at time m to be failure of this finite-level test for a specified child. These times are absolute depths. For depths below the child, downward closure makes a rejection conclusive as well. Classical negation of a universal statement says exactly that an unproductive child has a rejection time. Every productive code has a productive child by Lemma 4.3 applied to any representative. To find such a representative ask for a witness at depth zero.

Finally iterate the route selected by the table, starting at 1. The stream of selected directions has as its code at time n precisely the nth iterate. Induction on n proves both that code identity and productivity. The equivalence with viability and Lemma 4.1 then give membership at every depth. This implements the reverse construction without invoking the independent classical path theorem of Chapter 4. □
-/

def childCode (i : Nat) (b : Bool) := 2 * i + digit b

theorem deeper {m n : Nat} (x y : Stream) (h : m < n) :
    word x m < word y n := by
  induction n with
  | zero => exact (Nat.not_lt_zero m h).elim
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with a | a
    · have prev := ih a
      rw [word]
      omega
    · subst m
      have top := (word_interval x n).2
      have low := (word_interval y n).1
      rw [word]
      omega

theorem same_depth {x y : Stream} {m n : Nat}
    (e : word x m = word y n) : m = n := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun h => (Nat.ne_of_lt (deeper y x h)) e.symm)
  · exact Nat.le_of_not_gt (fun h => (Nat.ne_of_lt (deeper x y h)) e)

def room (T : Test) (c m : Nat) : Prop :=
  ∃ k y, word y k = c ∧ T m y

def productive (T : Test) (c : Nat) : Prop := ∀ m, room T c m

theorem live_word (T : Test) (x : Stream) (n : Nat) :
    productive T (word x n) ↔ Viable T n x := by
  constructor
  · intro h m
    obtain ⟨k, y, e, hy⟩ := h m
    have eq := same_depth e
    subst k
    exact ⟨y, (word_agreement x y n).mp e.symm, hy⟩
  · intro h m
    obtain ⟨y, a, hy⟩ := h m
    exact ⟨n, y, ((word_agreement x y n).mpr a).symm, hy⟩

theorem put_code (x : Stream) (n : Nat) (b : Bool) :
    word (put x n b) (n+1) = childCode (word x n) b := by
  have e := (word_agreement x _ n).mpr (put_agrees x n b)
  rw [word, ← e]
  simp [childCode, put]

theorem live_child {T : Test} (tree : Tree T) (i : Nat)
    (p : productive T i) :
    productive T (childCode i false) ∨ productive T (childCode i true) := by
  obtain ⟨n, x, e, _⟩ := p 0
  subst i
  have v := (live_word T x n).mp p
  rw [← put_code, ← put_code, live_word, live_word]
  by_cases l : Viable T (n+1) (put x n false)
  · exact .inl l
  · exact .inr (right_viable tree v l)

def rejected (T : Test) (b : Bool) : Ledger :=
  fun i m => ¬ room T (childCode i b) m

theorem rejection (T : Test) (b : Bool) (i : Nat) :
    Seen (rejected T b) i ↔ ¬ productive T (childCode i b) := by
  change (∃ m, ¬ room T (childCode i b) m) ↔ ¬ ∀ m, room T (childCode i b) m
  exact Classical.not_forall.symm

def walk (x : Stream) : Nat → Nat
  | 0 => 1
  | n+1 => route childCode x (walk x n)

def directions (x : Stream) : Stream := fun n => x (walk x n)

theorem walk_code (x : Stream) (n : Nat) :
    word (directions x) n = walk x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word, ih]
    rfl

theorem wkl_of_separation (sep : Separation) : WKL := by
  intro T tree levels
  obtain ⟨x, table⟩ := live_table sep (productive T) childCode
    (rejected T false) (rejected T true)
    (fun i _ => rejection T false i) (fun i _ => rejection T true i)
    (live_child tree)
  refine ⟨directions x, ?_⟩
  intro n
  apply viable_member tree
  apply (live_word T (directions x) n).mp
  rw [walk_code]
  induction n with
  | zero => exact (live_word T (directions x) 0).mpr (viable_root levels _)
  | succ n ih => exact table _ ih

theorem separation_equivalence : WKL ↔ Separation :=
  ⟨separation_of_wkl, wkl_of_separation⟩

/-!
## 10. A switchboard drawn as a graph

### Finite coloring tables

A town records which pairs of radio stations interfere. Only two frequencies are available. Each finite district has a valid assignment. Is there a single assignment for all the stations?

For our purposes a graph is a set of pairs of natural numbers. The order in a recorded pair is immaterial to the coloring rule. A proper coloring assigns opposite bits to the endpoints of every edge. A loop makes even a district with one vertex impossible to color. Repeating an edge changes no condition.

Theorem 10.1. Weak König’s lemma implies that if every finite initial district of a countable graph is properly two-colorable then the whole graph is properly two-colorable.

Proof. Keep precisely those strings of length n assigning distinct colors along all edges with endpoints below n. Agreement preserves both endpoint colors. Shortening removes constraints. Every level is inhabited by the premise, and a path satisfies the edge from i to j by stage i + j + 1. All the queries for membership in the tree are bounded by n, so this proof works in RCA₀ with weak König’s lemma. □
-/

abbrev Edges := Nat → Nat → Prop

def district (E : Edges) : Test :=
  fun n x => ∀ i j, i < n → j < n → E i j → x i ≠ x j

def Proper (E : Edges) (x : Stream) : Prop :=
  ∀ i j, E i j → x i ≠ x j

theorem district_tree (E : Edges) : Tree (district E) := by
  constructor
  · intro n x y a
    constructor
    · intro h i j hi hj e
      rw [← a i hi, ← a j hj]
      exact h i j hi hj e
    · intro h i j hi hj e
      rw [a i hi, a j hj]
      exact h i j hi hj e
  · intro m n x le h i j hi hj
    exact h i j (Nat.lt_of_lt_of_le hi le) (Nat.lt_of_lt_of_le hj le)

theorem color_graph (w : WKL) (E : Edges)
    (finite : EveryLevel (district E)) : ∃ x, Proper E x := by
  obtain ⟨x, p⟩ := w _ (district_tree E) finite
  exact ⟨x, fun i j => p (i+j+1) i j (by omega) (by omega)⟩

/-!
### Why a direct edge is dangerous

For the reverse implication start with two incompatible ledgers. A first attempt joins a common hub to station i whenever a red report for i ever occurs. But the word “ever” requires the very unbounded search we are trying to avoid. Instead attach a path whose interior vertices carry the stage of the report. Adjacency can then be decided by reading the vertex names.

Theorem 10.2. Over RCA₀, the two-coloring assertion of Theorem 10.1 implies separation.

Proof. Use one hub h and terminals v(i). For each pair i,s reserve fresh internal vertices u(i,s) and w(i,s). As Figure 2 illustrates, for a red report join h to u and u to v. For a blue report join h to u, u to w and w to v. Use no other edges. The names are tagged tuples, for example a tag from zero to three followed by a pairing code. Thus an edge test with an internal endpoint determines both i and s. It checks the other name and reads one ledger entry. No direct edge joins hub and terminal.

Take a finite district. Look at the finitely many pairs named by its internal vertices. Complete each corresponding path, if present, even if some of its vertices fall outside the district. Give the hub zero. Give terminal i zero if a selected red report concerns it and one otherwise. Every selected blue report then has terminal one by incompatibility. Color u one and w zero wherever they are needed. Every district edge lies on one of these completed paths, so restriction gives a valid finite coloring. The search for selected reports is bounded by the list of district vertices.

A global coloring now exists. Put i in the separator precisely when v(i) has the same color as h. Two successive changes restore the hub color, and three changes reverse it. Every red request is therefore accepted and every blue one rejected. The separator is defined by comparing two bits of a given set, which is bounded comprehension. □

Figure 2. An even path forces equal endpoint colors and an odd path forces different ones. Internal vertices are private to a report. Color names may be exchanged simultaneously.

The formal argument below checks the parity calculation and the extraction from a coloring indexed by named vertices. Chapter 11 returns to the coding and the finite districts after constructing the enumeration of pairs.
-/

theorem two_steps {a b c : Bool} (u : a ≠ b) (v : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem three_steps {a b c d : Bool}
    (u : a ≠ b) (v : b ≠ c) (w : c ≠ d) : a ≠ d :=
  fun e => w ((two_steps u v).symm.trans e)

def Wiring (R S : Ledger) (h : Bool) (v : Stream)
    (u w : Nat → Nat → Bool) : Prop :=
  ∀ i s, (R i s → h ≠ u i s ∧ u i s ≠ v i) ∧
    (S i s → h ≠ u i s ∧ u i s ≠ w i s ∧ w i s ≠ v i)

theorem read_colors {R S : Ledger} {h : Bool} {v : Stream}
    {u w : Nat → Nat → Bool} (ok : Wiring R S h v u w) :
    Separates R S (fun i => decide (h = v i)) := by
  intro i
  constructor
  · rintro ⟨s, r⟩
    obtain ⟨a, b⟩ := (ok i s).1 r
    exact decide_eq_true (two_steps a b)
  · rintro ⟨s, b⟩
    obtain ⟨p, q, t⟩ := (ok i s).2 b
    exact decide_eq_false (three_steps p q t)

/-!
Exercise 10.3. Starting with a separator and a chosen hub color, construct all three remaining color functions of the wiring. Explain the freedom at a terminal with no requests.

Hint. Work backwards along the path of length two. The internal vertex next to the hub has the opposite color, whatever the report says.

Solution. Color each terminal with the hub color for a one in the separator and with its opposite for a zero. Give u the opposite of the hub color and w the hub color. On red paths the last edge joins the opposite color to the hub color. On blue paths it joins the hub color to its opposite. At an unrequested terminal no path constrains the color, agreeing with the two possible choices of the separator there. □
-/

theorem wire_colors {R S : Ledger} {x : Stream}
    (ok : Separates R S x) (h : Bool) :
    Wiring R S h (fun i => if x i then h else !h)
      (fun _ _ => !h) (fun _ _ => h) := by
  intro i s
  constructor
  · intro r
    have e := (ok i).1 ⟨s, r⟩
    cases h <;> simp [e]
  · intro b
    have e := (ok i).2 ⟨s, b⟩
    cases h <;> simp [e]

/-!
### Testing the number of colors

Exercise 10.4. Why does the same decoding argument fail with three colors? Can the obstruction appear on a single red path?

Hint. Choose the two endpoint colors first. Count how many colors are forbidden at the middle vertex.

Solution. Give the hub color 0 and the terminal color 2. The middle vertex can take 1. Both edges have different endpoint colors, yet the red path has failed to enforce equality. The calculation singles out the use of the two-element palette in the proof of Theorem 10.2. It says nothing by itself about the strength of the three-color theorem. □
-/

theorem third_color : ∃ a b c : Nat,
    a < 3 ∧ b < 3 ∧ c < 3 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ⟨0, 1, 2, by decide⟩

/-!
## 11. A directory for the range

### Projection over numbers

A separator could assign either answer to an unreported switch. Now require a zero for every item that never appears. The object sought is precisely the projection of a two-dimensional record onto its item coordinate. For a function f on the natural numbers, put a dot in row i and column s when f(s) equals i. The nonempty rows form the range of f.

Definition 11.1. ACA₀ extends the base by comprehension for all arithmetical formulas, allowing set parameters. An arithmetical formula can quantify over numbers with any fixed finite pattern of alternating quantifiers. A formula quantifying over possible sets of rows is a different matter.

Theorem 11.2. Over RCA₀ the following assertions are equivalent to arithmetical comprehension. One may form the projection of every set of number pairs. One may form the range of every total number function. One may form the range of every injective total number function.

Proof. Arithmetical comprehension gives projection by the formula saying that some column contains a dot. Projection applied to the graph of any function with coordinates interchanged gives its range. The assertion for every function includes the injective case.

Here is the difficult direction. Suppose only that injections have ranges. Enumerate the pairs of natural numbers exactly once along successive diagonals of constant sum, in increasing order of first coordinate on each diagonal. At time t decode the pair i,s. If there is a dot at that pair and no dot earlier in row i, output 2i. In all other cases output 2t + 1. Only s earlier entries of the row need inspection. The diagonal at sum d begins at d(d + 1)/2, and searching d up to t finds the unique diagonal containing t. Thus this is a total function with a graph in the base.

Two odd outputs coincide only at equal times. An odd and an even output never coincide. Two equal even outputs must come from the same row, and each claims the least witness of that row, hence from the same pair and time. The function is injective. Given its range, test membership of 2i. A positive answer arose from a real dot. Conversely the least column containing a dot produces 2i at the corresponding time. This yields projection.

To pass from projection to the whole scheme, argue externally by induction on a fixed arithmetical formula. For its free number variables use one tuple code. Atomic satisfaction sets exist by bounded comprehension relative to the given set parameters. Intersections and complements handle conjunction and negation. An existential number quantifier projects away the final coordinate after recoding the tuple. A universal number quantifier is negated existential negation. The construction uses finitely many sets for each fixed formula and yields its extension. It asserts no single satisfaction set for all arithmetical formulas at once. □

### A trace of the injection

Example 11.3. Put dots at pairs (1,0), (1,1) and (0,2) only. The first six pairs are (0,0), (0,1), (1,0), (0,2), (1,1), (2,0). They give outputs 1, 3, 2, 0, 9, 11. The later dot in row 1 gets the filler 9. Answering with 2 again would have destroyed injectivity. Even outputs 0 and 2 identify exactly rows 0 and 1.

In the Lean model the scheduling functions are explicit parameters. The first hypothesis allows recovery of the time from a pair. The second guarantees that every pair is reached. The proof of injectivity uses only the first. The recovery of all positive answers uses only the second. Separating the two requirements explains which proof would break for a schedule with skipped days.
-/

def InitialDot (R : Ledger) (i s : Nat) : Prop :=
  R i s ∧ ∀ t, t < s → ¬ R i t

theorem initial_unique {R : Ledger} {i s t : Nat}
    (a : InitialDot R i s) (b : InitialDot R i t) : s = t :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun h => a.2 t h b.1))
    (Nat.le_of_not_gt (fun h => b.2 s h a.1))

theorem initial_exists {R : Ledger} {i : Nat} (h : Seen R i) :
    ∃ s, InitialDot R i s := by
  obtain ⟨s, hs, least⟩ := least_witness (R i) h
  exact ⟨s, hs, fun t lt ht => Nat.not_lt_of_ge (least t ht) lt⟩

abbrev Clock := Nat → Nat

noncomputable def ticket (R : Ledger) (row col : Clock) (t : Nat) : Nat := by
  classical
  exact if InitialDot R (row t) (col t) then 2 * row t else 2 * t + 1

theorem ticket_injective (R : Ledger) (row col : Clock)
    (once : ∀ a b, row a = row b → col a = col b → a = b)
    (a b : Nat) (e : ticket R row col a = ticket R row col b) : a = b := by
  unfold ticket at e
  split at e <;> split at e
  · rename_i ha hb
    have eq : row a = row b := by omega
    rw [eq] at ha
    exact once a b eq (initial_unique ha hb)
  · omega
  · omega
  · omega

theorem ticket_decodes (R : Ledger) (row col : Clock)
    (allPairs : ∀ i s, ∃ t, row t = i ∧ col t = s) (i : Nat) :
    (∃ t, ticket R row col t = 2 * i) ↔ Seen R i := by
  constructor
  · rintro ⟨t, ht⟩
    unfold ticket at ht
    split at ht
    · rename_i h
      have e : row t = i := by omega
      rw [← e]
      exact ⟨col t, h.1⟩
    · omega
  · intro h
    obtain ⟨s, hs⟩ := initial_exists h
    obtain ⟨t, a, b⟩ := allPairs i s
    refine ⟨t, ?_⟩
    unfold ticket
    rw [a, b, ite_eq_left hs]

/-!
### The parameter that prevents a false reversal

If we represent a set merely by a Lean predicate, the projection is already a predicate. That observation cannot measure closure. To express the issue, let A be a family of admissible sets and D a family of admissible ledgers. Require an actual member of A agreeing pointwise with the proposed answer. We call this relative projection. The families may be small and need not be models of any axioms.

Proposition 11.4. Assume A is closed under reading even positions in the sense that, for each member U, some member agrees with i ↦ U(2i). If each ticket function of an admissible ledger has a range in A and the schedule reaches every pair, then relative projection holds.

Proof. For the given ledger take its admissible ticket range. Apply the even-position operation to this set. The resulting member of A agrees with the desired projection by the two implications in the ticket calculation. This proof needs neither an equality of predicates nor closure of A under replacing a predicate by an equivalent one. □
-/

abbrev Family := (Nat → Prop) → Prop

def Represents (A : Family) (P : Nat → Prop) : Prop :=
  ∃ U, A U ∧ ∀ i, U i ↔ P i

def Projects (A : Family) (D : Ledger → Prop) : Prop :=
  ∀ R, D R → Represents A (Seen R)

theorem tickets_project (A : Family) (D : Ledger → Prop) (row col : Clock)
    (allPairs : ∀ i s, ∃ t, row t = i ∧ col t = s)
    (evens : ∀ U, A U → Represents A (fun i => U (2*i)))
    (ranges : ∀ R, D R →
      Represents A (fun k => ∃ t, ticket R row col t = k)) :
    Projects A D := by
  intro R hr
  obtain ⟨U, hu, e⟩ := ranges R hr
  obtain ⟨V, hv, f⟩ := evens U hu
  exact ⟨V, hv, fun i => (f i).trans ((e (2*i)).trans
    (ticket_decodes R row col allPairs i))⟩

/-!
Exercise 11.5. Can a family closed under even positions fail to represent a projection? Supply a counterexample in which the ledger has only one dot.

Hint. Try a family with a unique set. Check closure for every member of that family.

Solution. Take the family of predicates false at every input. Reading even positions again gives a predicate false everywhere. Place the sole dot at (0,0). Any representative of its projection would contain zero, contradicting membership in the family. Thus the range hypothesis in Proposition 11.4 carries real information. This family is deliberately too small to model RCA₀. □
-/

def emptyOnly : Family := fun U => ∀ i, ¬ U i

theorem tiny_family :
    (∀ U, emptyOnly U → Represents emptyOnly (fun i => U (2*i))) ∧
    ¬ Represents emptyOnly (Seen (fun i s => i = 0 ∧ s = 0)) := by
  constructor
  · intro U h
    exact ⟨fun i => U (2*i), fun i => h (2*i), fun _ => Iff.rfl⟩
  · rintro ⟨U, h, e⟩
    exact h 0 ((e 0).mpr ⟨0, rfl, rfl⟩)

/-!
### An executable enumeration

We have used two facts about the diagonal schedule. Let us now implement it, without leaving either fact as a hypothesis. Imagine a pencil moving from the top of each diagonal to its rightmost point. From (i,s + 1) it moves to (i + 1,s). From (i,0) it returns to (0,i + 1). This update uses no division, unbounded search or test on the ledger.

Let T(0) be zero and T(d + 1) be T(d) + d + 1. Since diagonal d has d + 1 entries, T(d) is the number of points on all earlier diagonals. Define the position of (i,s) to be T(i + s) + i. For instance the pair (2,3) has position seventeen, since five complete diagonals account for fifteen visits before the two steps within diagonal five.

Lemma 11.6. The sum of the coordinates of a point is at most its position. Equal positions determine equal points.

Proof. Each step in T increases its value by at least one, so T(d) is at least d. A point of diagonal d lies between T(d) and T(d) + d inclusive. The next diagonal starts at the very next integer, and T is increasing. Thus equal positions imply equal sums of coordinates. Subtracting their common starting value identifies the first coordinates. Subtraction from the common sum then identifies the second coordinates. □

The proof below separates the order of the intervals from their lengths. The tactic omega can use the values of T at different arguments as unknown numbers, but it needs us to supply the recurrence and monotonicity. It cannot infer that a newly defined function is increasing.
-/

def triangular : Nat → Nat
  | 0 => 0
  | d+1 => triangular d + d + 1

def position (i s : Nat) : Nat := triangular (i+s) + i

theorem triangle_lower (d : Nat) : d ≤ triangular d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    rw [triangular]
    omega

theorem triangle_mono {m n : Nat} (h : m ≤ n) :
    triangular m ≤ triangular n := by
  induction n with
  | zero =>
    have e : m = 0 := by omega
    rw [e]
    exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]
      exact Nat.le_refl _
    · have a := ih (by omega)
      rw [triangular]
      omega

theorem position_bound (i s : Nat) : i+s ≤ position i s := by
  unfold position
  have h := triangle_lower (i+s)
  omega

theorem diagonal_order {i s j t : Nat} (h : i+s < j+t) :
    position i s < position j t := by
  have a := triangle_mono (m := i+s+1) (n := j+t) (by omega)
  rw [triangular] at a
  unfold position
  omega

theorem position_unique {i s j t : Nat} (e : position i s = position j t) :
    i = j ∧ s = t := by
  have a : ¬ i+s < j+t := fun h => (Nat.ne_of_lt (diagonal_order h)) e
  have b : ¬ j+t < i+s := fun h => (Nat.ne_of_lt (diagonal_order h)) e.symm
  have k : i+s = j+t := by omega
  unfold position at e
  rw [k] at e
  omega

/-!
Proposition 11.7. The point visited at time t has position t. The schedule visits every pair exactly once.

Proof. The first point has position zero. A move down the current diagonal preserves the sum and increments the first coordinate. A return from (i,0) changes the position from T(i) + i to T(i + 1), another increment by one. Induction proves the first assertion. Two visits to the same pair must therefore have equal times. Conversely, at the computed position of any given pair, the visited pair has that same position. Lemma 11.6 forces it to be the given pair. □

It would have been insufficient to prove only that successive positions differ by one. A schedule starting at (0,1) has this property and loses precisely the first pair. The initial equation enters the argument before induction, while the no-collision argument belongs to the inverse direction.
-/

def nextPair : Nat × Nat → Nat × Nat
  | (i,0) => (0,i+1)
  | (i,s+1) => (i+1,s)

def visit : Nat → Nat × Nat
  | 0 => (0,0)
  | t+1 => nextPair (visit t)

theorem position_step (p : Nat × Nat) :
    position (nextPair p).1 (nextPair p).2 = position p.1 p.2 + 1 := by
  obtain ⟨i,s⟩ := p
  cases s with
  | zero =>
    change position 0 (i+1) = position i 0 + 1
    simp [position, triangular]
  | succ s =>
    change position (i+1) s = position i (s+1) + 1
    unfold position
    rw [show i+1+s = i+(s+1) by omega]
    omega

theorem visit_time (t : Nat) : position (visit t).1 (visit t).2 = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [visit, position_step, ih]

theorem visit_once (a b : Nat) (h : (visit a).1 = (visit b).1)
    (k : (visit a).2 = (visit b).2) : a = b := by
  have e := visit_time a
  rw [h, k, visit_time] at e
  exact e.symm

theorem visit_all (i s : Nat) :
    ∃ t, (visit t).1 = i ∧ (visit t).2 = s :=
  ⟨position i s, position_unique (visit_time (position i s))⟩

/-!
### Discharging the schedule hypotheses

Corollary 11.8. For every ledger there is an injective function whose range contains twice i exactly when the ledger has a dot on row i.

Proof. Run the ticket rule at the two coordinates of the point just constructed. Proposition 11.7 supplies the uniqueness hypothesis for injectivity and the coverage hypothesis for decoding. Hence a single function satisfies both requirements. Each test on the given ledger examines only the current entry and earlier columns of that row. □

The pairing functions are executable. The general theorem quantifies over arbitrary predicates, so the ticket rule itself uses classical decisions in Lean. When given data as bits, a bounded loop can perform the indicated test. This distinction matters when using a proof as an algorithm.
-/

def visitRow (t : Nat) : Nat := (visit t).1
def visitCol (t : Nat) : Nat := (visit t).2

theorem injective_directory (R : Ledger) :
    ∃ f : Clock, (∀ a b, f a = f b → a = b) ∧
      ∀ i, (∃ t, f t = 2*i) ↔ Seen R i :=
  ⟨ticket R visitRow visitCol,
    ticket_injective R visitRow visitCol visit_once,
    ticket_decodes R visitRow visitCol visit_all⟩

/-!
Exercise 11.9. A technician starts the schedule one step late. Find a ledger for which the resulting ticket function remains injective but reports an incorrect directory. Explain why the error persists even after an arbitrarily long run.

Hint. Inspect the only position that precedes every visit in the altered schedule.

Solution. Put the only dot at (0,0). Its position is zero. The shifted schedule is still injective on pairs, since equality of visits at a + 1 and b + 1 gives a + 1 equal to b + 1. But no positive time visits the origin. Each output is an odd filler, and the required number zero never occurs. The event on row zero is present from the start and remains undetected at every later time. □
-/

theorem lost_origin :
    ∃ R : Ledger, Seen R 0 ∧
      ∃ f : Clock, (∀ a b, f a = f b → a = b) ∧
        (∀ t, f t = ticket R (fun k => visitRow (k+1))
          (fun k => visitCol (k+1)) t) ∧ ¬ ∃ t, f t = 0 := by
  let R : Ledger := fun i s => i = 0 ∧ s = 0
  refine ⟨R, ⟨0, rfl, rfl⟩, fun t => 2*t+1, ?_, ?_, ?_⟩
  · intro a b h
    change 2*a+1 = 2*b+1 at h
    omega
  · intro t
    have miss : ¬ InitialDot R (visitRow (t+1)) (visitCol (t+1)) := by
      intro q
      have h : position (visitRow (t+1)) (visitCol (t+1)) = t+1 :=
        visit_time (t+1)
      have e : visitRow (t+1) = 0 ∧ visitCol (t+1) = 0 := q.1
      rw [e.1, e.2] at h
      change 0 = t+1 at h
      omega
    unfold ticket
    rw [ite_eq_right miss]
  · rintro ⟨t, h⟩
    change 2*t+1 = 0 at h
    omega

/-!
### Returning to the graph with bounded vertex names

The graph in Chapter 10 used a private vertex for a particular pair of numbers. We can now remove the dependence on an unspecified naming convention. Use zero for the hub, 3i + 1 for terminal i, and 3t + 2 and 3t + 3 for the two private vertices of the pair at position t. The last residue class starts at three, leaving the hub free.

Here is a useful audit of the representation. On input of potential endpoints a and b we should decide adjacency using only finitely many queries with a bound known before any query. Every edge in our graph has at least one private endpoint. By Lemma 11.6 its report coordinates satisfy i + s at most t, and t is smaller than that endpoint. A search over i + s at most a + b will find every relevant report. The guard in the next definition is logically redundant on genuine edges. It makes the cost of reading the graph explicit.

Example 11.10. A red report for row one on day two has position seven. The path has names 0, 23, 4. A blue report for row zero on day three has position six and gives names 0, 20, 21, 1. These paths meet only at zero. A finite district ending at vertex twenty may see the beginning of the second path without either of its remaining edges. The assignment must work even in such an incomplete district.
-/

def terminal (i : Nat) : Nat := 3*i+1
def innerU (i s : Nat) : Nat := 3*position i s+2
def innerW (i s : Nat) : Nat := 3*position i s+3

theorem sample_names :
    innerU 1 2 = 23 ∧ terminal 1 = 4 ∧
    innerU 0 3 = 20 ∧ innerW 0 3 = 21 ∧ terminal 0 = 1 := by
  decide

def network (R S : Ledger) : Edges :=
  fun a b => ∃ i s, i+s ≤ a+b ∧
    ((a = 0 ∧ b = innerU i s ∧ (R i s ∨ S i s)) ∨
     (a = innerU i s ∧ b = terminal i ∧ R i s) ∨
     (a = innerU i s ∧ b = innerW i s ∧ S i s) ∨
     (a = innerW i s ∧ b = terminal i ∧ S i s))

/-!
Lemma 11.11. Each district below n has a proper coloring if the red and blue ledgers are incompatible.

Proof. Choose a legal word for the square of side 2n + 1 from Lemma 9.2. Give the hub zero, the first private vertices one and the second private vertices zero. Give terminal i the complement of the chosen bit i. If an edge is present in this district, both its report coordinates lie below 2n + 1 by the guard. Thus at a red terminal the complement is zero. At a blue terminal it is one. The two remaining types of edge have fixed colors zero and one in some order. Every edge is properly colored. □

Notice why it is safe to set colors on infinitely many names in the description. For the finite assertion we only need to write down the first n colors. The formula specifies their values by reading a finite word. No answers at later stages have been anticipated. Different districts may use incompatible legal words.
-/

def paint (x : Stream) (v : Nat) : Bool :=
  if v % 3 = 1 then !(x (v/3)) else decide (v % 3 = 2)

theorem paint_terminal (x : Stream) (i : Nat) :
    paint x (terminal i) = !(x i) := by
  unfold paint terminal
  rw [ite_eq_left (show (3*i+1) % 3 = 1 by omega)]
  rw [show (3*i+1) / 3 = i by omega]

theorem paint_first (x : Stream) (i s : Nat) :
    paint x (innerU i s) = true := by
  unfold paint innerU
  rw [ite_eq_right (show ¬ (3*position i s+2) % 3 = 1 by omega)]
  exact decide_eq_true (by omega)

theorem paint_second (x : Stream) (i s : Nat) :
    paint x (innerW i s) = false := by
  unfold paint innerW
  rw [ite_eq_right (show ¬ (3*position i s+3) % 3 = 1 by omega)]
  exact decide_eq_false (by omega)

theorem network_finite {R S : Ledger} (d : Exclusive R S) :
    EveryLevel (district (network R S)) := by
  intro n
  obtain ⟨x, hx⟩ := request_levels d (2*n+1)
  refine ⟨paint x, ?_⟩
  rintro a b ha hb ⟨i, s, bound, edges⟩
  have q := hx i (by omega) s (by omega)
  rcases edges with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, redEntry⟩ |
    ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, blueEntry⟩
  · rw [paint_first]
    exact Bool.false_ne_true
  · rw [paint_first, paint_terminal, q.1 redEntry]
    exact Ne.symm Bool.false_ne_true
  · rw [paint_first, paint_second]
    exact Ne.symm Bool.false_ne_true
  · rw [paint_second, paint_terminal, q.2 blueEntry]
    exact Bool.false_ne_true

/-!
Theorem 11.12. In the stream formulation the global two-coloring principle is equivalent to weak König’s lemma.

Proof. Theorem 10.1 gives the forward construction from a path principle. Conversely, for incompatible ledgers use the network just defined. Lemma 11.11 supplies all finite colorings. Apply the global principle. For each red report the pair bound permits both edges of its path. For each blue report it permits all three edges. Reading the coloring on these vertices gives the wiring equations from Chapter 10. Comparing each terminal to the hub gives a separator. Theorem 9.6 converts separation to the desired path principle. □

The decoding proof below only needs a coloring. The incompatibility premise has already done its job in the proof of finite colorability. If we move that premise into the decoder, we lose sight of which half of the argument actually needs it.
-/

theorem network_reads {R S : Ledger} {x : Stream}
    (ok : Proper (network R S) x) :
    Wiring R S (x 0) (fun i => x (terminal i))
      (fun i s => x (innerU i s)) (fun i s => x (innerW i s)) := by
  intro i s
  have h := position_bound i s
  have u : i+s ≤ innerU i s := by
    unfold innerU
    omega
  have w : i+s ≤ innerW i s := by
    unfold innerW
    omega
  have firstEdge : R i s ∨ S i s → x 0 ≠ x (innerU i s) :=
    fun q => ok _ _ ⟨i, s, by omega, .inl ⟨rfl, rfl, q⟩⟩
  constructor
  · intro a
    exact ⟨firstEdge (.inl a),
      ok _ _ ⟨i, s, by omega, .inr (.inl ⟨rfl, rfl, a⟩)⟩⟩
  · intro b
    exact ⟨firstEdge (.inr b),
      ok _ _ ⟨i, s, by omega, .inr (.inr (.inl ⟨rfl, rfl, b⟩))⟩,
      ok _ _ ⟨i, s, by omega, .inr (.inr (.inr ⟨rfl, rfl, b⟩))⟩⟩

def GraphPrinciple : Prop :=
  ∀ E, EveryLevel (district E) → ∃ x, Proper E x

theorem separation_of_graph (g : GraphPrinciple) : Separation := by
  intro R S d
  obtain ⟨x, h⟩ := g (network R S) (network_finite d)
  exact ⟨fun i => decide (x 0 = x (terminal i)),
    read_colors (network_reads h)⟩

theorem graph_equivalence : GraphPrinciple ↔ WKL :=
  ⟨fun g => wkl_of_separation (separation_of_graph g), color_graph⟩

/-!
Exercise 11.13. Change the network so that it uses a single private vertex u(i) for all reports on row i. A red report still requires the edge from u(i) to the terminal. Show that deciding those edges already decides an arbitrary projection, even if the blue ledger is empty.

Hint. Query the second edge of the red path. Which part of its name could bound the day of a report?

Solution. Given any ledger R, put its rows on the red side and leave the blue side empty. The pair consisting of the fixed u(i) and the terminal is an edge precisely if there exists a day s with R(i,s). Reading this edge for each i gives the projection of R by a bounded substitution in the edge set. Hence a uniform existence claim for these collapsed graphs would already grant projection. The names of the original private vertices kept exactly the information that prevented this circularity. □
-/

def collapsed (R : Ledger) : Edges :=
  fun a b => ∃ i s, a = 3*i+2 ∧ b = terminal i ∧ R i s

theorem collapsed_projection (R : Ledger) (i : Nat) :
    collapsed R (3*i+2) (terminal i) ↔ Seen R i := by
  constructor
  · rintro ⟨j, s, e, _, h⟩
    have q : i = j := by omega
    subst j
    exact ⟨s, h⟩
  · rintro ⟨s, h⟩
    exact ⟨i, s, rfl, rfl, h⟩

/-!
## 12. When a sequence of sets settles

### Two ways to ask for the limit

At the end of day s write down the set of all items seen so far. On each row the display changes at most once. Even if we can prove this separately for every row, do we have the final display as a set?

Definition 12.1. A table B(i,s) is increasing if an entry true on day s remains true on all later days. A limit set U agrees eventually with each row. For every i there must exist a stage n such that for all s at least n, B(i,s) is equivalent to membership of i in U. A modulus assigns such a stage to each i. Compare the staggered transitions in Figure 3. A single common stage would be a much stronger request.

Figure 3. Three rows of an increasing table. The first report in each row changes zero to one permanently. A finite display of zeros cannot certify that a row will stay zero.

Example 12.2. Set B(i,s) to true exactly when i is at most s. Every row becomes true. A modulus is the identity function. No finite stage gives the final column, since at stage n even the row n + 1 still displays zero. Observe that the final set itself, the full set of numbers, has a particularly simple description.
-/

def Rising (B : Ledger) : Prop :=
  ∀ i s t, s ≤ t → B i s → B i t

def RowLimit (B : Ledger) (U : Nat → Prop) : Prop :=
  ∀ i, ∃ n, ∀ s, n ≤ s → (B i s ↔ U i)

def stair : Ledger := fun i s => i ≤ s

theorem stair_limit :
    Rising stair ∧ RowLimit stair (fun _ => True) ∧
    ¬ ∃ s, ∀ i, stair i s := by
  refine ⟨fun _ _ _ le h => Nat.le_trans h le, ?_, ?_⟩
  · exact fun i => ⟨i, fun _ h => ⟨fun _ => trivial, fun _ => h⟩⟩
  · rintro ⟨s, h⟩
    exact Nat.not_succ_le_self s (h (s+1))

/-!
### A characterization that still works in a small family

Lemma 12.3. For an increasing table B, a predicate U is a row limit exactly when U agrees with the projection of B.

Proof. Fix a row and choose a stage of final agreement. If the item is in U, the entry at that very stage witnesses the projection. Conversely a positive entry at any stage persists to the larger of that stage and the stage of agreement. Thus it forces membership in U. For the reverse implication split into the case of a positive witness and the case of none. In the first case agreement holds from that witness onwards. In the second, agreement holds from zero. We used a separate case split for each row, with no simultaneous selection of stages. □

For an arbitrary ledger R let the cumulative table at row i on day s record whether any entry has occurred by then. Its projection is the original projection, since a report witnesses its own deadline and a successful deadline contains a report.
-/

theorem rising_criterion {B : Ledger} (inc : Rising B) (U : Nat → Prop) :
    RowLimit B U ↔ ∀ i, U i ↔ Seen B i := by
  constructor
  · intro lim i
    obtain ⟨n, hn⟩ := lim i
    constructor
    · exact fun u => ⟨n, (hn n (Nat.le_refl n)).mpr u⟩
    · rintro ⟨s, hs⟩
      exact (hn (n+s) (by omega)).mp (inc i s (n+s) (by omega) hs)
  · intro e i
    by_cases a : Seen B i
    · have u := (e i).mpr a
      obtain ⟨s, hs⟩ := a
      exact ⟨s, fun t h => ⟨fun _ => u, fun _ => inc i s t h hs⟩⟩
    · refine ⟨0, ?_⟩
      intro t _
      exact ⟨fun h => (a ⟨t, h⟩).elim, fun u => (a ((e i).mp u)).elim⟩

theorem cumulative_rising (R : Ledger) : Rising (ByDay R) := by
  rintro _ _ _ le ⟨s, hs, h⟩
  exact ⟨s, Nat.le_trans hs le, h⟩

theorem cumulative_seen (R : Ledger) (i : Nat) :
    Seen (ByDay R) i ↔ Seen R i :=
  ⟨fun ⟨_, s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, s, Nat.le_refl s, h⟩⟩

/-!
Theorem 12.4. For any family A of sets and any family D of tables closed under the cumulative operation, relative projection is equivalent to existence in A of row limits for all increasing tables in D.

Proof. Under projection choose the representing set for the given increasing table and use Lemma 12.3. In the opposite direction take an arbitrary table in D, form its cumulative table and take its limit in A. Lemma 12.3 and the calculation of the cumulative projection show that this very set represents the original projection. □

In the usual second-order formulation the cumulative operation is a bounded search on a given set of pairs. By Theorem 11.2, over RCA₀ existence of all these row limits is therefore equivalent to ACA₀. Notice how little change is needed in each row. One change already suffices.
-/

def HasLimits (A : Family) (D : Ledger → Prop) : Prop :=
  ∀ B, D B → Rising B → ∃ U, A U ∧ RowLimit B U

theorem limit_equivalence (A : Family) (D : Ledger → Prop)
    (closed : ∀ R, D R → D (ByDay R)) :
    Projects A D ↔ HasLimits A D := by
  constructor
  · intro proj B hb inc
    obtain ⟨U, hu, e⟩ := proj B hb
    exact ⟨U, hu, (rising_criterion inc U).mpr e⟩
  · intro lim R hr
    obtain ⟨U, hu, h⟩ := lim _ (closed R hr) (cumulative_rising R)
    have e := (rising_criterion (cumulative_rising R) U).mp h
    exact ⟨U, hu, fun i => (e i).trans (cumulative_seen R i)⟩

/-!
### A modulus is an answer to a search problem

Exercise 12.5. For an arbitrary ledger prove that a proposed day function g settles every cumulative row exactly when each positive row has a witness no later than g(i).

Hint. If a witness appears after the proposed deadline, compare that later day with the deadline itself. For the converse, any later positive entry certifies that the row is positive.

Solution. Suppose the value at the deadline agrees with every later value. A witness on day s makes the cumulative entry at day g(i) + s positive. Agreement brings it back to the deadline. Conversely, from the deadline to a later day use monotonicity. From a later positive entry obtain a witness at some day, then use the promised bound for that row. The result says nothing about the location of the last report in a row with infinitely many entries. □
-/

def SettlesRows (B : Ledger) (g : Clock) : Prop :=
  ∀ i s, g i ≤ s → (B i (g i) ↔ B i s)

theorem modulus_criterion (R : Ledger) (g : Clock) :
    SettlesRows (ByDay R) g ↔ ∀ i, Seen R i → ByDay R i (g i) := by
  constructor
  · rintro h i ⟨s, hs⟩
    exact (h i (g i+s) (by omega)).mpr ⟨s, by omega, hs⟩
  · intro h i s le
    refine ⟨cumulative_rising R i (g i) s le, ?_⟩
    rintro ⟨t, _, ht⟩
    exact h i ⟨t, ht⟩

/-!
Exercise 12.6. Drop the closure assumption in Theorem 12.4. Construct a table family and a set family for which limits of increasing members exist but projection fails. Include an increasing member so that the positive assertion is tested.

Hint. Combine the blank ledger with an entry that disappears. Use the family from Exercise 11.5.

Solution. Admit only the blank ledger and the ledger containing just (0,0). The latter decreases between days zero and one on row zero. The blank ledger has the empty limit. Its companion projects onto the singleton containing zero, which is excluded. The cumulative table of the companion would have retained its entry forever. □
-/

def pulse : Ledger := fun i s => i = 0 ∧ s = 0

theorem closure_matters :
    let D := fun B : Ledger => B = blank ∨ B = pulse
    HasLimits emptyOnly D ∧ ¬ Projects emptyOnly D := by
  constructor
  · intro B hb inc
    rcases hb with rfl | rfl
    · exact ⟨fun _ => False, fun _ h => h,
        fun _ => ⟨0, fun _ _ => Iff.rfl⟩⟩
    · have h := inc 0 0 1 (by decide) ⟨rfl, rfl⟩
      exact (Nat.one_ne_zero h.2).elim
  · intro p
    exact tiny_family.2 (p pulse (.inr rfl))

/-!
## 13. Reading a set from a real number

### A convergent sequence as storage

Can a single real limit store infinitely many answers? A direct attempt writes the answer to question i as the ith binary digit. An infinite string of trailing ones can carry into an earlier place. Worse, deciding exactly on which side of a rational boundary an unknown real lies may require unlimited precision. We shall avoid the digit question altogether by looking at the unused part of a positive sum.

A code for a real will mean rational approximations q(k) with a certified error at most 2 to the power −k. One can work entirely with rationals by requiring the inequalities between approximants with the sum of their two error allowances. An assertion about the real lying strictly above a rational r is witnessed by some q(k) minus its error exceeding r. Strict comparison in the other direction is similar. In the argument below x denotes the value of a code, and inequalities with a positive margin can always be tested by these rational witnesses.

Theorem 13.1. Over RCA₀ the following principle is equivalent to ACA₀. Every increasing sequence of rationals in the unit interval has a real limit. Increasing here allows equality. The limit assertion includes convergence and requires no rate as part of its output.

### The upper bound by a rational grid

Proof of the forward application of ACA₀. Given a sequence a(s), use arithmetical comprehension to record, for every k and every j from zero to 2 to the power k, whether some term is at least j divided by 2 to the power k. Take the greatest successful j at each precision and let q(k) be the corresponding grid point. Zero always succeeds. A term reaches q(k). All terms are below q(k) plus one grid width, by maximality or by the original bound when the top grid point is reached.

For any two precisions a term reaching either lower endpoint must obey the upper bound from the other precision. Hence the endpoints differ by at most the larger mesh width. These inequalities give a real code. From the first term reaching q(k), every subsequent term lies between q(k) and q(k) plus one mesh width. The coded real lies in the same closed interval by the inequalities at arbitrarily fine precisions. Given an error tolerance choose a smaller mesh. This proves convergence. □

Example 13.2. For a(s) equal to one minus 2 to the power −s, the grid of width one eighth has greatest reached point seven eighths. The value one is an upper bound that no term reaches. For this construction we need a term actually witnessing the chosen lower endpoint.

### The reverse direction by a tail estimate

Proof of the reversal. Given a ledger R, let the weight of row i be w(i) = 1 / 2 to the power (i + 1). At stage s sum the weights of rows i at most s for which a dot has appeared by day s. There are no repeated contributions from a row. Each partial sum is a rational computed by a bounded rectangle search. The sequence is increasing, and the sum of the first s + 1 weights is one minus 2 to the power −(s + 1). This identity follows from the initial half and the fact that the next weight halves the remaining gap.

Assume the sequence has a real limit x. To decide row i, search for s at least i with x strictly less than a(s) + w(i). Convergence ensures success. The comparison has a finite rational witness, so a search over pairs of stage and precision terminates. Check row i up to the successful stage. If no dot is found, a future dot would add at least w(i) to a(s). An increasing sequence cannot exceed its limit. Indeed any positive excess would persist forever, violating convergence with a tolerance less than that excess. This contradiction certifies the negative answer.

For a precise comprehension audit, a dot at some day is a positive existential certificate. A successful stage with no dot by then, together with the precision witness, is a negative existential certificate. Exactly one exists by the preceding argument. Lemma 7.1 and Δ₁⁰ comprehension now give the projection. Theorem 11.2 finishes the reversal. □

Figure 4. A certified upper estimate below a(s) + w(i) blocks a new contribution of weight w(i). Equality at the upper endpoint would still permit the contribution.

### The margin in numbers

In Figure 4 take row 2, of weight one eighth. Suppose a(5) is five eighths and q(6) is forty-five sixty-fourths. The error allowance is one sixty-fourth. The upper estimate is forty-six sixty-fourths, while the threshold is forty-eight sixty-fourths. If row 2 has not appeared by day five, it cannot appear later. With estimate forty-eight sixty-fourths the strict certificate would be lost. One must continue searching.

The next lemma verifies the step after denominators have been cleared. Quantities a, u and w are the scaled partial sum, upper estimate and weight. A late arrival would give a later sum b at least a + w while b is at most u. This contradicts the strict certificate. The abstract version that follows accepts any reliable test for a small remaining tail. It isolates which hypotheses are needed for the directory. Neither declaration constructs the real code.
-/

theorem strict_margin {a b u w : Nat}
    (upper : b ≤ u) (small : u < a + w) : ¬ a + w ≤ b := by
  omega

theorem scaled_example :
    45 + 1 < 5 * 8 + 8 ∧ ¬ (48 < 5 * 8 + 8) := by decide

def TailTest (R C : Ledger) : Prop :=
  (∀ i, ∃ s, C i s) ∧
  ∀ i s, C i s → ¬ ByDay R i s → ∀ t, s < t → ¬ R i t

def negativeReport (R C : Ledger) : Ledger :=
  fun i s => C i s ∧ ¬ ByDay R i s

theorem tail_directory {R C : Ledger} (h : TailTest R C) :
    TotalRace R (negativeReport R C) ∧ Exclusive R (negativeReport R C) := by
  constructor
  · intro i
    obtain ⟨s, hs⟩ := h.1 i
    by_cases a : ByDay R i s
    · obtain ⟨t, _, ht⟩ := a
      exact .inl ⟨t, ht⟩
    · exact .inr ⟨s, hs, a⟩
  · rintro i ⟨t, ht⟩ ⟨s, c, no⟩
    by_cases le : t ≤ s
    · exact no ⟨t, le, ht⟩
    · exact h.2 i s c no t (Nat.lt_of_not_ge le) ht

/-!
Exercise 13.3. Replace the strict test u less than a + w by a weak one. Construct an increasing sequence with one late jump showing why the resulting negative answer may be wrong.

Hint. Let the upper estimate be the exact final value. Use the smallest positive integer weight after clearing denominators.

Solution. Take the sequence 0, 1, 1, 1 and so on. At time zero the upper estimate 1 is at most 0 + 1, yet the entire weight appears at time one. The weak certificate is consistent with the jump. The scaled witness below verifies monotonicity, the upper bound, equality at the threshold and the jump. □
-/

def oneJump (s : Nat) : Nat := if s = 0 then 0 else 1

theorem weak_margin_fails :
    (∀ s t, s ≤ t → oneJump s ≤ oneJump t) ∧
    (∀ s, oneJump s ≤ 1) ∧
    1 ≤ oneJump 0 + 1 ∧ oneJump 0 + 1 ≤ oneJump 1 := by
  refine ⟨?_, ?_, by decide⟩
  · intro s t h
    unfold oneJump
    split <;> split <;> omega
  · intro s
    unfold oneJump
    split <;> decide

/-!
## 14. Why the third coordinate matters

### A coloring built from changes

Ramsey’s theorem for triples and two colors says that for every assignment of one of two colors to each increasing triple of natural numbers, there is an unbounded set all of whose increasing triples have the same color. Unbounded means that above each number there is another member. Such a set is called homogeneous. The triples in the conclusion need not be consecutive members.

Imagine watching the cumulative table in Chapter 12 with a movable screen. The first coordinate a chooses the rows with indices below a. The next two coordinates b and c choose observation times. Color the triple white if the two columns agree on all visible rows, and black if they differ somewhere on that screen. The test uses only finite information.

Example 14.1. In Figure 5 suppose row 0 first changes at day 7, row 1 never changes, and row 2 first changes at day 9. Triple (2,5,8) is black because of row 0. Triple (2,8,10) is white because row 2 lies just outside its screen. Triple (3,8,10) is black. A wider view changes the verdict even on the same time interval.

Figure 5. In the window from day eight to day ten, the change on row two is visible precisely when the screen includes that row.

### A finite screen eventually stabilizes

Lemma 14.2. For a fixed number a of rows there is a stage after which all their cumulative entries stay constant.

Proof in ordinary mathematics. With empty screen take zero. Once a stage works for the first a rows, ask whether the next row has any entry. If none, retain the stage. If there is an entry, take the larger of its day and the previous stage. In each case the new row stays fixed, and all earlier rows retain their property. □

An induction warning is crucial. Existence of a stage that works forever need not be a Σ₁⁰ formula. To justify the lemma over RCA₀ instead count how many visible rows have become positive by day s. The count is nondecreasing and at most a. If every day had a later day with a strictly larger count, Σ₁⁰ induction on j would give a day with count at least j for each j up to a + 1. The first day suffices at j equal to zero. For the step take the larger count guaranteed by hypothesis. The conclusion at a + 1 is impossible. Thus some day has no later increase, and no new positive entry can appear because that would raise the count. □

The Lean code implements the ordinary induction and isolates the bounded-count contradiction in a second proof. The latter takes a natural-valued count as input.
-/

def Still (B : Ledger) (a b c : Nat) : Prop :=
  ∀ i, i < a → (B i b ↔ B i c)

theorem finite_screen (R : Ledger) (a : Nat) :
    ∃ n, ∀ b c, n ≤ b → n ≤ c → Still (ByDay R) a b c := by
  induction a with
  | zero =>
    exact ⟨0, fun _ _ _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ a ih =>
    obtain ⟨n, fixed⟩ := ih
    have row := (rising_criterion (cumulative_rising R)
      (Seen (ByDay R))).mpr (fun _ => Iff.rfl)
    obtain ⟨m, stable⟩ := row a
    refine ⟨n+m, ?_⟩
    intro b c hb hc i hi
    by_cases e : i = a
    · subst i
      exact (stable b (by omega)).trans (stable c (by omega)).symm
    · exact fixed b c (by omega) (by omega) i (by omega)

theorem bounded_count (f : Clock) (a : Nat) (bound : ∀ s, f s ≤ a) :
    ∃ s, ∀ t, s ≤ t → f t ≤ f s := by
  apply Classical.byContradiction
  intro none
  have grow : ∀ s, ∃ t, f s < f t := by
    intro s
    apply Classical.byContradiction
    intro h
    exact none ⟨s, fun t _ => Nat.le_of_not_gt (fun e => h ⟨t, e⟩)⟩
  have high : ∀ j, ∃ s, j ≤ f s := by
    intro j
    induction j with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨s, h⟩ := ih
      obtain ⟨t, e⟩ := grow s
      exact ⟨t, by omega⟩
  obtain ⟨s, h⟩ := high (a+1)
  exact Nat.not_succ_le_self a (Nat.le_trans h (bound s))

/-!
### Decoding the homogeneous set

Theorem 14.3. Over RCA₀ the two-color Ramsey principle for triples implies ACA₀.

Proof. Color the triples for an arbitrary ledger as above and take an unbounded homogeneous set H. Fix any a in H. By Lemma 14.2 there are two successive observation times in H past a and past stabilization of that screen. Their triple with a is white. Thus all triples from H are white.

For item i find a in H above i and b in H above a. Declare i present if it has been reported by day b. A positive answer is genuine. If any report ever occurs, take c in H past b and past that report. The entry is positive by day c. Whiteness transfers it back to b, since i is below a. Hence this bounded lookup is exact. Taking the first available a and b is a terminating relative search, so its graph and the answer set exist by Δ₁⁰ comprehension. This gives projection and Theorem 11.2 applies. □

There are two distinct uses of infinitude. Two distant observations force the common color, while a fresh observation beyond an arbitrary witness certifies a fixed earlier decision. In particular the argument never computes the stabilization stage as a function of a.

The Lean proof treats a color as a proposition P. Homogeneity asserts that each comparison is equivalent to P. The first proof produces a term of P. The second can then use it at any three chosen indices. The last declaration uses a supplied operation that returns a larger member of H. It need not return the least such member.
-/

def Cofinal (H : Nat → Prop) : Prop := ∀ n, ∃ a, H a ∧ n < a

def MonoTriples (B : Ledger) (H : Nat → Prop) (P : Prop) : Prop :=
  ∀ a b c, H a → H b → H c → a < b → b < c → (Still B a b c ↔ P)

theorem white {R : Ledger} {H : Nat → Prop} {P : Prop}
    (inf : Cofinal H) (hom : MonoTriples (ByDay R) H P) : P := by
  obtain ⟨a, ha, _⟩ := inf 0
  obtain ⟨n, fixed⟩ := finite_screen R a
  obtain ⟨b, hb, ab⟩ := inf (a+n)
  obtain ⟨c, hc, bc⟩ := inf b
  exact (hom a b c ha hb hc (by omega) bc).mp
    (fixed b c (by omega) (by omega))

theorem triple_lookup {R : Ledger} {H : Nat → Prop} {P : Prop}
    (inf : Cofinal H) (hom : MonoTriples (ByDay R) H P)
    {i a b : Nat} (ha : H a) (hb : H b) (ia : i < a) (ab : a < b) :
    Seen R i ↔ ByDay R i b := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨c, hc, h⟩ := inf (b+s)
    have e := (hom a b c ha hb hc ab (by omega)).mpr (white inf hom)
    exact (e i ia).mpr ⟨s, by omega, hs⟩
  · rintro ⟨s, _, hs⟩
    exact ⟨s, hs⟩

theorem triple_modulus {R : Ledger} {H : Nat → Prop} {P : Prop}
    (hom : MonoTriples (ByDay R) H P) (nextH : Clock)
    (step : ∀ i, H (nextH i) ∧ i < nextH i) :
    SettlesRows (ByDay R) (fun i => nextH (nextH i)) := by
  have inf : Cofinal H := fun i => ⟨nextH i, step i⟩
  apply (modulus_criterion _ _).mpr
  intro i
  exact (triple_lookup inf hom (step i).1 (step (nextH i)).1
    (step i).2 (step (nextH i)).2).mp

/-!
Exercise 14.4. Replace the movable screen by the first k rows once and for all. Can a homogeneous set for this modified test bound the first report of row k by its second observation past k? Give a counterexample even with all natural numbers as the homogeneous set.

Hint. Arrange a single late report in the first invisible row.

Solution. Place a single dot at (k,k + 3). Every comparison below k is white. Using the ordinary next number twice yields k + 2, before the dot. Therefore no positive answer is visible by the proposed deadline. The moving first coordinate permits arbitrarily large screens in the original proof. □
-/

def hiddenRow (k : Nat) : Ledger := fun i s => i = k ∧ s = k + 3

theorem fixed_screen_fails (k : Nat) :
    (∀ b c, Still (ByDay (hiddenRow k)) k b c) ∧
    Seen (hiddenRow k) k ∧ ¬ ByDay (hiddenRow k) k (k+2) := by
  refine ⟨?_, ⟨k+3, rfl, rfl⟩, ?_⟩
  · intro b c i hi
    have no : ∀ t, ¬ ByDay (hiddenRow k) i t := by
      rintro _ ⟨_, _, e, _⟩
      exact Nat.ne_of_lt hi e
    exact ⟨fun h => (no b h).elim, fun h => (no c h).elim⟩
  · rintro ⟨s, le, _, e⟩
    omega

/-!
### The boundary at pairs

For comparison, we use two external classification results. For fixed exponent three and two colors the converse to Theorem 14.3 holds by the ordinary arithmetical-comprehension proof of Ramsey’s theorem. For exponent two the analogous reversal to ACA₀ fails. See Simpson, Chapter III, and Seetapun and Slaman in the reading guide. The difference cannot be deduced just by counting the variables in a coloring. Failure of one construction, as in Exercise 14.4, does not prove a nonimplication. To establish a nonimplication one needs a different method.

## 15. A model with a missing path

### The computable sets as a test universe

If we have a proof that uses a path, how can we tell whether a completely different proof might avoid the path axiom? We construct a structure satisfying the base axioms in which the conclusion fails. Soundness of ordinary logic then rules out every proposed derivation in the base.

Here we use the elementary computability convention that programs have natural number indices and can be simulated for a specified number of steps. Every program computing a total bit function occurs somewhere in this enumeration. Some other indices fail to halt or output a nonbit. This is a convention about the ambient theory of computation. There is no effective enumeration consisting of all and only the total computable bit functions.

Let REC have ordinary natural numbers and all computable sets. It satisfies the arithmetic axioms and induction since the numbers are standard. Consider an instance of Δ₁⁰ comprehension with computable parameters in this structure. Simulate the positive existential search and the search for a counterexample to the universal description in parallel. Bounded matrices are decidable relative to the parameters. By agreement exactly one search succeeds. The resulting characteristic function is total computable, so its set belongs to REC. Thus REC is an ω-model of RCA₀.

### The diagonal switch

Theorem 15.1. There is an infinite computable binary tree with no computable path. Consequently RCA₀ does not prove weak König’s lemma.

Proof. At switch e simulate program e on input e. Issue a red request if the program halts with zero, a blue request if it halts with one. A report on day s means that the indicated halt has occurred by stage s. Halting outputs are final, so a switch cannot have both kinds of report. Both ledgers are computable by bounded simulation.

Take the request tree of Chapter 9. Its test uses a finite square, so membership is computable. Each depth has a legal word by Lemma 9.2. If a computable path x existed, choose an index e computing x. A zero at e generates a red request forcing x(e) to be one. A one generates a blue request forcing zero. Both cases contradict Lemma 9.3. The tree and its finite witnesses belong to REC, while none of its paths do. Soundness yields the claim. □

The full universe contains paths through this tree by Chapter 4. Its path construction tests whether an entire subtree remains viable. The diagonal calculation tells us why a total algorithm for making those choices on this tree would fail.

In Lean, the relation out e b means that program e returns bit b on its own index. We take determinism and correct reporting as explicit hypotheses. The proof covers the contradiction and the infinite path-free-in-the-given-family conclusion. It does not implement a universal machine or the soundness theorem.
-/

abbrev Output := Nat → Bool → Prop

def Reports (out : Output) (R S : Ledger) : Prop :=
  ∀ e, (Seen R e ↔ out e false) ∧ (Seen S e ↔ out e true)

def Indexed (out : Output) (x : Stream) : Prop := ∃ e, out e (x e)

theorem diagonal {out : Output} {R S : Ledger} {x : Stream}
    (report : Reports out R S) (p : Path (requests R S) x) :
    ¬ Indexed out x := by
  rintro ⟨e, he⟩
  have h := (request_path R S x).mp p e
  cases b : x e with
  | false =>
    rw [b] at he
    exact Bool.false_ne_true (b.symm.trans (h.1 ((report e).1.mpr he)))
  | true =>
    rw [b] at he
    exact Bool.false_ne_true ((h.2 ((report e).2.mpr he)).symm.trans b)

theorem missing_path {out : Output} {R S : Ledger}
    (report : Reports out R S) (unique : ∀ e, out e false → ¬ out e true) :
    Tree (requests R S) ∧ EveryLevel (requests R S) ∧
    ∀ x, Indexed out x → ¬ Path (requests R S) x := by
  have d : Exclusive R S := by
    intro i r s
    exact unique i ((report i).1.mp r) ((report i).2.mp s)
  exact ⟨request_tree R S, request_levels d, fun _ h p => diagonal report p h⟩

/-!
### What the model sees as a cover

Exercise 15.2. Let T be the tree just constructed. Consider the set of all words outside T. Explain why it covers every computable stream and has no uniform bound even when only computable streams are tested.

Hint. For a proposed deadline, use a single word from that level. You are allowed to use a new stream for each deadline.

Solution. A computable stream with no marked prefix would be a computable path. On the other hand, a word at depth N can be continued by zeros. That computable stream avoids the marks through N by closure of the tree. The argument needs no computable choice of one infinite path. In the formal statement the availability of representatives at each depth is supplied explicitly. □
-/

def Leaves (T : Test) : Test := fun n x => ¬ T n x

theorem relative_cover (A : Stream → Prop) (T : Test)
    (tree : Tree T) (finite : ∀ n, ∃ x, A x ∧ T n x)
    (absent : ∀ x, A x → ¬ Path T x) :
    (∀ x, A x → ∃ n, Leaves T n x) ∧
    ¬ ∃ n, ∀ x, A x → Hit (Leaves T) n x := by
  constructor
  · intro x hx
    have h : ¬ ∀ n, T n x := absent x hx
    exact Classical.not_forall.mp h
  · rintro ⟨n, bound⟩
    obtain ⟨x, hx, h⟩ := finite n
    obtain ⟨i, hi, fail⟩ := bound x hx
    exact fail (tree.down hi h)

/-!
Exercise 15.3. Could a single total computable table enumerate every computable bit stream as one of its rows? Explain the difference between this request and the enumeration used in Theorem 15.1.

Hint. Complement the diagonal and ask at which row the new stream is listed.

Solution. For a total computable table f, the stream whose ith bit is the opposite of f(i,i) is computable. At position i it differs from row i, so no row equals it. The enumeration of programs avoids the contradiction because simulation may never return an answer. A total table of finite stage outcomes is possible only if it allows an additional outcome for unfinished computations. □
-/

theorem no_row (f : Nat → Stream) (i : Nat) :
    (fun j => !(f j j)) ≠ f i := by
  intro h
  have bad : (!(f i i)) = f i i := congrFun h i
  cases e : f i i <;> simp [e] at bad

/-!
## 16. When a recursion needs a history

### A whole column at a time

Compare two requests. First, starting with a given relation, perform an arithmetical operation seven times. Second, supply one set of pairs whose nth column contains the result of the nth iteration for every n. The first request can be unrolled into seven applications of arithmetical comprehension. There is no last application at which this unrolling assembles the second output.

For a sharper example, take the Turing jump of a set X. This is the set of indices of programs that halt on their own index when allowed membership queries to X. Halting relative to an available oracle is witnessed by a finite computation record. Checking that record uses only finitely many queries to the oracle. Thus a single jump is available by arithmetical comprehension. Iterating to any fixed finite height uses one more comprehension step at each stage. The request for a single code containing all these columns is known as the ω-jump problem.

A countable strict linear order comes with a domain of numbers and an irreflexive transitive comparison that orders every two distinct members. A descending sequence has each next term strictly earlier than its predecessor. A well-order in second-order arithmetic is such a linear order for which there is no coded infinite descending sequence. As in Chapter 15, availability of codes matters.

Definition 16.1. An arithmetical recursion on a given well-order builds a set H of pairs. For each index j the fiber H(j) consists of the numbers satisfying a fixed arithmetical rule with access to j, allowed parameters and the restriction of H to indices strictly before j. At an initial index the restriction is empty. At a limit index it contains all earlier columns with their labels. ATR₀ adds the existence of such a hierarchy for each arithmetical rule and each coded well-order.

### Does the rule determine the answer?

It helps to distinguish dependence on an earlier column from dependence on the stage currently being defined. A rule inspecting its own answer could demand the negation of that answer, or permit every answer. Earlier columns must be the only part of the history that can affect the next decision.

Proposition 16.2. Suppose a relation admits induction on its predecessors and a rule gives equivalent answers whenever two histories agree at every predecessor of the queried index. Any two solutions of that rule agree everywhere.

Proof. For each index j let the induction assertion say that the two jth columns agree at every number. At j assume the assertion for all predecessors. The dependence condition makes the rule return equivalent answers at j for every number. The defining equations of the two solutions identify their respective columns with those answers. This proves the assertion at j. Induction finishes the argument. □

In the following model the stage and number appear in that order. The induction hypothesis is a premise about a relation in the ambient logic. In a weak system one must justify the particular induction instance. Uniqueness by itself constructs no solution.
-/

abbrev Rule := Ledger → Nat → Nat → Prop

def InductionAlong (r : Edges) : Prop :=
  ∀ P : Nat → Prop, (∀ j, (∀ k, r k j → P k) → P j) → ∀ j, P j

def EarlierOnly (r : Edges) (F : Rule) : Prop :=
  ∀ X Y j, (∀ k, r k j → ∀ n, X k n ↔ Y k n) →
    ∀ n, F X j n ↔ F Y j n

def Solves (F : Rule) (X : Ledger) : Prop :=
  ∀ j n, X j n ↔ F X j n

theorem unique_history {r : Edges} {F : Rule} {X Y : Ledger}
    (ind : InductionAlong r) (past : EarlierOnly r F)
    (sx : Solves F X) (sy : Solves F Y) : ∀ j n, X j n ↔ Y j n := by
  apply ind (fun j => ∀ n, X j n ↔ Y j n)
  intro j prev n
  exact (sx j n).trans ((past X Y j prev n).trans (sy j n).symm)

/-!
Exercise 16.3. Give a rule reading the current column with no solution, and another with two distinct solutions. Does the choice of the earlier order rescue either example?

Hint. Consider the operations of complement and identity on a single answer.

Solution. In the first case request a bit exactly when it is absent. At the initial coordinate either value contradicts the defining equivalence. In the second case copy the current answer. The empty and full tables solve this rule and differ at (0,0). The rules never consult the order, so changing it leaves the obstruction untouched. □
-/

theorem self_negation : ¬ ∃ X, Solves (fun Y j n => ¬ Y j n) X := by
  rintro ⟨X, h⟩
  have e : X 0 0 ↔ ¬ X 0 0 := h 0 0
  have no : ¬ X 0 0 := fun a => (e.mp a) a
  exact no (e.mpr no)

theorem self_copy :
    ∃ X Y, Solves (fun Z => Z) X ∧ Solves (fun Z => Z) Y ∧ X ≠ Y := by
  refine ⟨blank, (fun _ _ => True), fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, ?_⟩
  intro e
  have h : blank 0 0 := by rw [e]; trivial
  exact h

/-!
### A well-founded tree with arbitrarily high levels

So far every tree was binary. Consider now the tree of finite strictly descending lists of natural numbers. At level n we can take n, n − 1, down to 1, with the empty list for n equal to zero. Yet an infinite branch beginning with a value a would require its value at position i plus i to be at most a. This follows by induction because each strict decrease costs at least one. Position a + 1 is impossible.

This example cannot contradict weak König’s lemma. The first entry can be any natural number. Every child of the root has bounded remaining height, but those bounds increase without a common ceiling. Compare the maximum argument in Lemma 4.3.

Definition 16.4. A Π₁¹ formula has a universal block of set quantifiers followed by an arithmetical matrix. The system Π₁¹-CA₀ allows comprehension for these formulas. Given a coded sequence of trees on natural numbers, the assertion that the tree at index i has no infinite branch quantifies universally over proposed branch codes. Whether a given code describes a total sequence with all prefixes in that tree is an arithmetical condition. The scheme therefore gives the set of indices of well-founded trees in the sequence. It does not require us to output paths for the remaining trees.
-/

def DescendsTo (x : Clock) (n : Nat) : Prop :=
  ∀ i, i + 1 < n → x (i+1) < x i

theorem descending_levels (n : Nat) :
    ∃ x, DescendsTo x n := by
  refine ⟨fun i => n - i, ?_⟩
  intro i hi
  change n - (i+1) < n - i
  omega

theorem no_descent (x : Clock) : ¬ ∀ i, x (i+1) < x i := by
  intro h
  have cap : ∀ i, x i + i ≤ x 0 := by
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have step := h i
      omega
  have bad := cap (x 0 + 1)
  omega

/-!
Exercise 16.5. Assume a descending list has n entries and its first entry is at most k. Find the sharp uniform upper bound for n, including the possibility that n is zero.

Hint. Restrict the proof of the impossibility of an infinite descent to positions actually in the list.

Solution. At each position i below n the entry plus i is at most k, by induction from the first entry. If n exceeded k + 1, the position k + 1 would violate this inequality. The list k, k − 1, down to zero attains k + 1 entries. For the empty list the inequality has no conditions to check. The Lean convention extends a finite list arbitrarily after its last position and takes zero at the initial position for a possible empty witness. □
-/

theorem sharp_height (k : Nat) :
    (∀ x n, DescendsTo x n → x 0 ≤ k → n ≤ k+1) ∧
    (∃ x, DescendsTo x (k+1) ∧ x 0 ≤ k) := by
  constructor
  · intro x n down first
    have cap : ∀ i, i < n → x i + i ≤ k := by
      intro i
      induction i with
      | zero => exact fun _ => first
      | succ i ih =>
        intro h
        have prev := ih (by omega)
        have step := down i h
        omega
    by_cases h : k+1 < n
    · have bad := cap (k+1) h
      omega
    · exact Nat.le_of_not_gt h
  · refine ⟨fun i => k-i, ?_, Nat.le_refl _⟩
    intro i hi
    change k - (i+1) < k - i
    omega

/-!
### Constructing a history from partial solutions

Return to Proposition 16.2. Given a rule that reads only earlier stages, how could one construct a solution without choosing an enumeration of the stages? Listing them in increasing order with a natural-number counter already fails on an order with one stage after all the natural numbers.

We now work in the full universe of predicates. The argument deliberately spends a resource that we have been tracking since Chapter 7. We take the union of all partial solutions. In a restricted second-order universe this union may be unavailable. Following the proof identifies both the benefit and the price of the construction.

Definition 16.6. A patch consists of a domain D of stages and a table X. Whenever j belongs to D, every predecessor of j belongs to D and the jth column of X satisfies the rule. No constraint is placed on a column outside D. A stage is covered if it belongs to the domain of some patch. The union table U has an entry at (j,n) if some patch with j in its domain has that entry.

Why include a domain? An all-zero column is an answer to a problem. A missing column means that a problem has not yet received an answer. One cannot infer from the bits of a column alone which situation holds. The empty domain and a completed empty column could give exactly the same observed table.
-/

def Patch (r : Edges) (F : Rule) (D : Nat → Prop) (X : Ledger) : Prop :=
  ∀ j, D j → (∀ k, r k j → D k) ∧ (∀ n, X j n ↔ F X j n)

def covered (r : Edges) (F : Rule) (j : Nat) : Prop :=
  ∃ D X, Patch r F D X ∧ D j

def combined (r : Edges) (F : Rule) : Ledger :=
  fun j n => ∃ D X, Patch r F D X ∧ D j ∧ X j n

/-!
Lemma 16.7. Assume induction along the relation and dependence only on predecessors. Any two patches agree on their overlap. The union table agrees with every patch on its domain.

Proof. Fix two patches. Induct on j with the conditional statement that if both domains contain j then their jth columns agree. When the condition holds, every predecessor belongs to both domains, so the induction hypothesis gives agreement there. The rule has equivalent answers at j and the patch equations transfer that agreement to the two columns.

A positive entry of a patch on its own domain supplies a witness for membership in the union. Conversely, a positive entry in the union is witnessed by another patch containing that stage. Agreement on the overlap transfers the entry back. This second direction rules out a spurious one in a column that the first patch set to zero. □
-/

theorem patch_overlap {r : Edges} {F : Rule}
    (ind : InductionAlong r) (past : EarlierOnly r F)
    {D E : Nat → Prop} {X Y : Ledger}
    (p : Patch r F D X) (q : Patch r F E Y) :
    ∀ j, D j → E j → ∀ n, X j n ↔ Y j n := by
  apply ind (fun j => D j → E j → ∀ n, X j n ↔ Y j n)
  intro j ih dj ej n
  obtain ⟨dx, eqx⟩ := p j dj
  obtain ⟨ey, eqy⟩ := q j ej
  have a := past X Y j (fun k h => ih k h (dx k h) (ey k h))
  exact (eqx n).trans ((a n).trans (eqy n).symm)

theorem combined_agrees {r : Edges} {F : Rule}
    (ind : InductionAlong r) (past : EarlierOnly r F)
    {D : Nat → Prop} {X : Ledger} (p : Patch r F D X)
    {j : Nat} (dj : D j) (n : Nat) : combined r F j n ↔ X j n := by
  constructor
  · rintro ⟨E, Y, q, ej, h⟩
    exact (patch_overlap ind past q p j ej dj n).mp h
  · exact fun h => ⟨D, X, p, dj, h⟩

/-!
Lemma 16.8. Under the same hypotheses, the union table is a patch on the domain of all covered stages.

Proof. At a covered stage choose a witnessing patch. That very patch witnesses coverage of every predecessor. By Lemma 16.7 its table agrees with the union at those predecessors, so the two inputs give equivalent outputs at the stage in question. The union also agrees with its witness at the stage itself. Passing through the rule equation for that witness gives the required equation for the union. □

The proof chooses a witness after fixing a stage. It makes no simultaneous choice of witnesses for every stage. The union was already specified by an existential condition. This distinction between collecting truth values and collecting witnesses is the reason the proof works so smoothly.
-/

theorem combined_patch {r : Edges} {F : Rule}
    (ind : InductionAlong r) (past : EarlierOnly r F) :
    Patch r F (covered r F) (combined r F) := by
  rintro j ⟨D, X, p, dj⟩
  obtain ⟨closed, eq⟩ := p j dj
  refine ⟨fun k h => ⟨D, X, p, closed k h⟩, ?_⟩
  intro n
  have e := past (combined r F) X j
    (fun k hk => combined_agrees ind past p (closed k hk))
  exact (combined_agrees ind past p dj n).trans
    ((eq n).trans (e n).symm)

/-!
### The missing stage argument

Lemma 16.9. If a patch omits j but covers every predecessor of j, then it extends to a patch containing j. This step needs only the dependence condition.

Proof. Adjoin j to the domain. At j use the column obtained by applying the rule to the old table. Retain all other columns. Every predecessor of an old stage belongs to the old domain, so none is j. Every predecessor of j belongs to the old domain by hypothesis. The new and old tables therefore agree on the predecessors of every stage in the enlarged domain. The rule gives the same answer on either input, which is exactly the equation needed at the new stage and preserves all equations at old ones. □

It is worth isolating the middle assertion. For any included stage, the predecessors lie in the old domain. This is stronger than closure of the enlarged domain. We can use it once to prove closure and again to prove that the rule has received equivalent input.
-/

def adjoinColumn (F : Rule) (X : Ledger) (j : Nat) : Ledger :=
  fun k n => if k = j then F X j n else X k n

theorem patch_step {r : Edges} {F : Rule} (past : EarlierOnly r F)
    {D : Nat → Prop} {X : Ledger} (p : Patch r F D X)
    {j : Nat} (miss : ¬ D j) (ready : ∀ k, r k j → D k) :
    Patch r F (fun k => D k ∨ k = j) (adjoinColumn F X j) := by
  intro k hk
  have before : ∀ i, r i k → D i := by
    rcases hk with old | e
    · exact (p k old).1
    · rw [e]
      exact ready
  refine ⟨fun i h => .inl (before i h), ?_⟩
  intro n
  have same : ∀ i, r i k → ∀ m, adjoinColumn F X j i m ↔ X i m := by
    intro i h m
    have ne : i ≠ j := fun e => miss (e ▸ before i h)
    unfold adjoinColumn
    rw [ite_eq_right ne]
  refine Iff.trans ?_ (past (adjoinColumn F X j) X k same n).symm
  unfold adjoinColumn
  rcases hk with old | e
  · have ne : k ≠ j := fun a => miss (a ▸ old)
    rw [ite_eq_right ne]
    exact (p k old).2 n
  · subst k
    rw [ite_eq_left (show j = j from rfl)]

/-!
Theorem 16.10. In the full universe of predicates, induction along the relation and dependence only on earlier stages imply existence of a history. The history is unique up to agreement on all entries.

Proof. Induct on j to show that it is covered. Suppose all its predecessors are covered. If j were missing, apply Lemma 16.9 to the patch of Lemma 16.8. The new patch would witness coverage of the missing stage, a contradiction. Thus every stage is covered. Lemma 16.8 now supplies the desired equation for the entire union table. Proposition 16.2 gives uniqueness. □
-/

theorem coverage {r : Edges} {F : Rule}
    (ind : InductionAlong r) (past : EarlierOnly r F) :
    ∀ j, covered r F j := by
  apply ind (covered r F)
  intro j ih
  by_cases h : covered r F j
  · exact h
  · exact ⟨_, _, patch_step past (combined_patch ind past) h ih,
      Or.inr rfl⟩

theorem full_history {r : Edges} {F : Rule}
    (ind : InductionAlong r) (past : EarlierOnly r F) :
    ∃ X, Solves F X ∧ ∀ Y, Solves F Y → ∀ j n, X j n ↔ Y j n := by
  have solution : Solves F (combined r F) :=
    fun j => (combined_patch ind past j (coverage ind past j)).2
  exact ⟨combined r F, solution, fun _ y => unique_history ind past solution y⟩

/-!
### The logical cost of the union

In a coded problem with an arithmetical rule, the assertion that D and X form a patch is arithmetical relative to D and X. The assertion that some such D and X contain a particular entry begins with two existential set quantifiers. Even if every equation in the rule is elementary, the union operation can introduce a higher level of quantification than any equation used to define a single column.

This calculation explains why Theorem 16.10 does not establish arithmetical transfinite recursion in RCA₀. One also has to inspect the induction premise. The proof of coverage applies it to a condition about the existence of sets. We used the full induction principle in the ambient logic. In a formal subsystem, availability of the union and legitimacy of the induction step are separate questions.

Exercise 16.11. Let the unique predecessor of j be j + 1. Let a rule copy the predecessor column, so that the answer at (j,n) is the entry at (j + 1,n). Does the dependence condition hold? Determine whether a solution must be unique, and identify a predicate refuting induction along this relation.

Hint. Begin with two constant tables. For induction try a predicate that fails at every stage.

Solution. Agreement on all predecessors includes agreement at j + 1, so the dependence condition holds. The constantly false and constantly true tables both solve the equation, and they disagree at (0,0). Take the predicate false at every stage. Its induction step is valid because the premise would assert false at j + 1. Its universal conclusion is false. The missing ingredient is precisely induction along the relation. □
-/

def backwards : Edges := fun k j => k = j+1
def nextColumn : Rule := fun X j n => X (j+1) n

theorem backwards_dependence : EarlierOnly backwards nextColumn :=
  fun _ _ j h => h (j+1) rfl

theorem backwards_histories :
    Solves nextColumn blank ∧ Solves nextColumn (fun _ _ => True) ∧
    ¬ InductionAlong backwards := by
  refine ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, ?_⟩
  intro h
  exact h (fun _ => False) (fun j ih => ih (j+1) rfl) 0

/-!
## 17. A seminar in proof repair

### Compactness and its hypotheses

The following problems begin with a plausible inference. For each one isolate the first unjustified step. The repaired arguments are short enough to check without turning back to the entire chapter.

Exercise 17.1. An engineer has a deadline M for a test B and a deadline N for a test C. She proposes to wait until both lamps have flashed. Can she give a deadline for that task? Explain why requiring a simultaneous flash changes the problem.

Hint. Build a test of the two histories rather than the two current states. Use different constant flash times for the second question.

Solution. By the larger of M and N each stream already has a witness for each test, so the history test succeeds then. If B flashes only at zero and C only at one, each is bounded but no joint flash occurs. A single stream already demonstrates failure of the simultaneous test. □
-/

theorem history_meeting {B C : Test} {M N : Nat}
    (b : Bounds B M) (c : Bounds C N) :
    Bounds (fun n x => Hit B n x ∧ Hit C n x) (max M N) := by
  intro x
  obtain ⟨i, hi, bi⟩ := b x
  obtain ⟨j, hj, cj⟩ := c x
  exact ⟨max M N, Nat.le_refl _, ⟨i, Nat.le_trans hi (Nat.le_max_left _ _), bi⟩,
    ⟨j, Nat.le_trans hj (Nat.le_max_right _ _), cj⟩⟩

theorem disjoint_times :
    Bounds (fun n _ => n = 0) 0 ∧ Bounds (fun n _ => n = 1) 1 ∧
    ¬ Bar (fun n _ => n = 0 ∧ n = 1) := by
  refine ⟨fun _ => ⟨0, Nat.le_refl _, rfl⟩, fun _ => ⟨1, Nat.le_refl _, rfl⟩, ?_⟩
  intro h
  obtain ⟨n, a, b⟩ := h (fun _ => false)
  omega

/-!
Exercise 17.2. Suppose B and C are local bars with identical first-flash times on every input. Must the original lamps agree at every stage? Determine exactly which histories must agree.

Hint. Compare “some hit by n” with “the least hit is at most n”. For the second part add a redundant flash.

Solution. The least hit is no later than any witness to a hit by n. Conversely the least hit itself witnesses the history whenever it is at most n. Equal first times therefore give identical histories at every deadline. The always-on lamp and a lamp that flashes only at zero have the same first time zero yet disagree at one. Both ignore their inputs, so both are local. □
-/

theorem history_first {B : Test} (bar : Bar B) (x : Stream) (n : Nat) :
    Hit B n x ↔ firstFlash bar x ≤ n := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact Nat.le_trans ((first_spec bar x).2 i h) hi
  · exact fun le => ⟨_, le, (first_spec bar x).1⟩

theorem histories_agree {B C : Test} (b : Bar B) (c : Bar C)
    (e : ∀ x, firstFlash b x = firstFlash c x) (x : Stream) (n : Nat) :
    Hit B n x ↔ Hit C n x := by
  rw [history_first b, history_first c, e]

theorem redundant_flash :
    ∃ B C : Test, Local B ∧ Local C ∧
      (∀ x, B 0 x ∧ C 0 x) ∧ (∀ x, B 1 x ∧ ¬ C 1 x) := by
  exact ⟨fun _ _ => True, fun n _ => n = 0,
    fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl,
    fun _ => ⟨trivial, rfl⟩, fun _ => ⟨trivial, Nat.one_ne_zero⟩⟩

/-!
Exercise 17.3. A proposed simplifier replaces every test P with its core twice. Show that the second application has no effect. Characterize the tests already equal to their core pointwise.

Hint. The last entry of a passing record recovers the current test. Every earlier entry can itself supply a shorter record.

Solution. Every record through n contains the entry at n, so the double core implies the single core. Conversely a record through n restricts to a record through any i at most n. For the characterization, if every successful test supplies a whole record, it supplies each earlier entry. That is downward closure. Conversely downward closure turns a successful test into a full record. No locality is needed for either calculation. □
-/

theorem core_twice (P : Test) (n : Nat) (x : Stream) :
    Core (Core P) n x ↔ Core P n x :=
  ⟨fun h => h n (Nat.le_refl n),
   fun h _ a _ b => h _ (Nat.le_trans b a)⟩

theorem fixed_core (P : Test) :
    (∀ n x, Core P n x ↔ P n x) ↔
      ∀ m n x, m ≤ n → P n x → P m x := by
  constructor
  · exact fun h m n x le p => (h n x).mpr p m le
  · intro down n x
    exact ⟨fun h => h n (Nat.le_refl n), fun p m le => down m n x le p⟩

/-!
Exercise 17.4. Every level of a tree has exactly one word. Does the path obtained from weak König’s lemma depend on which choices the construction makes?

Hint. Compare two alleged paths at position i by looking one level further. Stream representatives may be different beyond that level.

Solution. The depth i + 1 words of both paths are members. By uniqueness they agree on the first i + 1 bits, including bit i. This holds at every i. Function extensionality therefore identifies the streams. The proof of uniqueness assumes only at most one word per level. Existence is a separate use of the hypotheses. □
-/

theorem sole_path {T : Test} (thin : ∀ n x y, T n x → T n y → Agree n x y)
    {x y : Stream} (p : Path T x) (q : Path T y) : x = y := by
  funext i
  exact thin (i+1) x y (p _) (q _) i (Nat.lt_succ_self i)

/-!
### Reports, omissions and deadlines

Exercise 17.5. A referee proposes to replace separation by unique separation. Under incompatibility and existence of a separator, characterize exactly when there is only one separator.

Hint. If no report concerns switch i, edit only that bit. If every switch receives a report, compare two separators one bit at a time.

Solution. For exhaustive reports both separators are forced to agree at each coordinate by the positive or negative request there. If some switch receives neither report, take any separator and change just that switch to the opposite value. No binding request has been changed, so both assignments are separators. They differ at the edited switch. The conclusion also follows without a separate incompatibility premise because existence alone precludes a conflict. □
-/

theorem unique_separator {R S : Ledger} {x : Stream}
    (ok : Separates R S x) :
    (∀ y, Separates R S y → y = x) ↔ TotalRace R S := by
  constructor
  · intro unique i
    apply Classical.byContradiction
    intro neither
    let y := put x i (!(x i))
    have good : Separates R S y := by
      intro j
      by_cases e : j = i
      · subst j
        exact ⟨fun a => (neither (.inl a)).elim,
          fun b => (neither (.inr b)).elim⟩
      · have eq : y j = x j := by simp [y, put, e]
        rw [eq]
        exact ok j
    have bad := congrFun (unique y good) i
    cases e : x i <;> simp [y, put, e] at bad
  · intro total y hy
    funext i
    rcases total i with r | s
    · exact ((hy i).1 r).trans ((ok i).1 r).symm
    · exact ((hy i).2 s).trans ((ok i).2 s).symm

/-!
Exercise 17.6. The rule for settling increasing rows in Chapter 12 gives a separate deadline for every row. Show that for any finite screen there is a single deadline obtained by taking successive maxima. Give a proof that uses the modulus and never asks whether a row has a positive entry.

Hint. Record an upper bound for the values of g on the screen first. Compare each late column to the column indexed by the row’s own deadline.

Solution. For the empty screen use zero. To enlarge a screen by one row take the maximum of the previous bound and the extra value of g. Beyond the resulting bound both compared columns are late for each displayed row. Agreement with the fixed column at g(i) now gives agreement between them by transitivity. Unlike the direct proof of Lemma 14.2, the argument applies to arbitrary settling rows, including rows that change many times. □
-/

def screenBound (g : Clock) : Nat → Nat
  | 0 => 0
  | a+1 => max (screenBound g a) (g a)

theorem screen_dominates (g : Clock) (a i : Nat) (h : i < a) :
    g i ≤ screenBound g a := by
  induction a with
  | zero => exact (Nat.not_lt_zero i h).elim
  | succ a ih =>
    rw [screenBound]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt | rfl
    · exact Nat.le_trans (ih lt) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

theorem common_screen {B : Ledger} {g : Clock} (settle : SettlesRows B g)
    {a b c : Nat} (hb : screenBound g a ≤ b) (hc : screenBound g a ≤ c) :
    Still B a b c := by
  intro i hi
  have e := screen_dominates g a i hi
  exact (settle i b (Nat.le_trans e hb)).symm.trans
    (settle i c (Nat.le_trans e hc))

/-!
Exercise 17.7. If two arbitrary tables have identical projections, must they have the same settling functions? Can they have different limits even when both have limits?

Hint. Compare a single pulse with its cumulative record. Then look at the proposed deadline zero.

Solution. Place the single pulse at row and day zero. Its cumulative record has the same projection by Chapter 12. The pulse is eventually absent everywhere, while the cumulative table remains positive at row zero. The latter is constant in time on every row, so deadline zero works for all rows. It fails for the pulse by comparison with day one. The failure is exactly the loss of monotonicity of the original record. □
-/

theorem pulse_test :
    (∀ i, Seen (ByDay pulse) i ↔ Seen pulse i) ∧
    RowLimit pulse (fun _ => False) ∧
    RowLimit (ByDay pulse) (fun i => i = 0) ∧
    SettlesRows (ByDay pulse) (fun _ => 0) ∧
    ¬ SettlesRows pulse (fun _ => 0) := by
  have e : ∀ i s, ByDay pulse i s ↔ i = 0 := by
    intro i s
    exact ⟨fun ⟨_, _, h⟩ => h.1, fun hi => ⟨0, Nat.zero_le _, hi, rfl⟩⟩
  refine ⟨cumulative_seen pulse, ?_, fun i => ⟨0, fun s _ => e i s⟩,
    fun i s _ => (e i 0).trans (e i s).symm, ?_⟩
  · intro i
    refine ⟨1, ?_⟩
    intro s hs
    exact ⟨fun h => (Nat.ne_of_gt (show 0 < s from hs)) h.2, False.elim⟩
  · intro h
    exact Nat.one_ne_zero ((h 0 1 (by decide)).mp ⟨rfl, rfl⟩).2

/-!
### A final reversal

Exercise 17.8. Suppose an oracle returns a function g such that every positive row of a ledger has some report by g(i). Conversely suppose an oracle gives the exact directory. Derive each output from the other over the base, paying attention to what happens on silent rows.

Hint. One direction is bounded. In the other, decide whether to start a search before you run it.

Solution. From the bound, search through g(i) inclusive. A successful query is sound and the promise gives completeness. From the directory, return zero on a negative answer and otherwise search for the first report. A positive answer guarantees termination, hence a total graph in the base by Δ₁⁰ comprehension. In the Lean version we use least witnesses for positive rows. The bound can be arbitrarily early on a silent row since it is only required to cover actual reports. □
-/

theorem directory_of_bound (R : Ledger) (g : Clock)
    (bound : ∀ i, Seen R i → ByDay R i (g i)) (i : Nat) :
    ByDay R i (g i) ↔ Seen R i :=
  ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, bound i⟩

noncomputable def dayFrom (R : Ledger) (U : Nat → Prop)
    (ok : ∀ i, U i ↔ Seen R i) (i : Nat) : Nat := by
  classical
  exact if h : U i then Classical.choose
    (least_witness (R i) ((ok i).mp h)) else 0

theorem bound_of_directory (R : Ledger) (U : Nat → Prop)
    (ok : ∀ i, U i ↔ Seen R i) (i : Nat) :
    (Seen R i → ByDay R i (dayFrom R U ok i)) ∧
    (¬ U i → dayFrom R U ok i = 0) := by
  unfold dayFrom
  split
  · rename_i h
    have a := Classical.choose_spec (least_witness (R i) ((ok i).mp h))
    exact ⟨fun _ => ⟨_, Nat.le_refl _, a.1⟩, fun no => (no h).elim⟩
  · rename_i h
    exact ⟨fun a => (h ((ok i).mpr a)).elim, fun _ => rfl⟩

/-!
### What the reductions teach

The proof of compactness retains a finite history of failures. The proof of separation keeps a finite history of demands. The projection principle asks for something neither construction supplies automatically, a correct negative verdict on every silent row. The rational convergence argument makes silence detectable by reserving a positive amount of space for a possible future event. The triple coloring makes the same event detectable by fixing two sufficiently informative observations. These are two distinct ways to get a negative certificate.

When comparing a proposed new reversal with these examples, begin by naming the object you hope to recover. If a partial assignment leaves the unmentioned bits free, test separation first. If a unique answer is needed even for an unmentioned bit, look for a projection. Write the input to the mathematical theorem using only the base operations, before taking its solution. A construction that consults the desired directory while building the instance is circular even when its final decoding is flawless.

### Scope of the formal proofs

The stream arguments in Chapters 1 to 6 use a full space of functions. Chapters 7 to 10 include formal proofs for the race criterion, word arithmetic, pruning, separation in both directions for the stream model, the path-to-coloring direction and the logical effect of wiring. The end of Chapter 11 completes the formal graph reduction by using numbered vertices. The formal syntax of comprehension remains outside these proofs.

Chapters 11 to 14 verify the enumeration of pairs, injection and decoding arguments, the family-relative projection equivalence, the tail certificate and the extraction from homogeneous triples. Assembling arithmetical satisfaction sets, constructing a real by grids, the rational weight calculation and the translation to restricted induction are mathematical arguments in prose. Chapters 15 and 16 verify the diagonal contradiction given a reporting relation, existence and uniqueness of a history in the full universe given induction and earlier dependence, and the finite-height calculations. They do not construct the model of computable sets inside Lean or derive the strength of the higher systems. Several illustrative computations and the background classifications are also outside the formal coverage.

### Glossary and reading guide

A bar meets every available stream. A cylinder fixes an initial word. A deadline bounds when a hit must already have occurred. A viable node has extensions arbitrarily far down its tree. A separator includes every positive demand and excludes every negative one. A projection records which rows have any entry. A modulus supplies a stage as a function of the requested precision or row. An ω-model keeps the standard numbers while varying the sets.

Stephen G. Simpson, Subsystems of Second Order Arithmetic, second edition, Cambridge University Press, 2009. Chapters II to IV develop the base theory, arithmetical comprehension and weak König’s lemma. Read Chapters V and VI alongside the distinction between recursion and comprehension in Chapter 16. DOI 10.1017/CBO9780511581007.

Benedict Eastaugh, Reverse Mathematics, Stanford Encyclopedia of Philosophy, Spring 2026 edition. Sections 2 to 4 place the logical language, computable models and the five principal systems in context. Use the discussion of pairs and triples to check which nonimplications need independent results.

William Gasarch and Jeffry Hirst, Reverse Mathematics and Recursive Graph Theory, 1994 preprint, arXiv math/9404206. Compare the representation of a graph there with the explicit naming of the private vertices in Chapter 10.

David Seetapun and Theodore A. Slaman, On the Strength of Ramsey’s Theorem, Notre Dame Journal of Formal Logic 36 (1995), 570–582. The nonimplication for pairs cited in Chapter 14 is an external theorem. DOI 10.1305/ndjfl/1040136917.

Richard A. Shore, “Reverse Mathematics: The Playground of Logic”, Bulletin of Symbolic Logic 16 (2010), 378–402. A perspective on the interaction between ordinary mathematics and model constructions. DOI 10.2178/bsl/1286284559.

For a next project, compare the hypotheses of the finite screen argument with a model in which the screens have no uniform choice of settling stages. The first question to settle is which part of the proof actually asks for that choice. F21, Algorithmic Randomness, provides another setting where the distinction between a finite observation and an infinite path is essential.
-/

end F20
