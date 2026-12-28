import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Reverse Mathematics

A machine reads one bit at a time. Every possible input eventually makes its lamp flash. Can an engineer put a single deadline on the first flash, before seeing any of the input?

There is a trap in this question. The flash may be brief. It might occur only at the first step on some inputs and only at the third step on others. A deadline must record what has happened so far. Looking at the lamp when the clock runs out can lose the evidence.

We shall translate the deadline problem into a question about paths in a binary tree. Then we shall reverse the translation. Finally we shall prove the path principle from stronger resources and identify exactly where those resources enter. This order matters. A proof that quietly used the stronger argument at the outset would obscure what the two problems have in common.

The reader needs induction on natural numbers, functions, and the meanings of “for all” and “there exists”. We work with ordinary classical reasoning. The Lean declarations give a second reading of the arguments. No knowledge of the programming language is needed to follow the text.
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

A tempting rule picks the child ending in 0 whenever that child occurs in the tree. To see the flaw, take the tree of all words consisting only of ones, together with the word 0 of length one. The empty word has both children. The rule immediately chooses a dead end.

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

Once this theorem is in hand, both the deadline and the finite subcover conclusions follow immediately by the earlier reductions.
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

Proof. Transfer a passing record at depth n from x to y one requirement at a time. The requirement at i ≤ n is local at i, and agreement at n implies agreement at i. For downward closure simply keep a shorter record. Finally, the record through n contains the original requirement at n. Conversely, passing all requirements clearly gives a record through every n.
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

A reversal is informative only relative to the resources allowed in the proof. In the usual language of second-order arithmetic, one sort of variable ranges over natural numbers and another over sets of natural numbers. Finite words have number codes. A tree can be given by the set of codes of its members. A stream can be given by the set of positions at which its bit is one. A base theory specifies which numbers and sets one may construct and which induction arguments one may use.

The usual base theory RCA₀ includes restricted induction and a comprehension principle for predicates admitting suitably equivalent existential and universal arithmetical descriptions with bounded matrices. Comprehension is the step from a condition on numbers to the existence of the set of all numbers satisfying it. One asks whether the base theory can prove each translation, including the existence of every set it uses.

For a concrete comparison, give the empty word code one. Give the children of code c the codes 2c and 2c + 1. Reading a word after a leading binary one gives exactly this rule. Deleting the final bit is division by two rounded down. If membership in the original tree of words is supplied by a set of codes, membership in Core can be tested by querying only the current code and its finitely many ancestors. The viability test in Chapter 4, by contrast, quantifies over arbitrarily great depths. The same finite search does not decide it.

The formal results in this volume use predicates on streams in Lean. Locality places a restriction on their values. It does not turn all such predicates into sets of number codes in a weak theory. In particular the display test of Chapter 5 and the classical choice of representatives require a fresh analysis when the language changes. No proof of equivalence over RCA₀ or of a separation between theories is claimed here.

### Reading further

Stephen G. Simpson, Subsystems of Second Order Arithmetic, second edition, Cambridge University Press, 2009. Chapter II develops recursive comprehension. Chapter IV treats weak König’s lemma. Compare the coded trees in that setting with the extension-based representation here. A useful first question when reading a reversal is which newly defined set has to exist before the next inference can even be stated.
-/

end F20
