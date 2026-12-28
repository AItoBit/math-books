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

Example 8.1. The word 010 has successive codes 1, 2, 5, 10. Its sibling 011 has code 11. To test whether 010 has already been marked, inspect 10, 5, 2 and 1. If the marked codes are 5 and 11, the first mark on 010 is at depth two. Testing only code 10 gives the wrong survival verdict.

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

Proof. Use one hub h and terminals v(i). For each pair i,s reserve fresh internal vertices u(i,s) and w(i,s). For a red report join h to u and u to v. For a blue report join h to u, u to w and w to v. Use no other edges. The names are tagged tuples, for example a tag from zero to three followed by a pairing code. Thus an edge test with an internal endpoint determines both i and s. It checks the other name and reads one ledger entry. No direct edge joins hub and terminal.

Take a finite district. Look at the finitely many pairs named by its internal vertices. Complete each corresponding path, if present, even if some of its vertices fall outside the district. Give the hub zero. Give terminal i zero if a selected red report concerns it and one otherwise. Every selected blue report then has terminal one by incompatibility. Color u one and w zero wherever they are needed. Every district edge lies on one of these completed paths, so restriction gives a valid finite coloring. The search for selected reports is bounded by the list of district vertices.

A global coloring now exists. Put i in the separator precisely when v(i) has the same color as h. Two successive changes restore the hub color, and three changes reverse it. Every red request is therefore accepted and every blue one rejected. The separator is defined by comparing two bits of a given set, which is bounded comprehension. □

Figure 2. An even path forces equal endpoint colors and an odd path forces different ones. Internal vertices are private to a report. Color names may be exchanged simultaneously.

The formal argument below checks the parity calculation and the extraction from a coloring indexed by named vertices. The construction of the number coding and the extension of finite districts above remain separate obligations.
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
    rw [a, b, if_pos hs]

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
## 12. When a sequence of sets settles

### Two ways to ask for the limit

At the end of day s write down the set of all items seen so far. On each row the display changes at most once. Even if we can prove this separately for every row, do we have the final display as a set?

Definition 12.1. A table B(i,s) is increasing if an entry true on day s remains true on all later days. A limit set U agrees eventually with each row. For every i there must exist a stage n such that for all s at least n, B(i,s) is equivalent to membership of i in U. A modulus assigns such a stage to each i. A single common stage would be a much stronger request.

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

Theorem 13.1. Over RCA₀, every increasing sequence of rationals in the unit interval having a real limit is equivalent, as a universal principle, to ACA₀. Increasing here allows equality. The limit assertion includes convergence and requires no rate as part of its output.

### The upper bound by a rational grid

Proof of the forward application of ACA₀. Given a sequence a(s), use arithmetical comprehension to record, for every k and every j from zero to 2 to the power k, whether some term is at least j divided by 2 to the power k. Take the greatest successful j at each precision and let q(k) be the corresponding grid point. Zero always succeeds. A term reaches q(k). All terms are below q(k) plus one grid width, by maximality or by the original bound when the top grid point is reached.

For any two precisions a term reaching either lower endpoint must obey the upper bound from the other precision. Hence the endpoints differ by at most the larger mesh width. These inequalities give a real code. From the first term reaching q(k), every subsequent term lies between q(k) and q(k) plus one mesh width. The coded real lies in the same closed interval by the inequalities at arbitrarily fine precisions. Given an error tolerance choose a smaller mesh. This proves convergence. □

Example 13.2. For a(s) equal to one minus 2 to the power −s, the grid of width one eighth has greatest reached point seven eighths. The value one is an upper bound that no term reaches. Using “greatest reached” rather than “greatest possible upper bound” is essential here.

### The reverse direction by a tail estimate

Proof of the reversal. Given a ledger R, let the weight of row i be w(i) = 1 / 2 to the power (i + 1). At stage s sum the weights of rows i at most s for which a dot has appeared by day s. There are no repeated contributions from a row. Each partial sum is a rational computed by a bounded rectangle search. The sequence is increasing, and the sum of the first s + 1 weights is one minus 2 to the power −(s + 1). This identity follows from the initial half and the fact that the next weight halves the remaining gap.

Assume the sequence has a real limit x. To decide row i, search for s at least i with x strictly less than a(s) + w(i). Convergence ensures success. The comparison has a finite rational witness, so a search over pairs of stage and precision terminates. Check row i up to the successful stage. If no dot is found, a future dot would add at least w(i) to a(s). An increasing sequence cannot exceed its limit. Indeed any positive excess would persist forever, violating convergence with a tolerance less than that excess. This contradiction certifies the negative answer.

For a precise comprehension audit, a dot at some day is a positive existential certificate. A successful stage with no dot by then, together with the precision witness, is a negative existential certificate. Exactly one exists by the preceding argument. Lemma 7.1 and Δ₁⁰ comprehension now give the projection. Theorem 11.2 finishes the reversal. □

Figure 4. A certified upper estimate below a(s) + w(i) blocks a new contribution of weight w(i). Equality at the upper endpoint would still permit the contribution.

### The margin in numbers

Take row 2, of weight one eighth. Suppose a(5) is five eighths and q(6) is forty-five sixty-fourths. The error allowance is one sixty-fourth. The upper estimate is forty-six sixty-fourths, while the threshold is forty-eight sixty-fourths. If row 2 has not appeared by day five, it cannot appear later. With estimate forty-eight sixty-fourths the strict certificate would be lost. One must continue searching.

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

Example 14.1. Suppose row 0 first changes at day 7, row 1 never changes, and row 2 first changes at day 9. Triple (2,5,8) is black because of row 0. Triple (2,8,10) is white because row 2 lies just outside its screen. Triple (3,8,10) is black. A wider view changes the verdict even on the same time interval.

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

The Lean proof treats a color as a proposition P. Homogeneity asserts that each comparison is equivalent to P. The first proof produces a term of P. The second can then use it at any three chosen indices. The last declaration makes the search for the first two members explicit through a supplied successor operation.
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

end F20
