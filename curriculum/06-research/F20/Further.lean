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

end F20
