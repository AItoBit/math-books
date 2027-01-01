import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D26

/-!
# Fine-Grained Complexity

Research study edition · 2026

Fine-grained complexity asks how much an algorithm can improve a specific
running-time bound. A quadratic algorithm and a nearly quadratic algorithm
can have very different consequences when a reduction transfers their costs
to another problem. This volume begins with explicit finite models, where
the accounting can be checked exactly.

This is the first part of the planned research volume. Its formal statements
cover the finite models below. General conditional lower bounds, randomized
reductions and machine models require further development. The working
edition has not undergone independent peer review.

The code uses Lean 4.36.0 and Std. Each chapter pairs an explanation with
checked statements. Exercises include their solutions as named theorems.
-/

/-!
# 1. Counting work

Consider a loop that compares each unordered pair of distinct positions.
When a new position is appended, it creates exactly as many comparisons as
there were previous positions. The resulting recurrence has the triangular
numbers as its solution. Counting ordered pairs gives a different constant.
These constants matter in exact cost models, even when both costs grow
quadratically.

We use natural numbers, so division is avoided in the main identity. The
equation says that twice the comparison count is n(n−1).

Exercise 1. Compute the number of comparisons for five positions. The
recurrence gives 0, 0, 1, 3, 6, 10. The solution is checked below.
-/

def pairs : Nat → Nat
  | 0 => 0
  | n + 1 => pairs n + n

theorem pairs_zero : pairs 0 = 0 := rfl

theorem pairs_step (n : Nat) : pairs (n + 1) = pairs n + n := rfl

theorem twice_pairs (n : Nat) : 2 * pairs n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => decide
    | succ k =>
      change 2 * pairs (k + 1) = (k + 1) * k at ih
      change 2 * (pairs (k + 1) + (k + 1)) = (k + 1 + 1) * (k + 1)
      rw [Nat.mul_add, ih]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem exercise_pairs : pairs 5 = 10 := by decide

/-!
# 2. Composing cost bounds

A reduction may call a target solver several times. If there are k calls,
each of cost at most b, the sum is at most kb. The overhead for constructing
the instances must be added separately. A list of costs represents one
particular run, so a uniform worst-case bound needs a hypothesis about every
run that can occur.

Exercise 2. Three calls cost at most 7 each. With overhead 4, the total is at
most 25. The list bound proves the general statement first.
-/

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem total_append (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

theorem total_bound (xs : List Nat) (b : Nat)
    (h : ∀ x ∈ xs, x ≤ b) : total xs ≤ xs.length * b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx : x ≤ b := h x (by simp)
    have ht : ∀ y ∈ xs, y ≤ b := by
      intro y hy
      exact h y (by simp [hy])
    have hi := ih ht
    simp only [total, List.length_cons, Nat.succ_mul]
    omega

theorem exercise_overhead : 4 + total [7, 7, 7] = 25 := by decide

/-!
# 3. Padding and exponents

Suppose an input of size n is transformed into an instance of size at most
n^c. A target algorithm using at most m^d steps then takes at most n^(cd)
steps on the transformed instance. This elementary calculation is the core
of many exponent transfers. A fine-grained reduction also tracks the
improvement in the exponent and the cost of constructing the instances.

For example, a quadratic blowup followed by a cubic solver gives a sixth
power bound. This estimate alone says nothing about a solver that is only
slightly faster than cubic on a different input distribution.

Exercise 3. A fourth-power solver on a square-sized instance gives an
eighth-power bound.
-/

theorem power_transfer (n m c d : Nat) (h : m ≤ n ^ c) :
    m ^ d ≤ n ^ (c * d) := by
  calc
    m ^ d ≤ (n ^ c) ^ d := Nat.pow_le_pow_left h d
    _ = n ^ (c * d) := (Nat.pow_mul n c d).symm

theorem exercise_power (n : Nat) : (n ^ 2) ^ 4 = n ^ 8 := by
  rw [← Nat.pow_mul]

/-!
# 4. Orthogonal vectors

For Boolean vectors, the dot product counts positions where both bits are
true. Orthogonality means the count is zero. In the list model below, a
missing coordinate is treated as false. Applications to Orthogonal Vectors
require equal dimensions, which must be checked at the interface.

Two vectors are orthogonal precisely when no coordinate contributes one.
Swapping the vectors preserves the count. The proof follows the lists and
checks the four possible pairs of bits.

Exercise 4. The vectors 101 and 010 are orthogonal. Their dot product is
zero. The vectors 101 and 011 have dot product one.
-/

def dot : List Bool → List Bool → Nat
  | a :: xs, b :: ys => (if a && b then 1 else 0) + dot xs ys
  | _, _ => 0

theorem dot_nil_left (ys : List Bool) : dot [] ys = 0 := rfl

theorem dot_nil_right (xs : List Bool) : dot xs [] = 0 := by
  cases xs <;> rfl

theorem dot_comm (xs ys : List Bool) : dot xs ys = dot ys xs := by
  induction xs generalizing ys with
  | nil => simp [dot_nil_left, dot_nil_right]
  | cons a xs ih =>
    cases ys with
    | nil => simp [dot_nil_left, dot_nil_right]
    | cons b ys => cases a <;> cases b <;> simp [dot, ih]

theorem dot_cons_zero (xs ys : List Bool) :
    dot (true :: xs) (false :: ys) = dot xs ys := by simp [dot]

theorem dot_cons_one (xs ys : List Bool) :
    dot (true :: xs) (true :: ys) = 1 + dot xs ys := by simp [dot]

theorem exercise_orthogonal : dot [true, false, true] [false, true, false] = 0 := by decide

theorem exercise_overlap : dot [true, false, true] [false, true, true] = 1 := by decide

/-!
# 5. Searching pairs

The direct Orthogonal Vectors algorithm tests the Cartesian product of two
families. It can stop after finding a witness. If no witness exists, it must
inspect every pair in the worst case. The cost of one dot product is bounded
by the shorter list length in our model.

We first count all pairs independently of the values. A product of lists
contains one entry for each ordered pair of positions, including repeated
values. Duplicates therefore affect the cost.

Exercise 5. Families of sizes two and three produce six pairs.
-/

def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

theorem cross_length {α β : Type} (xs : List α) (ys : List β) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    simp only [cross, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul] at *
    omega

def hasOrthogonal (xs ys : List (List Bool)) : Bool :=
  (cross xs ys).any fun p => dot p.1 p.2 == 0

theorem search_sound (xs ys : List (List Bool))
    (h : hasOrthogonal xs ys = true) :
    ∃ p ∈ cross xs ys, dot p.1 p.2 = 0 := by
  simp only [hasOrthogonal, List.any_eq_true, beq_iff_eq] at h
  exact h

theorem exercise_cross : (cross [1, 2] [3, 4, 5]).length = 6 := by decide

/-!
# 6. Min-plus relaxation

All-pairs shortest paths can be expressed using a distance table. Here we
work with a finite complete directed graph whose weights are natural numbers.
The candidate route from i to j through k has weight d(i,k)+d(k,j).
Relaxation takes the smaller of this candidate and the current value.

The model has no negative weights or unreachable vertices. In the more general
problem one must represent infinity and account for negative cycles. Those
extensions are not assumed by the statements below.

Exercise 6. A direct edge of weight 12 can be improved by edges of weights
4 and 5. The relaxed value is 9.
-/

def relax (direct first second : Nat) : Nat := min direct (first + second)

theorem relax_le_direct (d a b : Nat) : relax d a b ≤ d := Nat.min_le_left _ _

theorem relax_le_via (d a b : Nat) : relax d a b ≤ a + b := Nat.min_le_right _ _

theorem relax_eq_direct (d a b : Nat) (h : d ≤ a + b) : relax d a b = d := by
  exact Nat.min_eq_left h

theorem relax_eq_via (d a b : Nat) (h : a + b ≤ d) : relax d a b = a + b := by
  exact Nat.min_eq_right h

theorem relax_greatest (d a b z : Nat) (hd : z ≤ d) (hv : z ≤ a + b) :
    z ≤ relax d a b := Nat.le_min.mpr ⟨hd, hv⟩

theorem exercise_relax : relax 12 4 5 = 9 := by decide

/-!
# 7. A pivot update

A pivot update applies relaxation to every ordered pair using one fixed
intermediate vertex. The function below reads all values from the old table.
An in-place implementation needs a separate argument showing that its update
order has the intended effect.

Each pivot can only decrease a table entry. If the old table already obeys
the triangle inequality for that pivot, every entry is unchanged. The two
facts give a simple invariant for a sequence of pivots.

Exercise 7. If the direct distance is at most the sum through the pivot,
explain why the update leaves that entry unchanged. The theorem below gives
the pointwise argument.
-/

abbrev Table := Nat → Nat → Nat

def pivot (d : Table) (k : Nat) : Table :=
  fun i j => relax (d i j) (d i k) (d k j)

theorem pivot_decreases (d : Table) (k i j : Nat) : pivot d k i j ≤ d i j :=
  relax_le_direct _ _ _

theorem pivot_fixed (d : Table) (k : Nat)
    (h : ∀ i j, d i j ≤ d i k + d k j) (i j : Nat) :
    pivot d k i j = d i j := relax_eq_direct _ _ _ (h i j)

def pivots (d : Table) : List Nat → Table
  | [] => d
  | k :: ks => pivots (pivot d k) ks

theorem pivots_decrease (ks : List Nat) (d : Table) (i j : Nat) :
    pivots d ks i j ≤ d i j := by
  induction ks generalizing d with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    exact Nat.le_trans (ih (pivot d k)) (pivot_decreases d k i j)

/-!
# 8. Witnesses for routes

An upper bound is useful only if its meaning is clear. A route witness records
the edges used to obtain a weight. Concatenating two routes adds their
weights. This lets us prove that a relaxation selects a realizable route when
the three input entries already have witnesses.

The edge relation is an assumption on the graph. The empty route has weight
zero. The constructor for a single edge allows any weight certified by the
relation.

Exercise 8. Two certified edges of weights a and b give a route of weight
a+b. Use the concatenation theorem with two edge witnesses.
-/

inductive Route (edge : Nat → Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | empty (i : Nat) : Route edge i i 0
  | single {i j w : Nat} : edge i j w → Route edge i j w
  | join {i k j a b : Nat} : Route edge i k a → Route edge k j b → Route edge i j (a + b)

theorem relax_route (edge : Nat → Nat → Nat → Prop) (i k j d a b : Nat)
    (hd : Route edge i j d) (ha : Route edge i k a) (hb : Route edge k j b) :
    Route edge i j (relax d a b) := by
  by_cases h : d ≤ a + b
  · rw [relax_eq_direct _ _ _ h]
    exact hd
  · have hv : a + b ≤ d := by omega
    rw [relax_eq_via _ _ _ hv]
    exact Route.join ha hb

theorem exercise_route (edge : Nat → Nat → Nat → Prop) (i k j a b : Nat)
    (ha : edge i k a) (hb : edge k j b) : Route edge i j (a + b) :=
  Route.join (Route.single ha) (Route.single hb)

/-!
# 9. Composition of reductions

A reduction consists of a transformation and a proof that the answer is
preserved. Two such transformations compose. The size bound composes too,
provided the outer bound is monotone in the intermediate size.

The abstraction here deliberately separates the correctness statement from
runtime accounting. A polynomial size bound by itself is insufficient to
show that the transformation is fast enough for a fine-grained reduction.

Exercise 9. If the first transformation squares size and the second cubes
it, the composite size is at most the sixth power of the original size.
-/

structure Reduction (α β : Type) (P : α → Prop) (Q : β → Prop) where
  map : α → β
  correct : ∀ x, P x ↔ Q (map x)

def compose {α β γ : Type} {P : α → Prop} {Q : β → Prop} {R : γ → Prop}
    (f : Reduction α β P Q) (g : Reduction β γ Q R) : Reduction α γ P R where
  map := fun x => g.map (f.map x)
  correct := fun x => (f.correct x).trans (g.correct (f.map x))

theorem compose_answer {α β γ : Type} {P : α → Prop} {Q : β → Prop} {R : γ → Prop}
    (f : Reduction α β P Q) (g : Reduction β γ Q R) (x : α) :
    P x ↔ R (g.map (f.map x)) := (compose f g).correct x

theorem exercise_size (n m t : Nat) (hm : m ≤ n ^ 2) (ht : t ≤ m ^ 3) :
    t ≤ n ^ 6 := by
  exact Nat.le_trans ht (power_transfer n m 2 3 hm)

/-!
# 10. Reading conditional claims

A conditional lower bound starts from a hypothesis about a source problem.
To transfer it, an alleged faster target algorithm must produce a source
algorithm that violates the hypothesis. Correctness, input size, overhead and
the computational model all enter the argument.

The final examples formalize the logical step of a contradiction. They do not
prove SETH or the Orthogonal Vectors conjecture. In particular, a finite
experiment cannot establish an asymptotic conjecture.

Exercise 10. If every fast target solver induces a forbidden source solver,
then no fast target solver exists. The proof is implication composition with
the stated hypothesis.
-/

theorem transfer_obstruction (FastTarget FastSource : Prop)
    (reduce : FastTarget → FastSource) (blocked : ¬ FastSource) : ¬ FastTarget :=
  fun h => blocked (reduce h)

theorem exercise_contradiction (A B : Prop) (h : A → B) (no : ¬ B) : ¬ A :=
  transfer_obstruction A B h no

/-!
# 11. Splitting coordinates

When vectors are divided into aligned blocks, their dot product is the sum
of the block products. Alignment matters. If one prefix is shorter, the
concatenation can pair a suffix coordinate with a prefix coordinate.
The equal-length hypothesis below prevents that shift.

Exercise 11. Split 1011 and 0101 after two bits. The first block contributes
zero and the second contributes one. The total is one.
-/

theorem dot_append (xs ys us vs : List Bool) (h : xs.length = ys.length) :
    dot (xs ++ us) (ys ++ vs) = dot xs ys + dot us vs := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys
    simp [dot]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have ht : xs.length = ys.length := Nat.succ.inj h
      simp only [List.cons_append, dot, ih ys ht, Nat.add_assoc]

theorem exercise_split :
    dot [true, false, true, true] [false, true, false, true] = 1 := by decide

theorem orthogonal_append (xs ys us vs : List Bool) (h : xs.length = ys.length) :
    dot (xs ++ us) (ys ++ vs) = 0 ↔ dot xs ys = 0 ∧ dot us vs = 0 := by
  rw [dot_append xs ys us vs h]
  omega

/-!
# 12. Splitting a Boolean clause

In the split-and-list approach to satisfiability, divide the variables into
two groups. For each partial assignment, record which clauses it already
satisfies. A clause is satisfied by the combined assignment when at least
one of the two records marks it. Equivalently, the vectors of *unsatisfied*
clauses have no common true coordinate.

Here a record is a Boolean at one clause. A false value means the partial
assignment has not satisfied that clause. The theorem is the local truth
table used in the reduction. To obtain a full SAT reduction, records must
be constructed consistently from the same formula.

Exercise 12. If both halves fail a clause, their unsatisfied indicators
overlap. If either half succeeds, the indicators do not overlap.
-/

def missed (satisfied : Bool) : Bool := !satisfied

theorem clause_covered (a b : Bool) :
    (a || b) = true ↔ dot [missed a] [missed b] = 0 := by
  cases a <;> cases b <;> decide

theorem clause_uncovered (a b : Bool) :
    (a || b) = false ↔ dot [missed a] [missed b] = 1 := by
  cases a <;> cases b <;> decide

theorem exercise_clause : dot [missed false] [missed true] = 0 := by decide

/-!
# 13. Enumerating partial assignments

An assignment to n Boolean variables is a list of n bits. The recursive
enumerator prefixes each shorter assignment with both possible bits.
Its output length doubles at every step. This counts assignments with
multiplicity, so the count remains correct even without a distinctness proof.

Exercise 13. Three variables have eight assignments. Splitting six variables
into two groups of three gives two lists of eight assignments each.
-/

def assignments : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (assignments n).map (false :: ·) ++ (assignments n).map (true :: ·)

theorem assignments_count (n : Nat) : (assignments n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [assignments, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem assignment_length (n : Nat) (xs : List Bool) (h : xs ∈ assignments n) :
    xs.length = n := by
  induction n generalizing xs with
  | zero =>
    have hx : xs = [] := by simpa [assignments] using h
    subst xs
    rfl
  | succ n ih =>
    simp only [assignments, List.mem_append, List.mem_map] at h
    rcases h with ⟨ys, hy, he⟩ | ⟨ys, hy, he⟩
    · subst xs
      simp [ih ys hy]
    · subst xs
      simp [ih ys hy]

theorem exercise_assignments : (assignments 3).length = 8 := by decide

/-!
# 14. Completeness of enumeration

The enumerator contains every list of the requested length. Together with
the preceding length theorem this identifies exactly which bit strings it
represents. The proof removes the first bit and invokes the induction
hypothesis on the tail.

Exercise 14. Show that the empty assignment occurs in the enumeration for
zero variables and that a leading true bit selects the second half.
-/

theorem assignment_complete (xs : List Bool) : xs ∈ assignments xs.length := by
  induction xs with
  | nil => simp [assignments]
  | cons b xs ih =>
    cases b with
    | false =>
      apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨xs, ih, rfl⟩)
    | true =>
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨xs, ih, rfl⟩)

theorem exercise_complete : [true, false] ∈ assignments 2 := by decide

/-!
# 15. The cost of the split

For 2n variables, enumerating all assignments gives 2^(2n) candidates.
Each half has 2^n candidates. Testing every pair still gives 2^(2n)
tests. A faster orthogonal-vectors algorithm is useful precisely because it
can avoid this exhaustive product in suitable dimensions.

The identities below are exact counts. They exclude the work of constructing
the clause records and the cost of representing a vector.

Exercise 15. For n = 4, each half has 16 assignments and the product has 256.
-/

theorem split_count (n : Nat) :
    (cross (assignments n) (assignments n)).length = 2 ^ (n + n) := by
  rw [cross_length, assignments_count, Nat.pow_add]

theorem exercise_split_count :
    (cross (assignments 4) (assignments 4)).length = 256 := by
  rw [split_count]

/-!
# 16. Early stopping and worst-case work

An early-stopping search visits a list until the first successful test.
We count predicate evaluations, including the successful one. A search
never examines more positions than the list contains. If every test fails,
it examines all positions.

Exercise 16. Searching false, true, false uses two tests. Searching three
false values uses three tests.
-/

def searchCost (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => if p x then 1 else 1 + searchCost p xs

theorem search_cost_bound (p : α → Bool) (xs : List α) :
    searchCost p xs ≤ xs.length := by
  induction xs with
  | nil => simp [searchCost]
  | cons x xs ih =>
    cases h : p x <;> simp [searchCost, h] <;> omega

theorem search_cost_all_false (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = false) : searchCost p xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, p y = false := by
      intro y hy
      exact h y (by simp [hy])
    simp [searchCost, hx, ih ht, Nat.add_comm]

theorem exercise_stop : searchCost id [false, true, false] = 2 := by decide

/-!
# 17. Distinguishing inputs

An algorithm that sees only queried entries cannot distinguish two inputs
that agree on those entries. This observation is the basis of many
adversary arguments. The transcript here is a fixed list of query indices.
For adaptive algorithms one also needs to show that equal answers force
the same next query.

Exercise 17. Two arrays that agree at positions 0 and 2 give the same
transcript for the query sequence 2, 0, 2.
-/

def transcript (a : Nat → Bool) (queries : List Nat) : List Bool := queries.map a

theorem transcript_agree (a b : Nat → Bool) (qs : List Nat)
    (h : ∀ i ∈ qs, a i = b i) : transcript a qs = transcript b qs := by
  induction qs with
  | nil => rfl
  | cons i qs ih =>
    have hi := h i (by simp)
    have ht : ∀ j ∈ qs, a j = b j := by
      intro j hj
      exact h j (by simp [hj])
    simp only [transcript, List.map_cons]
    rw [hi]
    exact congrArg (List.cons (b i)) (ih ht)

theorem exercise_transcript (a b : Nat → Bool)
    (h0 : a 0 = b 0) (h2 : a 2 = b 2) :
    transcript a [2, 0, 2] = transcript b [2, 0, 2] := by
  simp [transcript, h0, h2]

/-!
# 18. Sparse witnesses

An existential search can be answered positively by a single witness.
An answer of no requires ruling out every candidate. We express both
directions for a finite Boolean predicate. This is a correctness fact,
independent of how many tests the implementation uses.

Exercise 18. A list containing true has a true witness. An empty list
has none.
-/

theorem search_complete (xs ys : List (List Bool))
    (h : ∃ p ∈ cross xs ys, dot p.1 p.2 = 0) : hasOrthogonal xs ys = true := by
  simpa only [hasOrthogonal, List.any_eq_true, beq_iff_eq] using h

theorem search_negative (xs ys : List (List Bool)) :
    hasOrthogonal xs ys = false ↔ ∀ p ∈ cross xs ys, dot p.1 p.2 ≠ 0 := by
  constructor
  · intro h p hp hz
    have ht := search_complete xs ys ⟨p, hp, hz⟩
    rw [h] at ht
    contradiction
  · intro h
    cases he : hasOrthogonal xs ys with
    | false => rfl
    | true =>
      rcases search_sound xs ys he with ⟨p, hp, hz⟩
      exact False.elim (h p hp hz)

theorem exercise_empty_search (ys : List (List Bool)) :
    hasOrthogonal [] ys = false := rfl

/-!
# 19. Reduction invariants

A chain of reductions preserves the answer. If each stage carries an
explicit size bound, those bounds can be substituted into one another.
For nonnegative integer sizes, powers are monotone in the base.

An exponent improvement in an asymptotic algorithm requires more than this
identity. One must control the number of instances, the construction time,
the computational model and any dependence on the improvement parameter.

Exercise 19. A size-square transformation followed by a size-cube
transformation produces a size bound of n^6.
-/

theorem chain_size (n a b c x y z : Nat)
    (hx : x ≤ n ^ a) (hy : y ≤ x ^ b) (hz : z ≤ y ^ c) :
    z ≤ n ^ (a * b * c) := by
  have hxy := power_transfer n x a b hx
  have hy' : y ≤ n ^ (a * b) := Nat.le_trans hy hxy
  exact Nat.le_trans hz (power_transfer n y (a * b) c hy')

theorem exercise_chain (n : Nat) : (n ^ 2) ^ 3 = n ^ 6 := by
  rw [← Nat.pow_mul]

/-!
# 20. Reading a conditional lower bound

Suppose a conjecture excludes a solver with a particular exponent. A
reduction can transfer that exclusion only when a solver with the proposed
target exponent would imply the forbidden source solver. The proposition
below makes this quantifier structure explicit. It is a logical lemma,
not a proof of any unproven complexity conjecture.

Exercise 20. If every positive improvement on the target gives some
positive improvement on the source, and the source has none, the target has
none. The witness improvement may depend on the target improvement.
-/

theorem transfer_improvements (Target Source : Nat → Prop)
    (reduce : ∀ e, Target e → ∃ d, Source d)
    (blocked : ¬ ∃ d, Source d) : ¬ ∃ e, Target e := by
  intro h
  rcases h with ⟨e, he⟩
  exact blocked (reduce e he)

theorem exercise_transfer (A B : Nat → Prop)
    (h : ∀ e, A e → B e) (no : ¬ ∃ e, B e) : ¬ ∃ e, A e := by
  intro ha
  rcases ha with ⟨e, he⟩
  exact no ⟨e, h e he⟩

end D26
