import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace F18

/-!
# O-Minimality and Diophantine Geometry

A line of ink can touch every vertical line just once and still pass
through many rational points. Consider the arc y = x² for 0 ≤ x ≤ 1.
Where should we look for its rational points? Can a finite search
certify that it has found every point below a given height?

Our first tool will be a restriction on the shapes that can appear
along a line. Our second will be a way to measure the arithmetic
complexity of a point. A useful distinction will emerge. The set of
parameters may be a single interval even when the number of points
visible at different heights changes in sharp jumps.

## Preface and prerequisites

This research course joins three subjects. Use F8, Model Theory, for
formulas with parameters and their projections. G7, Algebraic Varieties,
supplies polynomial zero sets, dimension and the language of the Zariski
topology. T7, Modular Forms, becomes essential in Chapters 22 and 25.
We also use linear algebra, the ordinary calculus of one real variable
and, in the final applications, basic field theory and complex analysis.

Read Chapters 1 to 4 as a single problem. Start with a colored line and
end with a curve that defeats a proposed bound. Chapters 5 to 10 supply
the arithmetic and order tools. Chapters 11 to 14 build the geometric
vocabulary for 19, 20 and 23. Chapters 15 to 18 develop small determinants
before the general argument. The arithmetic applications in 21 and 22
can be read after 20 if the higher-dimensional theorem in 23 is accepted.
Chapters 24 to 26 examine the limitations of projection and counting.

For independent study, reconstruct one proof per sitting and try each
exercise before reading its solution. A short seminar can follow
2, 3, 10, 15 and 17 to 20. A logic seminar can instead take 1, 8, 9,
11 to 14 and 23. For a computational project, compare 5, 7 and 16.
For formal study, read the statement of each theorem before its tactic
script. Write down exactly what its hypotheses supply. In the later
chapters several scripts check a discrete step of a larger proof.
The remaining geometry and analysis are explicitly distinguished.

## Notation and proof conventions

Natural numbers include zero. We use p/q with positive q, and on
the unit interval we use nonnegative p. The symbols T and N usually
bound height and denominator respectively. A superscript or a caret
denotes exponentiation. In prose, Xtr denotes the transcendental
part of X. In code, x.1 and x.2 select the two entries of a pair.

An implication points from a hypothesis to its consequence. A
double arrow requires both directions. The Lean command intro
introduces a variable or assumption. The command obtain unpacks
evidence, rw substitutes an equality, and exact supplies a proof
of the current goal. The tactic omega handles linear arithmetic
on integers and natural numbers. The command decide evaluates a
decidable proposition in the kernel. All code uses the standard
library of Lean 4.36.0. The geometric theorems cited as inputs are
outside the current formal development.

## 1. What can happen near the end of a line?

### A test with a moving observer

Paint some points of the real line blue. An observer reads the colours
at times 0, 1, 2, ... while moving to the right. The observer can
pause or jump. If the blue set is a single interval, a record of
blue, white, blue in that order is impossible. The middle position
lies between the other two.

Call a subset of an ordered set convex when it contains every point
between any two of its members. This use of convexity needs only order.
Empty sets, singletons and intervals with any choice of endpoints are
convex. Two separated intervals need not have convex union.

A structure on the ordered real line specifies the functions and
relations allowed in a formula, along with the order. A set is
definable if a formula describes membership. We allow real parameters
and quantification over the whole line. An expansion of the ordered
real field is o-minimal if every definable subset of the line is a
finite union of points and intervals. This is a condition on all
formulas, including formulas with quantifiers.

For the next argument, knowing that our particular set is a finite
union of convex pieces suffices. We represent a subset by its
membership predicate. A finite decomposition begins with the empty
predicate and adjoins one convex piece at a time. Neither disjointness
nor an ordering of the pieces is required.
-/

def Convex {X : Type} [LE X] (S : X → Prop) : Prop :=
  ∀ ⦃x y z : X⦄, x ≤ y → y ≤ z → S x → S z → S y

inductive Pieces {X : Type} [LE X] : (X → Prop) → Prop where
  | empty : Pieces (fun _ : X => False)
  | join {A B : X → Prop} :
      Convex A → Pieces B → Pieces (fun x => A x ∨ B x)

/-!
### Lemma 1.1. Sampling preserves a finite decomposition

Let S be a finite union of convex sets and let u be a nondecreasing
sequence of positions. The set of indices n for which u(n) belongs
to S is a finite union of convex sets of natural numbers.

Proof. For a single piece A, suppose i ≤ j ≤ k and both u(i) and u(k)
belong to A. Then u(i) ≤ u(j) ≤ u(k), so u(j) belongs to A. For the
union, repeat this argument for each piece. An empty union gives no
indices. This proof places no definability requirement on the observer.
-/

theorem trace_pieces {X : Type} [LE X] {S : X → Prop}
    (h : Pieces S) (u : Nat → X) (hu : ∀ i j, i ≤ j → u i ≤ u j) :
    Pieces (fun i => S (u i)) := by
  induction h with
  | empty => exact Pieces.empty
  | @join A B hA _ ih =>
    apply Pieces.join (A := fun i => A (u i)) (B := fun i => B (u i))
    · intro i j k hij hjk hi hk
      exact hA (hu i j hij) (hu j k hjk) hi hk
    · exact ih

/-!
### Lemma 1.2. The last colour of a single piece

A convex set of observation times either contains every sufficiently
late time or misses every sufficiently late time.

Proof. Suppose first that for every n there is a later or equal
observation in the set. Choose one such time a starting from zero.
For any j ≥ a choose another such time k ≥ j. Convexity puts j between
two visits, so the whole tail starting at a is blue. If the supposition
fails, some n has no visit at or after n. The entire tail is white.

The two alternatives have opposite quantifier patterns. Having a visit
after each starting time is initially weaker than having every time
after a single starting time be a visit. Convexity supplies the missing
implication.
-/

def Settles (P : Nat → Prop) : Prop :=
  (∃ a, ∀ j, a ≤ j → P j) ∨ (∃ a, ∀ j, a ≤ j → ¬ P j)

theorem convex_settles {P : Nat → Prop} (h : Convex P) : Settles P := by
  by_cases hfar : ∀ n, ∃ k, n ≤ k ∧ P k
  · obtain ⟨a, _, ha⟩ := hfar 0
    left
    refine ⟨a, ?_⟩
    intro j hj
    obtain ⟨k, hjk, hk⟩ := hfar j
    exact h hj hjk ha hk
  · right
    apply Classical.byContradiction
    intro hn
    apply hfar
    intro n
    apply Classical.byContradiction
    intro hnone
    exact hn ⟨n, fun j hj hp => hnone ⟨j, hj, hp⟩⟩

/-!
### Theorem 1.3. Eventual constancy

The colour seen by any nondecreasing observer of a finite union of
convex pieces is eventually constant.

Proof. Apply Lemma 1.1. The empty union stays white. On adjoining a
piece, a blue tail for either the new piece or the previous union
makes the enlarged union blue there. If both tails are white, take
the larger of their two starting indices. Both sets are then absent
from that point on. Induction over the finite decomposition finishes
the proof.
-/

theorem pieces_settle {P : Nat → Prop} (h : Pieces P) : Settles P := by
  induction h with
  | empty => exact Or.inr ⟨0, fun _ _ hf => hf⟩
  | join hA _ ih =>
    rcases convex_settles hA with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, fun j hj => Or.inl (ha j hj)⟩
    rcases ih with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨b, fun j hj => Or.inr (hb j hj)⟩
    · right
      refine ⟨max a b, ?_⟩
      intro j hj
      exact fun h => h.elim (ha j (by omega)) (hb j (by omega))

theorem sampled_tail {X : Type} [LE X] {S : X → Prop}
    (h : Pieces S) (u : Nat → X) (hu : ∀ i j, i ≤ j → u i ≤ u j) :
    Settles (fun i => S (u i)) :=
  pieces_settle (trace_pieces h u hu)

/-!
### Exercise 1.4. A forbidden predicate

Level 3. Suppose S is visited at every even time and missed at every odd time.
Show that S cannot have a finite convex decomposition if the observer
moves monotonically. Apply this to an expansion of the real field in
which the set of nonnegative integers is definable.

Hint. Start at the alleged stabilisation time a. Test 2a and 2a + 1.

Solution. Both test times are at least a. The miss at the odd time rules out a
blue tail and the even visit rules out a white tail. This contradicts
Theorem 1.3. On the real line take u(n) = n/2. Its even positions are
integers and its odd positions lie strictly between consecutive
integers. Thus the indicated expansion fails o-minimality.

The formal result below takes the two observations as hypotheses. It
therefore applies to the same sampling pattern on any ordered set.
-/

theorem alternating_obstruction {X : Type} [LE X] {S : X → Prop}
    (u : Nat → X) (hu : ∀ i j, i ≤ j → u i ≤ u j)
    (he : ∀ n, S (u (2 * n))) (ho : ∀ n, ¬ S (u (2 * n + 1))) :
    ¬ Pieces S := by
  intro h
  rcases sampled_tail h u hu with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ho a (ha (2 * a + 1) (by omega))
  · exact ha (2 * a) (by omega) (he a)

/-!
### Exercise 1.5. Why monotonicity matters

Level 2. Find a single convex set of natural numbers and a moving observer for which
the colours alternate forever.

Hint. Try a path that repeatedly returns to one point.

Solution. Use the singleton containing zero. Observe the position
n modulo two at time n. The singleton is convex by antisymmetry, and
the two positions are zero and one. The transition from time one to
time two moves backwards, exactly where the proof of Lemma 1.1 breaks.
-/

theorem reversing_observer :
    Convex (fun x : Nat => x = 0) ∧ ¬ Settles (fun n => n % 2 = 0) := by
  constructor
  · intro x y z _ hy _ hz
    omega
  · intro h
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hbad := ha (2 * a + 1) (by omega)
      omega
    · exact ha (2 * a) (by omega) (by omega)

/-!
## 2. A height for the parabola

### A change of question

We have used o-minimality to limit the behaviour of a set on a line.
Now project the arc y = x², 0 ≤ x ≤ 1, onto its first coordinate.
Its image is the entire closed interval. What remains of this simple
picture when we ask for rational coordinates?

A rational number in the unit interval can be written as p/q with
integers 0 ≤ p ≤ q and q > 0. We call the pair reduced if the greatest
common divisor of p and q is one. Dividing both entries by their
greatest common divisor gives such a pair. Indeed any further common
divisor c would make c times the original divisor a divisor of both
original entries. Maximality forces c = 1.

The two endpoints deserve attention. Zero is represented by 0/1
because the greatest common divisor of 0 and q is q. The only reduced
pair with equal entries is 1/1. We work with natural numbers, including
zero. A pair need not be reduced merely because it has been written
with a slash.
-/

abbrev Pair := Nat × Nat

def Reduced (x : Pair) : Prop :=
  0 < x.2 ∧ x.1 ≤ x.2 ∧ Nat.Coprime x.1 x.2

def Same (x y : Pair) : Prop := x.1 * y.2 = y.1 * x.2

/-!
### Proposition 2.1. No rational number is counted twice

If two reduced unit-interval pairs have the same value, then their
numerators agree and their denominators agree.

Proof. Write the pairs as (p,q) and (r,s). The equality ps = rq
shows that q divides ps. Since q and p are coprime, Euclid's lemma
gives q dividing s. Interchange the pairs to get s dividing q.
Positivity now gives q = s, and cancellation gives p = r.

For a quick derivation of the divisibility step, the Euclidean algorithm
expresses 1 as up + vq for some integers u and v. Multiplying by s
expresses s as a sum of two multiples of q. The identity itself follows
by replacing a pair a,b with b and the remainder a minus a multiple
of b. This keeps the same integer linear combinations and decreases
the positive divisor until the remainder vanishes. The last nonzero
divisor is the greatest common divisor. The Lean library packages this
divisibility argument in the coprimality API.
-/

theorem reduced_unique {x y : Pair} (hx : Reduced x) (hy : Reduced y)
    (he : Same x y) : x = y := by
  unfold Same at he
  have hq : x.2 ∣ y.2 := hx.2.2.symm.dvd_of_dvd_mul_left
    (he.symm ▸ Nat.dvd_mul_left x.2 y.1)
  have hs : y.2 ∣ x.2 := hy.2.2.symm.dvd_of_dvd_mul_left
    (he ▸ Nat.dvd_mul_left y.2 x.1)
  have e := Nat.dvd_antisymm hq hs
  rw [← e] at he
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hx.1 he) e

/-!
### Definition 2.2. Measuring a rational point

The height of a nonnegative rational number is the larger entry in its
reduced pair. The height of a point is the larger of its two coordinate
heights. In particular we first reduce each coordinate separately.

For x = 2/3 the square is 4/9. The point (2/3, 4/9) has height 9.
Both denominators divide 9 in this example. For a general pair of
coordinates, taking the larger denominator and taking the least common
denominator are different conventions. For example, the coordinatewise
height of (1/2, 1/3) is 3 and its least common denominator is 6.

We evaluate the same formulas on raw pairs for computation. We may
interpret the answer as a rational height only after checking reduction.
-/

def rawHeight (x : Pair) : Nat := max x.1 x.2

def powerPair (x : Pair) (d : Nat) : Pair := (x.1 ^ d, x.2 ^ d)

def graphHeight (x : Pair) (d : Nat) : Nat :=
  max (rawHeight x) (rawHeight (powerPair x d))

/-!
### Theorem 2.3. The power law

Let x = p/q be reduced in the unit interval. For an integer d ≥ 1
the point (x, x to the power d) has height exactly q to the power d.

Proof. The powers of p and q remain coprime. Otherwise a prime dividing
both powers would divide both bases. To see the key implication, if
a prime fails to divide a base, it is coprime to that base. Repeated
application of Euclid's lemma would force the prime to divide one if
it divided a positive power. Also, every integer greater than one
has a prime divisor, since its smallest divisor greater than one
must be prime.

The powered numerator is at most the powered denominator because
p ≤ q. Thus the two coordinate heights are q and q to the power d.
The latter is at least q since q ≥ 1 and d ≥ 1. This proves the
formula. At d = 0 we would keep the original height q, so the
assumption on d is essential.
-/

theorem power_reduced {x : Pair} (h : Reduced x) (d : Nat) :
    Reduced (powerPair x d) :=
  ⟨Nat.pow_pos h.1, Nat.pow_le_pow_left h.2.1 d, h.2.2.pow d d⟩

theorem unit_height {x : Pair} (h : Reduced x) :
    rawHeight x = x.2 :=
  Nat.max_eq_right h.2.1

theorem height_power {x : Pair} {d : Nat} (h : Reduced x) (hd : 1 ≤ d) :
    graphHeight x d = x.2 ^ d := by
  unfold graphHeight
  rw [unit_height h, unit_height (power_reduced h d)]
  apply Nat.max_eq_right
  have hq := Nat.pow_le_pow_right h.1 hd
  rw [Nat.pow_one] at hq
  exact hq

/-!
### Exercise 2.4. A misleading computation

Level 1. Two programmes test whether the point with parameter 4/6 has height
at most 10 on the parabola. One squares immediately. The other
reduces first. Predict their answers and identify the invalid step.

Hint. Compare the two denominators before testing the cutoff.

Solution. Direct squaring produces 16/36 and a raw maximum of 36.
Reduction gives 2/3 and then 4/9, so the point qualifies at height 9.
The first computation used the height formula outside its domain.
The two input pairs represent the same coordinate, but only the
second pair meets the coprimality hypothesis.
-/

theorem reduce_first :
    Same (4, 6) (2, 3) ∧ ¬ Reduced (4, 6) ∧ Reduced (2, 3) ∧
    graphHeight (4, 6) 2 = 36 ∧ graphHeight (2, 3) 2 = 9 := by
  unfold Same Reduced graphHeight rawHeight powerPair Nat.Coprime
  decide

/-!
### Corollary 2.5. The exact search radius

Let T be a nonnegative integer. For a reduced parameter p/q the point
on the parabola has height at most T exactly when q is at most the
integer square root of T.

Proof. Write N for the integer square root. It satisfies N² ≤ T and
T < (N + 1)². If q ≤ N then q² ≤ N² ≤ T. If q > N then
q² ≥ (N + 1)² > T. Apply Theorem 2.3 with d = 2. In particular,
there is no change between heights 9 and 15. All new admissions at
height 16 must have denominator four.
-/

theorem square_cutoff (q T : Nat) : q * q ≤ T ↔ q ≤ Nat.sqrt T := by
  constructor
  · intro h
    by_cases he : q ≤ Nat.sqrt T
    · exact he
    · have hb := Nat.mul_self_le_mul_self (show (Nat.sqrt T).succ ≤ q by
        omega)
      have ht := Nat.lt_succ_sqrt T
      omega
  · intro h
    exact Nat.le_trans (Nat.mul_self_le_mul_self h) (Nat.sqrt_le T)

theorem parabola_cutoff {x : Pair} (h : Reduced x) (T : Nat) :
    graphHeight x 2 ≤ T ↔ x.2 ≤ Nat.sqrt T := by
  rw [height_power h (by decide), Nat.pow_two]
  exact square_cutoff x.2 T

/-!
## 3. A list with a proof of completeness

### Building the search one row at a time

At denominator one we keep both 0/1 and 1/1. At denominator two
we keep 1/2. At denominator three we keep 1/3 and 2/3. At denominator
four, the middle candidate 2/4 would repeat 1/2, so we retain only
1/4 and 3/4. The order in this list records when each parameter first
becomes affordable.

Let row(q) consist of the pairs (p,q) obtained by running p from zero
through q and keeping those with gcd(p,q) = 1. We use only positive
denominators in the search. Begin with an empty list at bound zero,
then append a row each time the denominator bound increases by one.
A complete search at height T stops at the integer square root of T.
-/

def row (q : Nat) : List Pair :=
  ((List.range (q + 1)).filter (fun p => Nat.gcd p q == 1)).map
    (fun p => (p, q))

def rows : Nat → List Pair
  | 0 => []
  | n + 1 => rows n ++ row (n + 1)

def search (T : Nat) : List Pair := rows (Nat.sqrt T)

/-!
### Lemma 3.1. Reading a single row

A pair (p,s) occurs in row(q) exactly when s = q, p ≤ s and p,s are
coprime. The row itself has no repeated entry.

Proof. The range of length q + 1 ends at q. The filter enforces
coprimality. Attaching q as a second coordinate preserves the first
coordinate, so it cannot identify two different surviving numerators.
The original range has no repetitions, and neither can a filtered
sublist.
-/

theorem mem_row (x : Pair) (q : Nat) :
    x ∈ row q ↔ x.2 = q ∧ x.1 ≤ x.2 ∧ Nat.Coprime x.1 x.2 := by
  rw [row, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hr, hg⟩ := List.mem_filter.mp hp
    exact ⟨rfl, Nat.le_of_lt_succ (List.mem_range.mp hr), eq_of_beq hg⟩
  · rintro ⟨rfl, he, hg⟩
    exact ⟨x.1, List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le he), beq_iff_eq.mpr hg⟩, rfl⟩

theorem row_nodup (q : Nat) : (row q).Nodup := by
  unfold row List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (List.Pairwise.filter _ List.nodup_range)
  intro a b hab h
  exact hab (congrArg Prod.fst h)

/-!
### Theorem 3.2. Soundness and completeness

A pair belongs to the list through denominator N precisely if it is
reduced in our unit-interval convention and its denominator is at most
N. Consequently the height search contains exactly the reduced
parameters on the arc of height at most T.

Proof. A positive denominator cannot be at most zero. For the step
from N to N + 1, separate pairs whose denominator is at most N from
those whose denominator equals N + 1. The first group is already
present by induction and the second is exactly the new row by
Lemma 3.1. Both groups satisfy the new bound. This proves the two
directions together. Use Corollary 2.5 for the second assertion.
-/

theorem mem_rows (x : Pair) (n : Nat) :
    x ∈ rows n ↔ Reduced x ∧ x.2 ≤ n := by
  induction n with
  | zero =>
    constructor
    · intro hm
      exact False.elim (List.not_mem_nil hm)
    · rintro ⟨h, hx⟩
      have hp := h.1
      omega
  | succ n ih =>
    rw [rows, List.mem_append, ih, mem_row]
    unfold Reduced
    constructor
    · rintro (⟨h, hn⟩ | ⟨he, hp, hg⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨⟨by omega, hp, hg⟩, by omega⟩
    · rintro ⟨⟨hq, hp, hg⟩, hn⟩
      by_cases h : x.2 ≤ n
      · exact Or.inl ⟨⟨hq, hp, hg⟩, h⟩
      · exact Or.inr ⟨by omega, hp, hg⟩

theorem search_exact (x : Pair) (T : Nat) :
    x ∈ search T ↔ Reduced x ∧ graphHeight x 2 ≤ T := by
  rw [search, mem_rows]
  constructor
  · rintro ⟨h, he⟩
    exact ⟨h, (parabola_cutoff h T).mpr he⟩
  · rintro ⟨h, he⟩
    exact ⟨h, (parabola_cutoff h T).mp he⟩

/-!
### Theorem 3.3. No duplicates, even as rational numbers

The height search has no repeated pair. If two of its entries
represent the same rational number then those entries are equal.

Proof. Induct over the row bound. At each step the old list has
distinct entries by induction. The new row has distinct entries by
Lemma 3.1. A pair common to both would have a denominator at most N
and equal to N + 1. This proves the first assertion. For the second,
Theorem 3.2 supplies the two reduction hypotheses of Proposition 2.1.

This distinction matters. A list containing (1,2) and (2,4) could
pass a test for distinct pairs and give a false count of points.
-/

theorem rows_nodup (n : Nat) : (rows n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [rows, List.nodup_append]
    refine ⟨ih, row_nodup _, ?_⟩
    intro x hx y hy he
    subst y
    have h := ((mem_rows x n).mp hx).2
    have k := ((mem_row x (n + 1)).mp hy).1
    omega

theorem search_nodup (T : Nat) : (search T).Nodup :=
  rows_nodup _

theorem search_unique {x y : Pair} {T : Nat}
    (hx : x ∈ search T) (hy : y ∈ search T) (he : Same x y) : x = y :=
  reduced_unique ((search_exact x T).mp hx).1 ((search_exact y T).mp hy).1 he

/-!
### Exercise 3.4. A plateau and a jump

Level 2. Write down the search at heights 0, 15 and 16. Which of these lists
would change if the arc excluded its endpoints?

Hint. Include both entries of the first row when it is present.

Solution. At zero the list is empty. At 15 the bound is three, so
the entries are 0/1, 1/1, 1/2, 1/3 and 2/3. At 16 append 1/4 and
3/4. Excluding the endpoints deletes the first two entries whenever
the bound reaches one. Indeed 0/q and q/q are reduced only for q = 1.

The next checks compute the three closed-arc lists exactly. Their
correctness as mathematical answers uses the general theorems above.
-/

theorem small_search :
    search 0 = [] ∧
    search 15 = [(0, 1), (1, 1), (1, 2), (1, 3), (2, 3)] ∧
    search 16 = search 15 ++ [(1, 4), (3, 4)] := by
  have h0 : Nat.sqrt 0 = 0 := by
    have := (square_cutoff 1 0).mpr
    omega
  have h15 : Nat.sqrt 15 = 3 := by
    have h := (square_cutoff 3 15).mp (by decide)
    have k := (square_cutoff 4 15).mpr
    omega
  have h16 : Nat.sqrt 16 = 4 := by
    have h := (square_cutoff 4 16).mp (by decide)
    have k := (square_cutoff 5 16).mpr
    omega
  unfold search
  rw [h0, h15, h16]
  decide

/-!
## 4. When an arc defeats a counting bound

### The price of adding a denominator

Let A(N) denote the length of the list through denominator N. Let
P(T) denote the number of rational points of height at most T on our
closed arc. By Theorems 3.2 and 3.3, P(T) equals A(N) at the integer
square root N of T. Our next question concerns growth as T increases.
An exact algorithm can answer a particular instance. It takes an
inequality valid at every height to settle a proposed growth law.

Proposition 4.1. At denominator q ≥ 1 the new row has between one
and q + 1 entries, inclusive. Its length is the exact increase in
A when we go from q minus one to q.

Proof. The entry 1/q survives because one is coprime to every q.
For the upper bound we started with q + 1 numerators. Filtering can
only reduce that number. The formula for the increase follows by
taking lengths in the append operation. At q = 1 both endpoints are
present, so replacing q + 1 by q would fail here.
-/

def count (T : Nat) : Nat := (search T).length

theorem row_bounds {q : Nat} (hq : 1 ≤ q) :
    1 ≤ (row q).length ∧ (row q).length ≤ q + 1 := by
  constructor
  · have hm : (1, q) ∈ row q :=
      (mem_row (1, q) q).mpr ⟨rfl, hq, Nat.coprime_one_left q⟩
    exact List.length_pos_of_mem hm
  · unfold row
    rw [List.length_map]
    apply Nat.le_trans (List.length_filter_le _ _)
    rw [List.length_range]
    exact Nat.le_refl _

theorem length_step (n : Nat) :
    (rows (n + 1)).length = (rows n).length + (row (n + 1)).length := by
  rw [rows, List.length_append]

/-!
### Theorem 4.2. Two elementary bounds

For every integer N ≥ 1 we have N + 1 ≤ A(N) ≤ N² + 1.
Consequently, for T ≥ 1 the count P(T) lies between the integer
square root of T plus one and T + 1.

Proof. At N = 1 there are precisely two points. For the lower bound
add the first surviving point of each successive row. For the upper
bound compare two increments. Raising the bound from N to N + 1 costs
at most N + 2 new entries. The proposed ceiling rises by 2N + 1.
Since N ≥ 1, the ceiling rises at least as fast as the count.
This proves the inequalities by induction. Substitute the integer
square root of T and use its defining inequality N² ≤ T.

One can improve these estimates by studying how often two integers
are coprime. The next question can already be answered with the
lower bound alone.
-/

theorem rows_bounds (n : Nat) (hn : 1 ≤ n) :
    n + 1 ≤ (rows n).length ∧ (rows n).length ≤ n * n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have h := ih (by omega)
      have r := row_bounds (q := n + 1 + 1) (by omega)
      rw [length_step, Nat.succ_mul, Nat.mul_succ]
      omega

theorem count_bounds (T : Nat) (hT : 1 ≤ T) :
    Nat.sqrt T + 1 ≤ count T ∧ count T ≤ T + 1 := by
  have hn := (square_cutoff 1 T).mp hT
  have h := rows_bounds _ hn
  have hsq := Nat.sqrt_le T
  unfold count search
  omega

/-!
### Workshop 4.3. Testing a fourth-root estimate

Level 4. A colleague predicts that the count on every definable plane curve
is at most C times the fourth root of T for all sufficiently large
heights T. Here C can depend on the curve. Give a counterexample
that survives both the unknown constant and an unknown starting
threshold B.

Hint. Test the prediction at fourth powers and work backwards
from the denominator bound.

Solution. Use the same parabola. It is definable by a polynomial
equality and two inequalities in the ordered real field. First take
C and B to be natural numbers. Choose s = C + B + 1 and take T to
be the fourth power of s. Certainly T ≥ B. Every denominator up
to s² qualifies because its square is at most T. The lower bound
therefore gives at least s² + 1 points. But the proposed estimate
allows just Cs points, strictly fewer since s > C. Taking integer
ceilings of real constants can only weaken the proposed estimate,
so the argument also rules out real constants.

The order of the quantifiers matters. We had to construct the height
after being told the constant and threshold. One large count at a
preselected height would have been inconclusive.
-/

theorem beats_fourth_root (C B : Nat) :
    ∃ s : Nat, B ≤ s ^ 4 ∧ C * s < count (s ^ 4) := by
  let s := C + B + 1
  have hs : 1 ≤ s := by omega
  have hT : s ≤ s ^ 4 := by
    have h := Nat.pow_le_pow_right hs (show 1 ≤ 4 by decide)
    rw [Nat.pow_one] at h
    exact h
  have hsquare : s * s ≤ Nat.sqrt (s ^ 4) := by
    apply (square_cutoff _ _).mp
    rw [show 4 = 2 * 2 from rfl, Nat.pow_mul, Nat.pow_two, Nat.pow_two]
    exact Nat.le_refl _
  have hlo := (count_bounds (s ^ 4) (by omega)).1
  have hlt := Nat.mul_lt_mul_of_pos_right (show C < s by omega) hs
  exact ⟨s, by omega, by omega⟩

/-!
### Reading note. Which part should a theorem count?

A semialgebraic set is obtained from polynomial equalities and
inequalities by finite Boolean combinations. A set is connected if
it cannot be partitioned into two nonempty relatively open subsets.
For counting purposes the algebraic part of a set is the union of
its connected positive-dimensional semialgebraic subsets. A point
on a semialgebraic arc belongs to this part even when it is an endpoint.

Our parabola segment is itself such an arc. Projection onto the first
coordinate and the continuous map x ↦ (x, x²) identify it with the
closed unit interval. Removing the algebraic part therefore removes
the entire example. This explains why a counting statement for the
remaining points can coexist with Workshop 4.3.

For the theorem that makes this distinction precise, see Jonathan
Pila and A. J. Wilkie, The rational points of a definable set,
Duke Mathematical Journal 133 (2006), 591–616. The present chapters
prove the elementary sampling and counting results above. The general
counting theorem and the o-minimality of the real field are separate
results. In particular, the Lean development uses explicit order
predicates and reduced integer pairs. It does not assume a theorem
about all definable sets in the real field.
-/

/-!
## 5. An enumerator for every power graph

On the graph y = x^d over the unit interval, a reduced starting
fraction p/q has graph height q^d when d is positive. Chapter 2
explains why the powered fraction is reduced. Using a fraction
that has not first been reduced could cause the height filter to
reject a point that belongs in the answer.

We can enumerate these points without an integer root routine.
Generate every reduced starting fraction with denominator at most
the height bound T and keep just the fractions satisfying q^d ≤ T.
If the filter accepts a fraction, its graph height is at most T.
Conversely, a fraction of acceptable graph height has q ≤ q^d,
since q is positive and d is at least one. It was therefore in
the initial list, and it survives the filter. Filtering a list
without duplicates cannot add a duplicate.

This algorithm is a specification that makes the arithmetic
conditions visible. Its first list may contain many rows that
the height test later discards. An implementation can use an
exact root bound instead, provided it proves the same membership
criterion.

### Exercise 5.1. The third power

Level 2. For d equal to three and T equal to 27, which denominators enter?
How many points are there?

Hint. List just the rows whose cubed denominators pass the bound.

### Solution 5.1

The denominators are 1, 2 and 3. The rows are respectively
0 and 1, then 1/2, then 1/3 and 2/3. The five fractions all qualify.
The next possible denominator is 4, whose cube exceeds 27.
-/

def powerSearch (d T : Nat) : List Pair :=
  (rows T).filter (fun x => decide (x.2 ^ d ≤ T))

theorem powerSearch_exact (d T : Nat) (x : Pair) (hd : 1 ≤ d) :
    x ∈ powerSearch d T ↔ Reduced x ∧ graphHeight x d ≤ T := by
  simp only [powerSearch, List.mem_filter, decide_eq_true_eq, mem_rows]
  constructor
  · rintro ⟨⟨h, _⟩, ht⟩
    exact ⟨h, by simpa only [height_power h hd] using ht⟩
  · rintro ⟨h, ht⟩
    rw [height_power h hd] at ht
    have lower := Nat.pow_le_pow_right h.1 hd
    rw [Nat.pow_one] at lower
    exact ⟨⟨h, Nat.le_trans lower ht⟩, ht⟩

theorem powerSearch_nodup (d T : Nat) : (powerSearch d T).Nodup :=
  (rows_nodup T).filter _

theorem cubic_rows : powerSearch 3 27 =
    [(0, 1), (1, 1), (1, 2), (1, 3), (2, 3)] := by decide

theorem cubic_at_twenty_seven : (powerSearch 3 27).length = 5 := by decide

/-!
## 6. Two ways to compare height searches

Fix the exponent and increase the height bound. Any fraction
satisfying the old bound satisfies the new one. To compare
individual fractions it suffices to use the exact membership
theorem. No statement about the implementation order of the
two lists is needed.

Now fix the height bound and increase the positive exponent.
For a denominator q at least one, the sequence q^d is
nondecreasing in d. The set of admissible starting fractions
can only shrink. We compare starting fractions here. The
points of two power graphs have different second coordinates
in general, so the comparison of their starting fractions
does not assert inclusion of the graphs.

### Exercise 6.1. Two consecutive heights

Level 2. Compare the parabola and the cubic at height 8. Give a fraction
that occurs on one search but not the other, or explain why
none exists.

Hint. Track the first denominator on which powers disagree.

### Solution 6.1

The parabola admits denominators at most 2 because 3 squared
exceeds 8. The cubic also admits denominators at most 2
because 2 cubed is 8 and 3 cubed exceeds it. The starting
fractions coincide. At height 9 the searches differ:
1/3 qualifies for the parabola and fails for the cubic.
-/

theorem powerSearch_height_mono {d T U : Nat} {x : Pair}
    (hd : 1 ≤ d) (hTU : T ≤ U) (hx : x ∈ powerSearch d T) :
    x ∈ powerSearch d U := by
  obtain ⟨h, bound⟩ := (powerSearch_exact d T x hd).mp hx
  exact (powerSearch_exact d U x hd).mpr ⟨h, Nat.le_trans bound hTU⟩

theorem powerSearch_degree_anti {d e T : Nat} {x : Pair}
    (hd : 1 ≤ d) (hde : d ≤ e) (hx : x ∈ powerSearch e T) :
    x ∈ powerSearch d T := by
  have he := Nat.le_trans hd hde
  obtain ⟨h, bound⟩ := (powerSearch_exact e T x he).mp hx
  rw [height_power h he] at bound
  apply (powerSearch_exact d T x hd).mpr
  refine ⟨h, ?_⟩
  rw [height_power h hd]
  exact Nat.le_trans (Nat.pow_le_pow_right h.1 hde) bound

/-!
## 7. Measuring growth with explicit witnesses

At height q^d a power graph contains the rational point
starting at 1/q, for every positive q. The useful feature is
that the witnesses can be compared by their denominators,
and 1/q is reduced without any extra condition on q.

More generally, at height N^d the search returns exactly the
starting fractions in the first N denominator rows, provided
d is positive. If q ≤ N, raising both sides to a positive
power preserves the inequality. If q exceeds N, the
inequality between the powers is strict. The description is
valid at N equal to zero as well: no fraction has denominator
zero, and at a positive degree the height bound is then zero.

The integer powers therefore give convenient checkpoints.
They permit exact comparisons across different exponents
while keeping the same set of starting fractions. Between
checkpoints no new row appears until the next denominator
satisfies the height condition.
-/

theorem powerSearch_at_power (d N : Nat) (x : Pair) (hd : 1 ≤ d) :
    x ∈ powerSearch d (N ^ d) ↔ x ∈ rows N := by
  rw [powerSearch_exact _ _ _ hd, mem_rows]
  constructor
  · rintro ⟨h, bound⟩
    rw [height_power h hd] at bound
    refine ⟨h, Nat.le_of_not_gt ?_⟩
    intro lt
    exact (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_left lt (by omega))
  · rintro ⟨h, bound⟩
    refine ⟨h, ?_⟩
    rw [height_power h hd]
    exact Nat.pow_le_pow_left bound d


/-!
### Exercise 7.1. The missing denominator

Level 2. Show that for any positive N the pair (1,N) occurs at
height N^d for every positive d. What goes wrong at zero?

Hint. Apply the checkpoint theorem before attempting any
calculation with powers.

### Solution 7.1

Membership is equivalent to belonging to the first N rows. One
is at most N and is coprime to every denominator, so the pair
occurs in the final row. A denominator zero is forbidden by
Reduced and the list at bound zero is empty.
-/

theorem checkpoint_unit {d N : Nat} (hd : 1 ≤ d) (hn : 1 ≤ N) :
    (1, N) ∈ powerSearch d (N ^ d) := by
  rw [powerSearch_at_power d N _ hd, mem_rows]
  exact ⟨⟨hn, hn, Nat.coprime_one_left N⟩, Nat.le_refl _⟩

theorem zero_checkpoint {d : Nat} (hd : 1 ≤ d) :
    (1, 0) ∉ powerSearch d (0 ^ d) := by
  rw [powerSearch_at_power d 0 _ hd]
  simp [rows]

/-!
## 8. One threshold for finitely many tests

The first chapter gives a tail on which a single test of a
monotone sample has constant truth value. A finite family of
tests can use one threshold. For each test take a threshold
beyond which its truth value agrees with its value at that
threshold. For two tests take the maximum of their thresholds.
For finitely many tests, take the maximum recursively. On the
common tail the complete pattern of answers is constant.

Why does a test with no occurrences on its tail also fit this
argument? The threshold itself lies on the tail. Its answer is
false, so every later answer is equivalent to it. This explains
why the common threshold statement can use equivalence rather
than presenting a separate list of true and false cases.

### Exercise 8.1. A moving exception

Level 3. Does the conclusion extend to a sequence of countably many
tests if every test eventually settles?

Hint. Assign each test exactly one successful time.

### Solution 8.1

For each k take the test that succeeds exactly at k. The kth
test is false from k+1 onward. For any proposed common
threshold a, the test indexed by a succeeds at a and fails
at a+1. The full pattern of answers never stabilizes. This
shows where finiteness is used in the maximum construction.
-/

theorem settles_constant {P : Nat → Prop} (h : Settles P) :
    ∃ a, ∀ j, a ≤ j → (P j ↔ P a) := by
  rcases h with ⟨a, yes⟩ | ⟨a, no⟩
  · exact ⟨a, fun j hj => ⟨fun _ => yes a (Nat.le_refl _), fun _ => yes j hj⟩⟩
  · exact ⟨a, fun j hj => ⟨fun hit => False.elim (no j hj hit),
      fun hit => False.elim (no a (Nat.le_refl _) hit)⟩⟩

theorem finite_tests_settle (tests : List (Nat → Prop))
    (h : ∀ P ∈ tests, Settles P) :
    ∃ a, ∀ P ∈ tests, ∀ j, a ≤ j → (P j ↔ P a) := by
  induction tests with
  | nil => simp
  | cons P tests ih =>
    obtain ⟨a, first⟩ := settles_constant (h P (by simp))
    obtain ⟨b, rest⟩ := ih (fun Q hQ => h Q (by simp [hQ]))
    let t := max a b
    have ha : a ≤ t := Nat.le_max_left _ _
    have hb : b ≤ t := Nat.le_max_right _ _
    refine ⟨t, ?_⟩
    intro Q hQ j hj
    rcases List.mem_cons.mp hQ with same | later
    · subst Q
      exact (first j (Nat.le_trans ha hj)).trans (first t ha).symm
    · exact (rest Q later j (Nat.le_trans hb hj)).trans (rest Q later t hb).symm

theorem no_common_threshold :
    ¬ ∃ a : Nat, ∀ k j : Nat, a ≤ j → (j = k ↔ a = k) := by
  rintro ⟨a, h⟩
  have absurd := (h a (a + 1) (by omega)).mpr rfl
  omega


/-!
## 9. Intersecting two finite decompositions

On a line, intersecting two convex pieces leaves a convex piece,
possibly empty. If two endpoints belong to the intersection, both
pieces contain the endpoints, so both contain every intermediate
point. The same argument works for any ordered type in the sense
used in Chapter 1.

For finite decompositions, distribute intersection over union.
First intersect one convex piece A with a union B. For each
piece of B, form its intersection with A. Then repeat for every
piece of the first decomposition. A decomposition with m pieces
intersected with one with n pieces therefore has a presentation
with at most mn intersections, before empty pieces are removed.

This bound counts the pieces in the displayed construction.
A presentation can contain overlapping pieces, and fewer pieces
may suffice. For instance, splitting a closed interval at an
interior point into two closed subintervals gives two pieces
even though their union is convex.

### Exercise 9.1. Four possible overlaps

Level 2. Consider A given by the intervals from 0 to 2 and from 4 to 6,
and B given by the intervals from 1 to 5 and from 7 to 8.
Take all intervals closed. Compute the nonempty intersections.

Hint. Intersect left and right endpoints separately.

### Solution 9.1

The first interval of A meets the first of B from 1 to 2.
The second interval of A meets that same interval of B from 4
to 5. Neither interval of A reaches the second interval of B.
The resulting union has two separated pieces.
-/

theorem convex_inter {X : Type} [LE X] {A B : X → Prop}
    (a : Convex A) (b : Convex B) : Convex (fun x => A x ∧ B x) :=
  fun _ _ _ hxy hyz hx hz => ⟨a hxy hyz hx.1 hz.1, b hxy hyz hx.2 hz.2⟩

theorem convex_inter_pieces {X : Type} [LE X] {A B : X → Prop}
    (a : Convex A) (b : Pieces B) : Pieces (fun x => A x ∧ B x) := by
  induction b with
  | empty =>
    have eq : (fun x => A x ∧ False) = (fun _ => False) := by
      funext x
      exact propext (by simp)
    rw [eq]
    exact Pieces.empty
  | @join C D c _ ih =>
    have eq : (fun x => A x ∧ (C x ∨ D x)) =
        (fun x => (A x ∧ C x) ∨ (A x ∧ D x)) := by
      funext x
      exact propext and_or_left
    rw [eq]
    exact Pieces.join (convex_inter a c) ih

theorem pieces_inter {X : Type} [LE X] {A B : X → Prop}
    (a : Pieces A) (b : Pieces B) : Pieces (fun x => A x ∧ B x) := by
  have merge {P Q : X → Prop} (p : Pieces P) (q : Pieces Q) :
      Pieces (fun x => P x ∨ Q x) := by
    induction p with
    | empty =>
      have eq : (fun x => False ∨ Q x) = Q := by
        funext x
        exact propext (by simp)
      rw [eq]
      exact q
    | @join C D c _ ih =>
      have eq : (fun x => (C x ∨ D x) ∨ Q x) =
          (fun x => C x ∨ (D x ∨ Q x)) := by
        funext x
        exact propext or_assoc
      rw [eq]
      exact Pieces.join c ih
  induction a with
  | empty =>
    have eq : (fun x => False ∧ B x) = (fun _ => False) := by
      funext x
      exact propext (by simp)
    rw [eq]
    exact Pieces.empty
  | @join C D c _ ih =>
    have eq : (fun x => (C x ∨ D x) ∧ B x) =
        (fun x => (C x ∧ B x) ∨ (D x ∧ B x)) := by
      funext x
      apply propext
      constructor
      · rintro ⟨h, b⟩
        exact h.elim (fun c => Or.inl ⟨c, b⟩) (fun d => Or.inr ⟨d, b⟩)
      · intro h
        exact h.elim (fun ⟨c, b⟩ => ⟨Or.inl c, b⟩)
          (fun ⟨d, b⟩ => ⟨Or.inr d, b⟩)
    rw [eq]
    exact merge (convex_inter_pieces c b) ih

/-!
The continuous interval calculation uses only the order of the
endpoints. The following check restricts the result to integer
samples. It does not turn a sample into a proof over the reals.
-/

theorem overlap_indices (x : Nat) :
    ((x ≤ 2 ∨ (4 ≤ x ∧ x ≤ 6)) ∧
      ((1 ≤ x ∧ x ≤ 5) ∨ (7 ≤ x ∧ x ≤ 8))) ↔
      ((1 ≤ x ∧ x ≤ 2) ∨ (4 ≤ x ∧ x ≤ 5)) := by
  omega

/-!
## 10. A determinant test on the parabola

Before counting rational points, it helps to understand which
small algebraic relations a collection of points can satisfy.
Take three points of the parabola with abscissas a, b and c.
A linear equation in the plane would give a nonzero linear
relation between the columns formed by 1, x and x squared at
these three points. The corresponding determinant factors
as the product of the three pairwise differences, with signs
fixed by the row order.

Subtract the first row from the second and third rows. The
new second row starts with zero and has remaining entries
b−a and b²−a². The new third row starts with zero and has
entries c−a and c²−a². The determinant reduces to the
two-by-two determinant of those entries. Now factor each
difference of squares. The expression becomes
(b−a)(c−a)((c+a)−(b+a)), giving the desired third factor c−b.

For three distinct integer abscissas the determinant is
nonzero. This is an exact algebraic test. Converting such a
test into an upper bound for rational points in a small box
requires additional estimates for denominators and the
variation of the functions sampled.

### Exercise 10.1. The sign of the area

Level 2. Compute the determinant for abscissas 0, 2 and 5 in that
order, and predict the result after exchanging 2 and 5.

Hint. Count the factors whose orientation changes.

### Solution 10.1

The factors are 2, 5 and 3, giving 30. After the exchange
they are 5, 2 and −3, giving −30. Both values are nonzero,
as the three abscissas are distinct.
-/

def parabolaDet (a b c : Int) : Int :=
  (b - a) * (c^2 - a^2) - (c - a) * (b^2 - a^2)

theorem parabolaDet_factor (a b c : Int) :
    parabolaDet a b c = (b - a) * (c - a) * (c - b) := by
  unfold parabolaDet
  grind only

theorem parabolaDet_nonzero {a b c : Int}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : parabolaDet a b c ≠ 0 := by
  rw [parabolaDet_factor]
  have h₁ : b - a ≠ 0 := by omega
  have h₂ : c - a ≠ 0 := by omega
  have h₃ : c - b ≠ 0 := by omega
  exact Int.mul_ne_zero (Int.mul_ne_zero h₁ h₂) h₃

theorem parabolaDet_example : parabolaDet 0 2 5 = 30 ∧ parabolaDet 0 5 2 = -30 := by
  decide


end F18

namespace F18

/-!
## 11. Two cuts for one missing interval

If a formula describes a subset of a line, negating it describes the
complement. Chapter 9 allowed intersections. Can we now handle every
Boolean combination at the level of decompositions? The difficult
operation is negation. Flipping membership separately on every piece
and then taking their union would exchange the wrong quantifier.

We work on the natural number line first. This is a model of the
order calculation on sampled traces. The ordered set of natural
numbers itself is discrete. We make no claim of o-minimality for it.

### Lemma 11.1. Joining presentations

A convex predicate has a one-piece presentation, and two finite
presentations can be concatenated. To prove the first claim append the
empty union. For the second, move the first piece of the left list
outside the new union, then concatenate its remaining pieces with the
right list by induction. In the empty case the right list suffices.

A decomposition lives in a proposition, so Lean performs induction on
evidence of membership in the inductive family Pieces. The equalities
of predicates below express reassociation and empty union pointwise.
-/

theorem one_piece {X : Type} [LE X] {A : X → Prop}
    (h : Convex A) : Pieces A := by
  have e : (fun x => A x ∨ False) = A := by
    funext x
    exact propext (by simp)
  rw [← e]
  exact Pieces.join h Pieces.empty

theorem union_pieces {X : Type} [LE X] {A B : X → Prop}
    (a : Pieces A) (b : Pieces B) : Pieces (fun x => A x ∨ B x) := by
  induction a with
  | empty =>
    have e : (fun x => False ∨ B x) = B := by
      funext x
      exact propext (by simp)
    rw [e]
    exact b
  | @join C D c _ ih =>
    have e : (fun x => (C x ∨ D x) ∨ B x) =
        (fun x => C x ∨ (D x ∨ B x)) := by
      funext x
      exact propext or_assoc
    rw [e]
    exact Pieces.join c ih

/-!
### Proposition 11.2. The complement of a convex predicate

For a set A call a position left-free if no member of A lies at or
below it. Call it right-free if none lies at or above it. The first
condition persists on moving to the left and the second on moving to
the right. Both sets are therefore convex.

A point in either set cannot belong to A. Conversely, suppose x lies
outside A. If it is not left-free, there is a member a at or below x.
Any member b at or above x would now trap x between a and b. By
convexity this would put x in A. Thus x is right-free. This argument
uses neither a least member nor a greatest member. It even works when
A is empty, in which case the two sets coincide with the whole line.

For example, if A consists of the indices from 3 to 7 inclusive,
the two cuts give indices below 3 and above 7. Replacing the weak
inequality inside the definition by a strict one would wrongly admit
the endpoints. The proof uses classical case distinction to find an
earlier visit or rule out every earlier visit.
-/

def Before (A : Nat → Prop) (x : Nat) : Prop :=
  ∀ a, a ≤ x → ¬ A a

def After (A : Nat → Prop) (x : Nat) : Prop :=
  ∀ b, x ≤ b → ¬ A b

theorem before_convex (A : Nat → Prop) : Convex (Before A) := by
  intro i j k _ hjk _ hk a ha
  exact hk a (Nat.le_trans ha hjk)

theorem after_convex (A : Nat → Prop) : Convex (After A) := by
  intro i j k hij _ hi _ b hb
  exact hi b (Nat.le_trans hij hb)

theorem outside_cut {A : Nat → Prop} (h : Convex A) (x : Nat) :
    ¬ A x ↔ Before A x ∨ After A x := by
  constructor
  · intro hx
    by_cases e : ∃ a, a ≤ x ∧ A a
    · obtain ⟨a, ha, hit⟩ := e
      exact Or.inr (fun _ hb visit => hx (h ha hb hit visit))
    · exact Or.inl (fun a ha hit => e ⟨a, ha, hit⟩)
  · intro hx
    exact hx.elim (fun p => p x (Nat.le_refl x))
      (fun p => p x (Nat.le_refl x))

theorem convex_complement {A : Nat → Prop} (h : Convex A) :
    Pieces (fun x => ¬ A x) := by
  have e : (fun x => ¬ A x) = (fun x => Before A x ∨ After A x) := by
    funext x
    exact propext (outside_cut h x)
  rw [e]
  exact union_pieces (one_piece (before_convex A))
    (one_piece (after_convex A))

/-!
### Theorem 11.3. Boolean closure on observation times

The complement of a finite union of convex sets of indices is a
finite union of convex sets. The empty union has the entire line as
complement. At an induction step an index must avoid both the first
piece and the remaining union. Proposition 11.2 handles the first
requirement, the induction hypothesis the second. Chapter 9 intersects
the resulting presentations. No count of minimal components is needed.

The earlier sampling theorem now applies to arbitrary finite Boolean
combinations of time predicates with presentations. A formula with a
quantifier over an infinite domain will require more work.
-/

theorem pieces_complement {A : Nat → Prop} (a : Pieces A) :
    Pieces (fun x => ¬ A x) := by
  induction a with
  | empty =>
    apply one_piece
    intro i j k _ _ hi _
    exact hi
  | @join C D c _ ih =>
    have e : (fun x => ¬ (C x ∨ D x)) =
        (fun x => ¬ C x ∧ ¬ D x) := by
      funext x
      exact propext (by simp)
    rw [e]
    exact pieces_inter (convex_complement c) ih

/-!
### Exercise 11.4. A sensor with a veto

Level 2. A visit to A counts only if the veto B is absent. If each
set has a finite convex decomposition, prove the accepted visits
eventually have a constant truth value. Can the veto keep switching
when the visits themselves are already constant?

Hint. Decide which set needs complementation. Then look for a
single predicate to which Theorem 1.3 applies.

### Solution 11.4

Intersect A with the complement of B. Theorem 11.3 and Chapter 9
give a finite decomposition of this intersection, so it settles.
The veto itself settles by the same tail theorem applied directly
to B. Without the hypothesis on B, take A to be all times and let
the veto occur exactly at odd times. The accepted times are even
and Chapter 1 rules out stabilization.
-/

theorem veto {A B : Nat → Prop} (a : Pieces A) (b : Pieces B) :
    Settles (fun i => A i ∧ ¬ B i) ∧ Settles B :=
  ⟨pieces_settle (pieces_inter a (pieces_complement b)), pieces_settle b⟩

theorem odd_veto :
    ¬ Settles (fun i : Nat => True ∧ ¬ (i % 2 = 1)) := by
  have e : (fun i : Nat => True ∧ ¬ (i % 2 = 1)) =
      (fun i => i % 2 = 0) := by
    funext i
    apply propext
    constructor
    · intro h
      have := h.2
      omega
    · intro h
      exact ⟨trivial, by omega⟩
  rw [e]
  exact reversing_observer.2

/-!
## 12. What projection forgets

The formula saying that some y satisfies R at x describes the shadow
of a relation R in the x direction. The y coordinate is a witness.
A disjunction allows a witness coming from either alternative. For a
conjunction one witness has to pass both tests simultaneously.

### Definition 12.1. Fibers and shadows

For R on X times Y the fiber at x is the predicate sending y to
R x y. Its shadow contains x just when that fiber is nonempty. In
a first-order structure the shadow of a definable relation is
definable because the defining formula can be prefixed by an
existential quantifier. This observation says nothing by itself
about eliminating that quantifier.

### Lemma 12.2. Distribution over a union

The shadow of a union is the union of the shadows. From a witness
on the left, choose the disjunct that holds, retaining the witness.
In reverse, a witness for either relation works for the union. For
intersection only the forward implication follows from this
argument. Both projections receive the same witness.
-/

def Shadow {X Y : Type} (R : X → Y → Prop) (x : X) : Prop := ∃ y, R x y

theorem shadow_or {X Y : Type} (R S : X → Y → Prop) (x : X) :
    Shadow (fun a b => R a b ∨ S a b) x ↔ Shadow R x ∨ Shadow S x := by
  constructor
  · rintro ⟨y, h | h⟩
    · exact Or.inl ⟨y, h⟩
    · exact Or.inr ⟨y, h⟩
  · rintro (⟨y, h⟩ | ⟨y, h⟩)
    · exact ⟨y, Or.inl h⟩
    · exact ⟨y, Or.inr h⟩

theorem shadow_and {X Y : Type} (R S : X → Y → Prop) (x : X) :
    Shadow (fun a b => R a b ∧ S a b) x → Shadow R x ∧ Shadow S x := by
  rintro ⟨y, hr, hs⟩
  exact ⟨⟨y, hr⟩, ⟨y, hs⟩⟩

/-!
### Exercise 12.3. Two full shadows

Level 2. Construct two graphs over the natural numbers whose shadows
are the whole base but whose intersection has empty shadow.

Hint. Use horizontal graphs. Make their heights disagree everywhere.

### Solution 12.3

Choose the graphs of the constant functions zero and one. At any
base point the first graph has witness zero and the second has
witness one. A common witness would equal both numbers. This
counterexample identifies the precise error in distributing an
existential quantifier over conjunction.
-/

theorem disjoint_sections (x : Nat) :
    Shadow (fun _ y : Nat => y = 0) x ∧
    Shadow (fun _ y : Nat => y = 1) x ∧
    ¬ Shadow (fun _ y : Nat => y = 0 ∧ y = 1) x := by
  refine ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ?_⟩
  rintro ⟨y, h, k⟩
  omega

/-!
### Proposition 12.4. Eliminating a witness in a strip

Given a base predicate B and two functions f and g to the natural
numbers, consider the relation with x in B and f(x) strictly below
y strictly below g(x). Its shadow consists precisely of points of
B with f(x) plus one strictly below g(x). Necessity follows since
the first permissible integer is f(x) plus one. That same integer
proves sufficiency.

What changes over the real field? Between two distinct real endpoints
in increasing order their arithmetic mean works. Hence the test
there is simply strict inequality of the endpoints. Between zero
and one these procedures give different answers. Replacing a dense
order by a discrete sample before projection can lose a whole fiber.
-/

theorem discrete_strip {X : Type} (B : X → Prop) (f g : X → Nat) (x : X) :
    Shadow (fun a y => B a ∧ f a < y ∧ y < g a) x ↔
      B x ∧ f x + 1 < g x := by
  constructor
  · rintro ⟨y, h, l, u⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h, gap⟩
    exact ⟨f x + 1, h, Nat.lt_succ_self _, gap⟩

theorem dense_strip {X Y : Type} [LT Y] (B : X → Prop)
    (f g : X → Y) (x : X)
    (trans : ∀ a b c : Y, a < b → b < c → a < c)
    (dense : ∀ a b : Y, a < b → ∃ y, a < y ∧ y < b) :
    Shadow (fun a y => B a ∧ f a < y ∧ y < g a) x ↔ B x ∧ f x < g x := by
  constructor
  · rintro ⟨y, h, l, u⟩
    exact ⟨h, trans _ _ _ l u⟩
  · rintro ⟨h, gap⟩
    obtain ⟨y, l, u⟩ := dense _ _ gap
    exact ⟨y, h, l, u⟩

/-!
The second proof separates density from transitivity. One is used
to produce a witness, the other to forget it. Neither proof calls
on the theory of real closed fields.

## 13. Cells and a uniform bound

A family of equations can have finite fibers of unbounded size.
For example the relation between natural numbers x and y given by
y at most x has exactly x plus one choices. What allows a bound
independent of the base point in an o-minimal family?

### Definition 13.1. Cylindrical cells

Start on the real line with points and nonempty open intervals,
allowing infinite endpoints. Over a cell B take either the graph
of a continuous definable function or the open band between two
continuous definable functions strictly ordered throughout B.
A band may also have one or both bounds infinite. These operations
are iterated in coordinate order. A point and a graph add no free
coordinate. An interval and a band each add one. The number of free
coordinates is the dimension of the cell.

The cell decomposition theorem for an o-minimal expansion of the
ordered real field gives a finite cylindrical decomposition compatible
with any prescribed finite collection of definable sets. Compatibility
means that each set is a union of cells. Projections to each initial
coordinate space form a decomposition there as well. We use this
theorem as a literature input. The combinatorial deduction below
starts once a finite list of graphs is available.

### Example 13.2. A fold

Consider the equation y² = x. Cut the base at zero. Over negative
x the fiber is empty because squares are nonnegative. At zero
there is one point. Over positive x the two continuous graphs are
the positive and negative square roots. They cannot remain disjoint
if both are extended to include zero. The cut separates that collision.
The maximum fiber size is two even though the disjoint description
uses three graph cells.

### Theorem 13.3. A finite list of partial graphs

Encode a partial graph by a function returning either a value or an
absence marker. Evaluating a list at x and discarding absence markers
gives a list of length at most the original length. Its entries are
precisely the values contributed by at least one graph.

Proof. An empty stack gives no entries. For a new graph the absence
case leaves the evaluated list unchanged. A present value is prepended
and increases its length by one. Membership in that list amounts to
equality with the new value or membership in the old list. These two
inductions establish the bound and the exact description. Coincident
values may occur repeatedly, which only makes the list bound looser.
-/

def fiberList {X Y : Type} (x : X) : List (X → Option Y) → List Y
  | [] => []
  | f :: fs => match f x with
    | none => fiberList x fs
    | some y => y :: fiberList x fs

theorem fiber_bound {X Y : Type} (x : X) (fs : List (X → Option Y)) :
    (fiberList x fs).length ≤ fs.length := by
  induction fs with
  | nil => exact Nat.le_refl 0
  | cons f fs ih =>
    cases h : f x with
    | none => simp only [fiberList, h, List.length_cons]; omega
    | some y =>
      simp only [fiberList, h, List.length_cons]; omega

theorem fiber_exact {X Y : Type} (x : X) (y : Y) (fs : List (X → Option Y)) :
    y ∈ fiberList x fs ↔ ∃ f ∈ fs, f x = some y := by
  induction fs with
  | nil => simp [fiberList]
  | cons f fs ih =>
    cases h : f x with
    | none => simp [fiberList, h, ih]
    | some z => simp [fiberList, h, ih, eq_comm]

/-!
### Consequence for definable families

Let a definable subset of real space with one last coordinate have
only finite fibers over the preceding coordinates. In a compatible
decomposition no band cell can be contained in it. Indeed, at any
point of the nonempty base of a band the fiber contains an open
interval, which is infinite. Every remaining cell is a graph over
its own base. Extend each graph by an absence marker elsewhere.
Theorem 13.3 gives one bound for the whole family, the number of
graph cells. This reasoning uses the geometric decomposition theorem.
The formal list lemmas do not construct a decomposition.

### Exercise 13.4. Recover a fiber without choosing a branch

Level 3. Suppose a relation is described by a finite list of partial
graphs. Prove its shadow test can be implemented by asking whether
the evaluated list has a member. What if two graphs coincide?

Hint. Use the membership equivalence in each direction. Do not
assume unique graph labels.

### Solution 13.4

A witness supplies a graph, so the forward construction gives an
entry with that value. An entry in turn supplies a graph whose
value witnesses the original relation. Repetition changes neither
existence test. For instance, two constant graphs with value 7
produce a list of length two with a single distinct value.
-/

theorem shadow_stack {X Y : Type} (fs : List (X → Option Y)) (x : X) :
    Shadow (fun a y => ∃ f ∈ fs, f a = some y) x ↔
      ∃ y, y ∈ fiberList x fs := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (fiber_exact x y fs).mpr hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (fiber_exact x y fs).mp hy⟩

theorem repeated_graph (x : Nat) :
    fiberList x [fun _ => some 7, fun _ => some 7] = [7, 7] := by
  rfl

/-!
## 14. Dimension and the direction of travel

The dimension of a nonempty definable set is the largest number
of coordinates onto which it projects with image having nonempty
interior. Projection onto zero coordinates sends any nonempty
set to the point of zero-dimensional space. Give the empty set
dimension minus infinity. The dimension theorem identifies this
definition with the largest cell dimension in a compatible
decomposition. This identification is an external result.

A graph in the plane can have just one point on each vertical
line and still project onto an interval horizontally. A vertical
segment reverses these roles. Because the definition takes the
maximum over coordinate choices, both have dimension one. To
check that neither has interior, observe that a ball about any
point permits small movements in the direction with singleton
fibers. A horizontal segment requires the vertical movement and
a vertical segment the horizontal movement.

### The monotonicity theorem and an elementary consequence

For a definable real function on an open interval there is a
finite partition into points and open intervals on which the
function is continuous and either constant or strictly monotone.
This theorem, like cell decomposition, is a structural input.
It allows decreasing pieces. Does the sampling argument of
Chapter 1 require an increasing direction?

### Lemma 14.1. Reversing the inequalities

Pull back a finite convex decomposition by a nonincreasing
sequence. If i ≤ j ≤ k, then the sampled point at j lies between
the points at k and i, in that order. Exchange the endpoints
in the proof of convexity, and induct over pieces exactly as in
Chapter 1. Both directions therefore give eventual constancy.
-/

theorem reverse_trace {X : Type} [LE X] {S : X → Prop}
    (h : Pieces S) (u : Nat → X) (hu : ∀ i j, i ≤ j → u j ≤ u i) :
    Pieces (fun i => S (u i)) := by
  induction h with
  | empty => exact Pieces.empty
  | @join A B hA _ ih =>
    apply Pieces.join (A := fun i => A (u i)) (B := fun i => B (u i))
    · intro i j k hij hjk hi hk
      exact hA (hu j k hjk) (hu i j hij) hk hi
    · exact ih

/-!
### Exercise 14.2. A finite warm-up

Level 3. Allow arbitrary motion for the first b observations. From
time b onward the path is monotone in either direction. Prove the
observed predicate still settles for a finite decomposition.

Hint. Work with the shifted sequence first. For an original time j
after the new threshold, write j as b plus a difference.

### Solution 14.2

Apply the appropriate trace theorem to the sequence starting at b.
If the shifted predicate stabilizes at a, choose b plus a in the
original clock. For j at least that large, j minus b is at least a
and adding b restores j. Use this identity in the true and the
false cases. Subtraction of natural numbers would be truncated
before b, which explains why the lower bound must precede the rewrite.
-/

theorem shift_back {P : Nat → Prop} (b : Nat)
    (h : Settles (fun i => P (b + i))) : Settles P := by
  rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
  · left
    refine ⟨b + a, ?_⟩
    intro j hj
    have t := ha (j - b) (by omega)
    simpa only [show b + (j - b) = j by omega] using t
  · right
    refine ⟨b + a, ?_⟩
    intro j hj
    have t := ha (j - b) (by omega)
    simpa only [show b + (j - b) = j by omega] using t

theorem eventual_direction {X : Type} [LE X] {S : X → Prop}
    (h : Pieces S) (u : Nat → X) (b : Nat)
    (dir : (∀ i j : Nat, i ≤ j → u (b + i) ≤ u (b + j)) ∨
           (∀ i j : Nat, i ≤ j → u (b + j) ≤ u (b + i))) :
    Settles (fun i => S (u i)) := by
  apply shift_back b
  rcases dir with inc | dec
  · exact sampled_tail h (fun i => u (b + i)) inc
  · exact pieces_settle (reverse_trace h (fun i => u (b + i)) dec)

/-!
## 15. The first fraction inside a gap

Look again at the list of Chapter 3. In increasing order its first
five entries at height 15 are zero, one third, one half, two thirds
and one. Which denominator can first enter the gap between one third
and one half? Testing all numerators is an expensive way to discover
a very small determinant.

### Definition 15.1. Oriented neighbors

Write the endpoints as a/b and c/d with b and d positive. The
neighbor condition is bc = ad + 1. The difference is then exactly
1/(bd). Conversely, for unequal rational numbers with these positive
denominators, the absolute difference is at least 1/(bd), since the
nonzero integer cross difference has absolute value at least one.
In this chapter all numerators are nonnegative.

### Theorem 15.2. The denominator barrier

If a/b and c/d are neighbors and p/q with positive denominator lies
strictly between them, then q is at least b plus d. The fraction
with numerator a plus c and denominator b plus d realizes the bound.

Proof. Multiplication by the positive denominators gives bp greater
than aq and cq greater than dp. Write the positive excesses as u
and v respectively. The cancellation we want is of the p terms,
so multiply the first excess by d and the second by b. Then

d u + b v = d(bp − aq) + b(cq − dp) = q(bc − ad) = q.

Since both excesses are positive integers, q is at least d plus b.
For the proposed mediant, the two cross differences are both bc
minus ad, hence both are one. This proves strict inclusion and
attainment. The argument did not require p/q to be in lowest terms.

The Lean proof avoids subtraction of natural numbers. Its two
inequalities are multiplied out with one unit already reserved on
each side. The auxiliary equality below is the same cancellation
with all negative terms moved across the equality sign.
-/

def Neighbors (a b c d : Nat) : Prop := b * c = a * d + 1

def BetweenFrac (a b p q c d : Nat) : Prop :=
  a * q < b * p ∧ d * p < c * q

theorem cross_balance {a b c d : Nat} (e : Neighbors a b c d)
    (p q : Nat) :
    d * (b * p) + b * (c * q) = d * (a * q) + b * (d * p) + q := by
  unfold Neighbors at e
  rw [← Nat.mul_assoc b c q, e, Nat.add_mul, Nat.one_mul]
  grind only

theorem denominator_barrier {a b c d p q : Nat} (e : Neighbors a b c d)
    (h : BetweenFrac a b p q c d) : b + d ≤ q := by
  have l := Nat.mul_le_mul_left d (show a * q + 1 ≤ b * p from h.1)
  have r := Nat.mul_le_mul_left b (show d * p + 1 ≤ c * q from h.2)
  rw [Nat.mul_add, Nat.mul_one] at l r
  have t := cross_balance e p q
  omega

theorem mediant_between {a b c d : Nat} (e : Neighbors a b c d) :
    BetweenFrac a b (a + c) (b + d) c d := by
  unfold Neighbors at e
  unfold BetweenFrac
  have l : b * (a + c) = a * (b + d) + 1 := by
    rw [Nat.mul_add, e]
    grind only
  have r : c * (b + d) = d * (a + c) + 1 := by
    rw [Nat.mul_add, Nat.mul_comm c b, e]
    grind only
  omega

/-!
### Corollary 15.3. The child intervals

The pairs on either side of the mediant again satisfy the neighbor
condition. Indeed the same two unit excesses just computed are
exactly their cross differences. This is the local reason why
repeated mediant insertion gives a recursive method. The local
statement alone does not assert that every fraction will be reached.
-/

theorem split_neighbors {a b c d : Nat} (e : Neighbors a b c d) :
    Neighbors a b (a + c) (b + d) ∧ Neighbors (a + c) (b + d) c d := by
  unfold Neighbors at *
  constructor
  · rw [Nat.mul_add, e]
    grind only
  · rw [Nat.add_mul, e]
    grind only

/-!
### Exercise 15.4. The first new point on the parabola

Level 4. Find the least graph height strictly inside the gap from
one third to one half. Does the row added at height 16 suffice?

Hint. First check the unit cross difference. Convert the denominator
answer to a graph height only after checking the candidate is reduced.

### Solution 15.4

The determinant is three minus two, so every interior denominator
is at least five. Squaring gives a lower bound of 25. The mediant
is 2/5, already reduced, and its square has denominator 25. Thus
the bound is attained. The fourth row adds points in other gaps.
This is a local threshold, whereas Chapter 3 counted the entire arc.
-/

theorem first_gap_height :
    (∀ x : Pair, Reduced x → BetweenFrac 1 3 x.1 x.2 1 2 →
      25 ≤ graphHeight x 2) ∧
    Reduced (2, 5) ∧ BetweenFrac 1 3 2 5 1 2 ∧ graphHeight (2, 5) 2 = 25 := by
  constructor
  · intro x hx h
    have e : Neighbors 1 3 1 2 := by unfold Neighbors; decide
    rw [height_power hx (d := 2) (by decide)]
    exact Nat.pow_le_pow_left (denominator_barrier e h) 2
  · unfold Reduced Nat.Coprime BetweenFrac graphHeight rawHeight powerPair
    decide

/-!
## 16. Certifying the last row without a real root

Floating point evaluation of a root is tempting when a search is
large. But a value rounded just below a perfect power boundary
discards an entire row. What evidence should accompany a claimed
last row so that a different program can check it?

### Definition 16.1. A cutoff certificate

For positive degree d and height T, a proposed cutoff N comes with
two inequalities, N to the power d at most T and the next power
strictly greater than T. The checks are exact integer comparisons.

### Theorem 16.2. Certified enumeration

Under these hypotheses the search of Chapter 5 and the list through
row N have exactly the same members. The certification determines
N uniquely. To see why, take any denominator q. If q is at most N,
its power is at most the lower checkpoint, hence at most T. Otherwise
q is at least N plus one, so its power exceeds T. This equivalence
with q at most N identifies the entire initial segment and therefore
its maximum. Applying it to the denominator of each reduced pair
proves the membership assertion. The result at T equal to zero is
an empty search even though the cutoff itself is a natural number.
-/

def Cutoff (d T N : Nat) : Prop := N ^ d ≤ T ∧ T < (N + 1) ^ d

theorem cutoff_iff {d T N : Nat} (h : Cutoff d T N) (q : Nat) :
    q ^ d ≤ T ↔ q ≤ N := by
  constructor
  · intro hq
    by_cases ok : q ≤ N
    · exact ok
    · have t := Nat.pow_le_pow_left (show N + 1 ≤ q by omega) d
      have u := h.2
      omega
  · intro hq
    exact Nat.le_trans (Nat.pow_le_pow_left hq d) h.1

theorem cutoff_unique {d T N M : Nat} (h : Cutoff d T N)
    (k : Cutoff d T M) : N = M :=
  Nat.le_antisymm ((cutoff_iff k N).mp h.1) ((cutoff_iff h M).mp k.1)

theorem certified_rows {d T N : Nat} (hd : 1 ≤ d) (h : Cutoff d T N)
    (x : Pair) : x ∈ powerSearch d T ↔ x ∈ rows N := by
  rw [powerSearch_exact _ _ _ hd, mem_rows]
  constructor
  · rintro ⟨hx, ht⟩
    rw [height_power hx hd] at ht
    exact ⟨hx, (cutoff_iff h x.2).mp ht⟩
  · rintro ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    rw [height_power hx hd]
    exact (cutoff_iff h x.2).mpr hn

/-!
### Exercise 16.3. An interval with no admissions

Level 3. For degree five, show that every integer height from 243
through 777 has the same admissible starting pairs. Describe exactly
the change at 778. Avoid constructing the list through row 778.

Hint. Check both powers adjacent to the proposed cutoff. Then compare
778 with the next checkpoint itself.

### Solution 16.3

The fifth powers of three and four are 243 and 1024. All listed
heights, including 778, fall in the same interval. There is no
change at 778. The question tests whether the end of an arbitrary
range is mistaken for a genuine jump. The five starting pairs
are those of the first three rows.
-/

theorem fifth_plateau {T : Nat} (l : 243 ≤ T) (u : T ≤ 778) (x : Pair) :
    x ∈ powerSearch 5 T ↔ x ∈ rows 3 := by
  have hc : Cutoff 5 T 3 := by
    change 243 ≤ T ∧ T < 1024
    omega
  exact certified_rows (by decide) hc x

/-!
### Application 16.4. Reconciling two earlier searches

At height eight both exponents two and three stop at row two.
At height nine the square accepts one third while the cube does
not. These checks certify the exercise of Chapter 6 directly.
A specification may scan farther than the implementation, yet the
membership theorem justifies switching between them.
-/

theorem compare_small (x : Pair) :
    (x ∈ powerSearch 2 8 ↔ x ∈ powerSearch 3 8) ∧
    (1, 3) ∈ powerSearch 2 9 ∧ (1, 3) ∉ powerSearch 3 9 := by
  constructor
  · have a : Cutoff 2 8 2 := by unfold Cutoff; decide
    have b : Cutoff 3 8 2 := by unfold Cutoff; decide
    exact (certified_rows (by decide) a x).trans
      (certified_rows (by decide) b x).symm
  · decide

/-!
## 17. Clearing a determinant one row at a time

Take three plane points with coordinates u/w and v/w in each row.
Here w is a positive integer depending on the row, and u and v are
integers. Put the three rows in the order w, u, v. Subtracting the
first point from the other two in affine coordinates shows why the
determinant measures signed double area after division by the product
of the three denominators.

### Proposition 17.1. The integral lift of a parabola point

For a parameter a/b, one convenient row is b², ab, a². Dividing
by b² recovers the row beginning with one and ending in the two
coordinates. Consequently the three-row determinant factors as
the product of the three oriented cross differences of the
parameters taken in pairs.

Proof. Expand along the first row with signs plus, minus, plus.
For parameters a/b, c/d and e/f the resulting polynomial is

b²(cd e² − c² ef) − ab(d² e² − c² f²) + a²(d² ef − cd f²).

Its terms are the six uncancelled terms of the product of
bc − ad, be − af and de − cf. Another way to discover the identity
is to multiply the Vandermonde expression of Chapter 10 by b²d²f².
The formal identity works over the integers even if a denominator
is zero. Only its interpretation in affine coordinates requires
the nonzero condition.
-/

def det3 (a b c d e f g h i : Int) : Int :=
  a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g)

def liftDet (a b c d e f : Int) : Int :=
  det3 (b^2) (a*b) (a^2) (d^2) (c*d) (c^2) (f^2) (e*f) (e^2)

theorem lift_factor (a b c d e f : Int) :
    liftDet a b c d e f = (b*c - a*d) * (b*e - a*f) * (d*e - c*f) := by
  unfold liftDet det3
  grind only

theorem lift_nonzero {a b c d e f : Int}
    (h : b*c ≠ a*d) (k : b*e ≠ a*f) (l : d*e ≠ c*f) :
    liftDet a b c d e f ≠ 0 := by
  rw [lift_factor]
  exact Int.mul_ne_zero (Int.mul_ne_zero (by omega) (by omega)) (by omega)

/-!
### Exercise 17.2. Minimum nonzero area

Level 4. Use one third, two fifths and one half in this order. Find
the integral determinant and the signed double area. Why does the
answer realize the smallest positive value allowed by these three
row denominators?

Hint. Compare the three unit cross differences. The denominator
of a determinant scales once for every row.

### Solution 17.2

The cross differences are six minus five, three minus two and five
minus four. All three are one. The product of the row denominators
is 9 times 25 times 4, which is 900. Signed double area is therefore
1/900. For fixed row denominators every signed double area is an
integer divided by 900. A positive numerator is at least one.
-/

theorem unit_lift :
    liftDet 1 3 2 5 1 2 = 1 ∧ (3 : Int)^2 * 5^2 * 2^2 = 900 := by
  decide

theorem least_lift (z : Int) (hz : 0 < z) : liftDet 1 3 2 5 1 2 ≤ z := by
  rw [unit_lift.1]
  omega

/-!
### A warning about coordinate heights

A rational point of height at most T has reduced coordinates p/q
and r/s with q and s at most T. A valid common row denominator is
qs, potentially as large as T². For the parabola one has the sharper
choice q² already bounded by T. Conflating the general and the special
case loses a power of T in each row and can invalidate a counting
argument. The next step deliberately starts with the general bound.
-/


/-!
## 18. Small intervals and large denominators

Chapter 17 gave a lower bound on a nonzero area. Three nearby
points on a smooth arc make a very small triangle. How close must
they be before arithmetic forces the area to vanish?

### Lemma 18.1. An estimate using two applications of Rolle

Let f have two continuous derivatives on an interval and let M
bound the absolute value of its second derivative. For a less
than b less than c in the interval write D for the determinant
of the three rows consisting of one, the argument and its value.
Then the absolute value of D is at most

(M/2)(b − a)(c − a)(c − b).

Proof. Interpolate the three values by a quadratic P. One can first
fit the line through the first two points, then add a multiple A of
the polynomial with factors x minus a and x minus b to fit the
third. This is possible since neither factor vanishes at c.
Subtracting a linear combination of the first two columns leaves
the determinant unchanged. The last column can therefore be
replaced by A times the squares, giving the product of Chapter 10
multiplied by A. The real identity follows by the same expansion.

The difference f minus P vanishes at the three points. Rolle gives
one zero of its derivative in each of the two intervening open
intervals. A second application gives a point where its second
derivative vanishes. There f has second derivative 2A. Thus the
absolute value of A is at most M/2, proving the estimate.

Equal abscissas on a graph give repeated rows and determinant zero.
The order imposed above fixes a sign. Taking absolute values permits
all other orders.

### Proposition 18.2. A strict integral test

If the three common row denominators are at most H and the interval
has length L, the lifted integer has absolute value at most
H³ M L³ / 2. A strict upper bound below one forces it to vanish.
A non-strict upper bound of one only limits the possible signed
values to minus one, zero and one. Chapter 17 already supplied
an integral determinant equal to one.

For the following discrete form take L at most 1/K with K a
positive integer. Suppose an estimate for a nonnegative integer z
has been cleared to give 2K³ z at most H³ M. If H³ M is strictly
less than 2K³, then z is zero. Indeed z at least one forces the
left side to be at least 2K³. The formal calculation begins after
the analytic estimate. No differentiation theorem is asserted by it.
-/

theorem integer_squeeze {z scale bound : Nat}
    (small : scale * z ≤ bound) (gap : bound < scale) : z = 0 := by
  by_cases h : z = 0
  · exact h
  · have k := Nat.mul_le_mul_left scale (show 1 ≤ z by omega)
    rw [Nat.mul_one] at k
    omega

theorem triangle_squeeze {K H M z : Nat}
    (estimate : 2 * K^3 * z ≤ H^3 * M)
    (short : H^3 * M < 2 * K^3) : z = 0 :=
  integer_squeeze estimate short

/-!
### Exercise 18.3. Failure at equality

Level 2. Exhibit positive integral data satisfying the cleared
estimate with z nonzero and equality at the cutoff. State what
this disproves.

Hint. Set both scales equal to one. Solve for M last.

### Solution 18.3

Set H and K to one, M to two and z to one. Both sides of the
estimate equal two. The numerical hypotheses with a weak cutoff
cannot force vanishing. This example concerns the logic of the
inequalities. It does not assert that a triangle saturates every
intermediate geometric estimate.
-/

theorem equality_obstruction :
    ∃ K H M z : Nat, K > 0 ∧ H > 0 ∧ M > 0 ∧ z > 0 ∧
      2 * K^3 * z ≤ H^3 * M ∧ H^3 * M = 2 * K^3 :=
  ⟨1, 1, 2, 1, by decide⟩

/-!
## 19. Trading degree for a smaller exponent

The preceding calculation forced points onto lines. Using a general
coordinate height T gives H at most T², so lengths on the order
of T to the power minus two may be necessary for that test.
Covering a unit interval at that resolution is expensive. We now
allow a polynomial of degree d instead of a line. The polynomial
can change from interval to interval.

### Lemma 19.1. The evaluation matrix

Take all monomials in two variables of total degree at most d.
There are m = (d + 1)(d + 2)/2 of them, since degree j contributes
j plus one. A set of plane points lies on a nonzero polynomial of
degree at most d exactly when the rows of their monomial evaluations
span a space of dimension less than m. Indeed, a coefficient vector
annihilated by every row is precisely such a relation. Gaussian
elimination gives a nonzero solution if and only if the rank is
less than the number of columns. If the rank is m, successive
selection outside the span of the previously selected rows gives
m rows with nonzero determinant. This argument works for an
infinite set of points as well.

At a point with reduced coordinates p/q and r/s of height at most
T, multiplying the row by the dth power of qs clears every entry.
For a monomial with exponents i,j the scaled value is

p^i r^j q^(d − i) s^(d − j).

Thus a nonzero determinant on m rows has absolute value at least
T raised to the power −2dm. Clearing the whole matrix with a
single product in every row would give a much weaker bound.

### Lemma 19.2. A divided difference estimate

Let m scalar functions have derivatives of orders zero through
m minus one bounded in absolute value by B on an open interval.
On m arguments inside a subinterval of length L their evaluation
determinant has absolute value at most

m! B^m L^(m(m − 1)/2).

Proof. Repeated arguments give equal rows. Otherwise order the
arguments from the first through the last. Interpolate each function at these
arguments in the Newton basis. The polynomial of index k is the
product of x minus the first k arguments, starting with the
constant one for k equal to zero. The evaluation matrix factors
as the lower triangular matrix of basis evaluations times the
matrix of coefficients, one column per function.

The product of the diagonal entries is the product of all pairwise
positive differences. Its absolute value is at most the stated
power of L. For each k the coefficient is the leading coefficient
of the interpolant at the first k plus one arguments. For k positive,
subtract that interpolant from the function. Applying Rolle k times
gives a point where the kth derivative equals k! times the coefficient.
Consequently its absolute value is at most B divided by k!. At k
zero the value itself is bounded by B. Expanding the coefficient
determinant into m! signed products proves the claim.

### Theorem 19.3. A polynomial cover for a smooth chart

Let a map from the open unit interval into the plane have bounded
continuous derivatives through order m minus one, including order
zero. For d positive its rational image points of height at most
T, with T at least one, are covered by at most C times T raised
to the power 4d/(m − 1) algebraic curves of degree at most d.
Here C may depend on the map and on d.

Proof. Compose each monomial with the map. The product rule and the
finite number of factors and derivatives give one bound B at least
one for Lemma 19.2. Put E = m(m − 1)/2. Choose a positive constant
c at most one so that m! B^m c^E is less than one. Partition the
parameter interval into at most one plus the reciprocal of

L = c T^(−2dm/E)

pieces of length at most L. Arbitrarily assign shared endpoints
to one piece. On each piece the analytic bound is strictly smaller
than the arithmetic lower bound of Lemma 19.1. All m-row determinants
vanish. The rank argument supplies one polynomial per piece,
including pieces with fewer than m points. The identity
2dm/E = 4d/(m − 1) proves the assertion.

The key arithmetic identity is 2(m − 1) = d(d + 3). Thus the exponent simplifies to
8/(d + 3). It tends to zero although the derivative order increases.
The following integer identities avoid division by d and record the
comparison with any positive reciprocal target. They cover only
the exponent calculation in this argument.
-/

theorem column_identity (d : Nat) :
    (d + 1) * (d + 2) = d * (d + 3) + 2 := by
  grind only

theorem exponent_identity {m d : Nat}
    (cols : 2 * m = (d + 1) * (d + 2)) :
    2 * m = d * (d + 3) + 2 := by
  rw [cols, column_identity]

theorem beat_reciprocal (n : Nat) :
    ∃ d : Nat, 0 < d ∧ 8 * n < d + 3 := by
  exact ⟨8 * n + 1, by omega⟩

/-!
### Exercise 19.4. A strict exponent budget

Level 3. Find the smallest positive d giving a covering exponent
strictly below one tenth. How many columns are needed?

Hint. Keep the inequality strict. Count monomials only after the
degree has been chosen.

### Solution 19.4

Cross multiplication gives 80 less than d plus three. Hence 78
is the first degree that works. The number of columns is 79 times
80 divided by two, or 3160. A bound on 3159 derivatives is a real
cost of this argument. The small exponent alone gives little
information about the implied constant.
-/

theorem tenth_budget (d : Nat) :
    (8 * 10 < d + 3 ↔ 78 ≤ d) ∧ (78 + 1) * (78 + 2) = 2 * 3160 := by
  omega


/-!
## 20. Which points survive an algebraic cover?

A polynomial that contains a subarc of a curve may contain infinitely
many of its rational points. So far the proof has replaced a point
count by an equation count. A second idea is needed.

### Definition 20.1. The algebraic part

For X in real n-space write Xalg for the union of all connected
positive-dimensional semialgebraic subsets of X and Xtr for its
complement in X. All real coefficients are permitted in these
semialgebraic subsets. This definition is internal to X. A line
passing through a point of X need not put that point into Xalg.
A nondegenerate line segment contained in X does so for all its
points, endpoints included.

A mixed example is the union of the closed parabola arc from
Chapter 2 and the isolated point with coordinates two and two.
The arc is connected and semialgebraic. Any connected subset
containing the isolated point and another point would be separated
by the singleton and its complement. Thus Xtr consists of just the
isolated point. Its contribution to the counting function changes
from zero to one at height two.

### Lemma 20.2. What is left on a plane algebraic curve

Fix an o-minimal expansion of the real field and a definable plane
set X. For every positive degree bound d there is an integer B
such that any nonzero polynomial P of degree at most d has at most
B zeros in Xtr.

Proof. Consider the definable family of intersections of X with
the zero sets, using polynomial coefficients as parameters. The
number of isolated points in each intersection is uniformly bounded.
Indeed isolation can be expressed by the existence of a positive
radius within which no distinct point lies. Cell decomposition
gives a finite decomposition of this parameterized set of isolated
points with parameters first. Over any fixed parameter there can
be no cell with a free coordinate, since such a cell in the fiber
would have nonisolated points. The number of cells bounds the count.

It remains to show that a nonisolated point of an intersection is
in Xalg. A nonzero plane polynomial has zero set with empty interior.
Otherwise it vanishes on a rectangle. For each fixed first coordinate
in the rectangle, every coefficient as a polynomial in the second
coordinate must vanish, since a nonzero univariate polynomial has
only finitely many roots. Each coefficient polynomial then vanishes
on an interval and is identically zero, a contradiction.

Decompose the zero set into finitely many semialgebraic points
and one-dimensional cells by semialgebraic cell decomposition.
Each such cell is a graph over an interval or a vertical interval.
Intersect it with X. Under its free coordinate the result is a
definable subset of the line, hence a finite union of points and
intervals. The corresponding pieces of the cell are semialgebraic,
since the cell was semialgebraic and interval endpoints may be real.
Thus the intersection is a finite union of singletons and connected
semialgebraic arcs. A nonisolated point must lie in the closure of
one of the arcs. Adjoining that point gives a connected semialgebraic
subset still inside X. Indeed any separation would separate the arc
or isolate the added point from its closure. This proves the lemma.

### Theorem 20.3. The plane curve estimate

For a bounded definable set X in the plane of dimension at most one
and each positive real ε there is a constant C such that for all
T at least one, the number of rational points in Xtr of coordinate
height at most T is at most C times T^ε.

Proof. The zero-dimensional case is finite by cell decomposition.
In dimension one choose d with 8/(d + 3) below ε. Use the
o-minimal parameterization theorem in its bounded derivative
form, as proved in the treatment by Bhardwaj and van den Dries.
For the finite derivative order required in Chapter 19 it supplies
finitely many charts on the open unit interval with bounded
derivatives through that order, together with any required isolated
points. A bounded box can first be rescaled to a unit box and the
charts scaled back before applying the arithmetic argument.

Apply Theorem 19.3 to each chart. The sum of the cover sizes is
bounded by a constant times T^ε. Lemma 20.2 bounds the contribution
per equation by a single constant depending on X and d. Multiply
these bounds and absorb isolated points into the constant. Overlap
can only make the sum overcount. This finishes the proof conditional
on the cited structural results.

### Exercise 20.4. A cover with overlap

Level 3. For finite lists of candidate points, prove that if each
list has length at most B, the length after concatenation is at
most the number of lists times B. Explain why this direction of
the bound is appropriate even if a point occurs on several curves.

Hint. Remove the first list. Compare its length to one additional B.

### Solution 20.4

The empty family contributes zero. Concatenation adds the length
of the first list to the length from the remaining family, bounded
respectively by B and the smaller product. Their sum is the desired
product. Every distinct point contributes at least one occurrence.
A lower bound for occurrences would be insufficient for distinct
points without control of multiplicities.
-/

theorem cover_length {X : Type} (sets : List (List X)) (B : Nat)
    (h : ∀ s ∈ sets, s.length ≤ B) :
    sets.flatten.length ≤ sets.length * B := by
  induction sets with
  | nil => simp
  | cons s ss ih =>
    have a := h s (by simp)
    have b := ih (fun t ht => h t (by simp [ht]))
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-!
## 21. From a torsion point to many rational lifts

The torus obtained by identifying real numbers that differ by an
integer is a useful rehearsal for an abelian variety. Its identity
is the class of zero. A class is torsion if a positive multiple is
the identity. The least positive multiple with that property is its
order. Work in the half-open interval from zero inclusive to one
exclusive, so each class has exactly one representative.

### Proposition 21.1. The denominator detects the order

For a reduced fraction p/q in this interval a positive integer n
kills the class exactly when q divides n. Indeed killing the class
means that np/q is integral, or that q divides np. Coprimality
removes p by Euclid's lemma. Conversely a multiple of q plainly
works. Thus q itself kills the class and every positive killing
integer is at least q. At zero the reduced denominator is one.

For a tuple, n must kill every coordinate. Consequently its order
is the least common multiple of the reduced denominators. Each
denominator divides the order, so the coordinate height is at most
the order. Equality can fail. The pair one half and one third has
order six and height only three.
-/

def Kills (x : Pair) (n : Nat) : Prop := x.2 ∣ x.1 * n

theorem kills_iff {x : Pair} (h : Reduced x) (n : Nat) :
    Kills x n ↔ x.2 ∣ n := by
  constructor
  · intro hn
    exact h.2.2.symm.dvd_of_dvd_mul_left hn
  · rintro ⟨k, hk⟩
    unfold Kills
    exact ⟨x.1 * k, by rw [hk, ← Nat.mul_assoc, Nat.mul_comm x.1, Nat.mul_assoc]⟩

theorem order_bound {x : Pair} (h : Reduced x) {n : Nat}
    (pos : 0 < n) (kill : Kills x n) : rawHeight x ≤ n := by
  rw [unit_height h]
  exact Nat.le_of_dvd pos ((kills_iff h n).mp kill)

theorem two_coordinates (n : Nat) :
    (Kills (1, 2) n ∧ Kills (1, 3) n) ↔ 6 ∣ n := by
  change (2 ∣ 1 * n ∧ 3 ∣ 1 * n) ↔ 6 ∣ n
  omega

/-!
### The orbit comparison

Over the complex numbers an abelian variety of dimension g is
analytically a complex vector space modulo a lattice of rank 2g.
Choose a lattice basis and use real coordinates in a half-open unit
box. Torsion points of order n lift to rational coordinates of
height at most n by the preceding calculation. Distinct points
give distinct representatives. The inverse image of an algebraic
subvariety in this box is definable using restricted analytic
functions. One justification is to cover the closed box by finitely
many smaller boxes on which the analytic uniformization lands in
affine charts and extends analytically past each smaller closure.
The half-open boundary is imposed by inequalities.

Suppose the variety, the subvariety and the group law are defined
over a number field K. All conjugates over K of a torsion point
on the subvariety still belong to it and have the same exact order.
For an automorphism, any smaller order of the image would give a
smaller order of the original point on applying the inverse.

In the special case that the lifted set has empty algebraic part,
a lower bound c n^δ on the number of distinct conjugates, for
positive constants c and δ, contradicts Pila–Wilkie for arbitrarily
large n. Choose ε equal to δ/2. The two bounds give n^(δ/2) at
most C/c. Thus orders are bounded. For each bounded order only
finitely many grid points are available in the box. This proves
finiteness under the stated hypotheses.

The full Manin–Mumford theorem describes the Zariski closure of the
torsion points as a finite union of translates of abelian subvarieties
by torsion points. The arithmetic lower bound and the passage from
semialgebraic arcs in the lift to algebraic subgroups are substantial
ingredients. The paper of Pila and Zannier develops those steps.
The special case above leaves them as external inputs.

### Exercise 21.2. Boundary duplication

Level 2. For a fixed positive killing integer n, show that the
representatives k/n for k less than
n are distinct modulo one. Why is the endpoint k equal to n excluded?

Hint. An integer multiple of n cannot be strictly between zero and n.

### Solution 21.2

Two numerators in the half-open range have residues equal to
themselves. Equal residues therefore imply equal numerators. Adding
the right endpoint would give n modulo n equal to zero, the same
residue as the left endpoint.
-/

theorem unique_residue {a b n : Nat} (ha : a < n) (hb : b < n)
    (e : a % n = b % n) : a = b := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  exact e

theorem boundary_duplicate (n : Nat) : n % n = 0 % n := by
  simp

/-!
## 22. Quadratic parameters in a modular domain

On the upper half-plane the modular invariant j identifies points
related by the modular group. Fix a representative τ with absolute
real part at most one half and modulus at least one. Opposite edges
may still represent the same orbit. One may choose one of each
identified boundary pair. All estimates below hold before this
tie is broken.

### Definition 22.1. An imaginary quadratic parameter

Write a primitive integral quadratic equation for τ as

a τ² + b τ + c = 0,

where a is positive and b² is strictly smaller than 4ac. Primitive
means that the three coefficients have greatest common divisor one.
Write D = 4ac − b² for the absolute discriminant. The upper root
is the sum of −b and i times the positive square root of D, all
divided by 2a. The conjugate root has the opposite imaginary part,
so the product of the roots is the squared modulus c/a.

### Lemma 22.2. Reduction controls the coefficients

The conditions on real part and modulus say that the absolute value
of b is at most a and a is at most c. Put u equal to the absolute
value of b. Since u² is at most a² and a² at most ac,

D = 4ac − u² ≥ 3ac ≥ 3c.

The last step uses a at least one. Thus every coefficient in
absolute value is at most D/3. The estimate is sharp for the form
with coefficients one, one, one. In the formal calculation D is
specified by an addition identity to avoid truncated subtraction.
Primitivity is unused in this bound. It matters for choosing an
intrinsic discriminant.
-/

theorem reduced_form_bound {a u c D : Nat}
    (pos : 1 ≤ a) (middle : u ≤ a) (outer : a ≤ c)
    (disc : D + u * u = 4 * a * c) :
    3 * a * c ≤ D ∧ 3 * c ≤ D ∧ 3 * u ≤ D := by
  have h := Nat.mul_le_mul middle (Nat.le_trans middle outer)
  have k := Nat.mul_le_mul_right c pos
  rw [Nat.one_mul] at k
  rw [Nat.mul_assoc] at disc
  rw [Nat.mul_assoc]
  omega

theorem sharp_form :
    ∃ a u c D : Nat, 1 ≤ a ∧ u ≤ a ∧ a ≤ c ∧
      D + u * u = 4 * a * c ∧ 3 * c = D :=
  ⟨1, 1, 1, 3, by decide⟩

/-!
### Exercise 22.3. Two lifts at discriminant 23

Level 3. Check the forms with coefficients (1,1,6) and (2,1,3).
Compute their real parts and squared moduli. Does the absolute
discriminant determine the point in the fundamental region?

Hint. Compare the products ac first. The denominator of the real
part is twice a.

### Solution 22.3

Both products are six, so both absolute discriminants are 23.
The real parts are minus one half and minus one quarter, and the
squared moduli are six and three halves. Both forms satisfy the
reduction inequalities and are primitive since the middle coefficient
is one. The second point is interior and the first on a vertical
edge. They are distinct even after the boundary convention because
the interior point is not on a paired edge.
-/

theorem discriminant_examples :
    (23 : Nat) + 1^2 = 4 * 1 * 6 ∧ 23 + 1^2 = 4 * 2 * 3 ∧
    1 ≤ (6 : Nat) ∧ 1 ≤ (2 : Nat) ∧ 2 ≤ (3 : Nat) ∧
    2 * (1 : Nat) ≠ 2 * 2 := by
  decide

/-!
### Why the modular argument needs a different count

A torsion lift was rational in real coordinates. The imaginary part
of the first lift above is the square root of 23 divided by two.
It is algebraic of degree two. A theorem counting only rational
coordinates need not see it at all.

The modular argument uses definability of j on a fundamental domain,
an algebraic point counting theorem and arithmetic estimates for
orbits of special points. Definability here uses the structure with
restricted analytic functions and the unrestricted real exponential.
At the cusp one uses the parameter exp(2πiτ). Its angular variable
ranges in a bounded interval and its modulus is exp of minus 2π
times the imaginary part. After multiplying j by the cusp parameter,
the pole is removed and the remaining power series extends past the
closed disk needed on the domain. This explains why bounded angle
and an unrestricted real exponential occur in the same argument.

Treat the analytic properties of j as inputs from T7. The modular
application and its precise special subvarieties are developed in
Pila's 2011 paper. No assertion about the size of an orbit follows
from the coefficient inequality alone.
-/


/-!
## 23. Induction in the ambient dimension

A plane polynomial cuts out a set of dimension at most one. In
three-space a polynomial may leave an entire surface. Why should
passing to an auxiliary equation reduce the difficulty when the
original set already lies on some surface?

### Theorem 23.1. Pila–Wilkie, uniform rational form

Let X be a definable family of subsets of real n-space in a fixed
o-minimal expansion of the real field. For every positive ε there
is a constant C depending on the family and ε such that, for every
parameter s and every T at least one, the number of rational points
of height at most T in the transcendental part of the fiber at s is at most
C T^ε. The height of a reduced signed fraction is the maximum of
the absolute numerator and positive denominator. For tuples take
the largest coordinate height.

Three quantifiers matter. We fix the family before choosing C.
We allow a new C for every ε. We must use that same C for all
fibers and all heights. No effective procedure for computing C is
part of this statement.

### A reduction using the uniform hypersurface theorem

Here is the proof from two structural inputs. The first is uniform
semialgebraic cell decomposition, applied to hypersurfaces of bounded
degree. The second combines parameterization and the multivariable
determinant estimate. For a definable family inside a fixed bounded
box in dimension n with every fiber of empty interior, and any
positive η, the rational points of each fiber up to height T lie
on at most A T^η nonzero polynomial zero sets, of degree at most e.
The constants A and e are uniform over the parameters. These inputs
are established in the references by van den Dries and by Bhardwaj
and van den Dries. Chapter 19 proves the one-parameter determinant
step independently.

First make coordinates bounded by splitting each axis into the
closed interval from minus one to one and two exterior
rays. Use reciprocation on exterior coordinates. The resulting maps
on these pieces are semialgebraic homeomorphisms preserving rational
height. A connected positive-dimensional semialgebraic witness in
a transformed piece lifts to one in the original set. Thus bounding
the transformed pieces suffices. Remove the interior of each
transformed set, since each interior point lies on a small segment
there. This reduction can only enlarge the target among the
remaining points. The set left after removing the interior has
empty interior and is definable uniformly by the ball criterion.

Induct on n. In dimension zero there is at most one point. For the
step take η equal to ε/2. Apply the covering input. Each hypersurface
has empty interior by the polynomial argument in Chapter 20 applied
inductively to its coefficients. Decompose it into a uniformly
bounded number of semialgebraic cells. The projection of a cell
onto its free coordinates has a continuous semialgebraic inverse
and its target dimension is less than n.

Intersect the fiber with the cell and project this intersection.
A point originally in the transcendental part must still be in the
transcendental part of this projected intersection. Otherwise lift
the semialgebraic witness through the inverse. Connectedness and
positive dimension survive because this is a homeomorphism. The
lift need not preserve rationality. Rationality and the height bound
are used only in the forward direction, where coordinates are
discarded. Injectivity prevents a loss in counting.

The projected sets now range over finitely many definable families
with both the original parameters and the polynomial coefficients
as parameters. This follows by decomposing the universal hypersurface
with coefficients first. The induction hypothesis bounds each count
by B T^η with B independent of those coefficients. Multiply by the
number of cells and then by A T^η. Summing the finitely many
coordinate pieces gives the claimed bound because twice η equals ε.
This proves the reduction.

### Exercise 23.2. A one-way implication

Level 4. Abstract a witness relation by predicates A and B on two
spaces. If every B-witness at the image lifts to an A-witness at
the original point, show that absence of A descends. Is the converse
valid without an extra hypothesis?

Hint. Use contraposition. For the converse take one space with a
witness everywhere and the other with none.

### Solution 23.2

Given a witness at the image, lift it. This contradicts absence
at the original point. For failure of the converse use the identity
function on natural numbers, A always true and B always false. The
lifting implication holds vacuously, but absence of B tells us
nothing about absence of A. This logical lemma isolates the direction
of the argument. It does not supply a geometric lifting map.
-/

theorem descend_absence {X Y : Type} (p : X → Y)
    (A : X → Prop) (B : Y → Prop)
    (lift : ∀ x, B (p x) → A x) {x : X} (h : ¬ A x) : ¬ B (p x) :=
  fun b => h (lift x b)

theorem absence_not_reflected :
    ∃ A B : Nat → Prop, (∀ x, B x → A x) ∧ ¬ B 0 ∧ A 0 :=
  ⟨fun _ => True, fun _ => False, fun _ _ => trivial, id, trivial⟩

/-!
### Definition 23.3. Counting a whole family at once

We can separate the counting argument from the geometry that
produces the covers. For an index set I, let F assign a natural
number F i T to each parameter i and each natural height T. One
example takes i to be a polynomial coefficient vector and F i T
to count the rational points surviving the intersection in the
preceding proof. The parameters themselves may be real.

A power estimate of order k, for k positive, means that some
natural A works simultaneously for every i and every T at least
one in the inequality

(F i T)^k ≤ A T.

We say that F has subpower growth if it admits a power estimate
of every positive integral order. Dependence of A on k is allowed.
For example, a family with at most seven points in every fiber
has A equal to seven to the power k. Requiring a single A for
all k would already exclude the constant count two, by taking
T equal to one.

Why use this convention? A uniform real bound C times T^(1/k)
gives the displayed inequality on raising to the kth power and
rounding C^k up. Conversely, given a positive ε, choose a positive
integer k with 1/k at most ε. Taking a kth root gives an upper
bound with constant A^(1/k) and exponent 1/k. Increasing the
exponent to ε preserves the inequality because T is at least
one. In a rational point count with integral heights we may also
replace a real threshold by its integer part. No fractional powers
are needed inside the induction below.

The qualification about integral heights is important. For an
arbitrary real-valued height the count at the rounded-down threshold
may omit points. Rounding up instead always gives an upper bound
for a nested search, at the cost of replacing T by at most twice T
when T is at least one.
-/

def PowerEstimate {I : Type} (F : I → Nat → Nat) (k : Nat) : Prop :=
  ∃ A : Nat, ∀ i T, 0 < T → F i T ^ k ≤ A * T

def Subpower {I : Type} (F : I → Nat → Nat) : Prop :=
  ∀ k : Nat, 0 < k → PowerEstimate F k

def UniformCap {I : Type} (F : I → Nat → Nat) : Prop :=
  ∃ B : Nat, ∀ i T, 0 < T → F i T ≤ B

theorem cap_subpower {I : Type} {F : I → Nat → Nat}
    (h : UniformCap F) : Subpower F := by
  obtain ⟨B, hB⟩ := h
  intro k _
  refine ⟨B^k, ?_⟩
  intro i T pos
  have b := Nat.mul_le_mul_left (B^k) (show 1 ≤ T from pos)
  rw [Nat.mul_one] at b
  exact Nat.le_trans (Nat.pow_le_pow_left (hB i T pos) k) b

/-!
### Lemma 23.4. Doubling the order pays for a product

Suppose x and y are natural numbers with x^(2k) at most A T
and y^(2k) at most B T. Then

(xy)^k ≤ (A + B) T.

A direct multiplication of the two assumptions puts T² on the
right. Taking a square root would work but would take us outside
the arithmetic of natural numbers. Instead compare the factors.
If x is at most y then xy is at most y² and its kth power is at
most y^(2k). The other ordering gives the bound x^(2k). In fact
the larger of A and B suffices. The sum avoids a case distinction
in the constant used later.

For example, with k equal to two, T equal to 81, x equal to
three and y equal to six, the fourth powers are 81 and 1296.
We can take A equal to one and B equal to sixteen. The square
of the product is 324. The estimate deliberately leaves slack.
What matters is that only one factor of T remains on the right.
-/

theorem product_estimate {x y A B T k : Nat}
    (hx : x^(2*k) ≤ A*T) (hy : y^(2*k) ≤ B*T) :
    (x*y)^k ≤ (A+B)*T := by
  rw [Nat.pow_mul, Nat.pow_two] at hx hy
  rw [Nat.add_mul]
  rcases Nat.le_total x y with h | h
  · have m := Nat.pow_le_pow_left (Nat.mul_le_mul_right y h) k
    exact Nat.le_trans m (Nat.le_trans hy (by omega))
  · have m := Nat.pow_le_pow_left (Nat.mul_le_mul_left x h) k
    exact Nat.le_trans m (Nat.le_trans hx (by omega))

/-!
### A bound from the largest child

Fix a parent count F, a function R bounding the number of pieces
and a family G of possible counts on a piece. For each i and T
with positive count suppose there is some child j for which

F i T ≤ R i T times G j T.

In the geometric argument one obtains this inequality as follows.
Enumerate the pieces, keeping their repetitions. Assign every
point to the first piece that covers it. Within a piece the free
coordinates distinguish the assigned points. Its assigned count
therefore does not exceed the corresponding projected count.
A finite nonempty list of projected counts has a largest entry.
It can be found by retaining the larger of the first two entries
and repeating until only one remains. Multiplying that entry by
the length of the list bounds the sum.

There is no need to select a favorite child for the entire proof.
The maximizing j may vary with both i and T. A child need not
even exist when F i T vanishes. The first alternative in the
definition handles this case, including an empty index type J.

For a fixed k, a power estimate of order 2k for R and another
of order 2k for G give one of order k for F. Choose the two
constants before inspecting i and T. The zero case is immediate
since k is positive. In the other case take the particular j
and apply Lemma 23.4 with the two chosen constants.
-/

def DominatedByCover {I J : Type}
    (F R : I → Nat → Nat) (G : J → Nat → Nat) : Prop :=
  ∀ i T, 0 < T →
    F i T = 0 ∨ ∃ j, F i T ≤ R i T * G j T

theorem estimate_from_cover {I J : Type}
    {F R : I → Nat → Nat} {G : J → Nat → Nat} {k : Nat}
    (pos : 0 < k) (r : PowerEstimate R (2*k))
    (g : PowerEstimate G (2*k)) (h : DominatedByCover F R G) :
    PowerEstimate F k := by
  obtain ⟨A, hA⟩ := r
  obtain ⟨B, hB⟩ := g
  refine ⟨A+B, ?_⟩
  intro i T ht
  rcases h i T ht with z | ⟨j, hj⟩
  · rw [z, Nat.zero_pow (by omega : k ≠ 0)]
    exact Nat.zero_le _
  · exact Nat.le_trans (Nat.pow_le_pow_left hj k)
      (product_estimate (hA i T ht) (hB j T ht))

/-!
### Theorem 23.5. An induction on the depth of a cover

Here is the precise numerical theorem used by a descent through
ambient dimensions. At depth zero require a uniform cap. At
depth n plus one, for every positive order k, require a piece
bound R satisfying a power estimate of order 2k, a family G of
depth n, and domination by this cover in the preceding sense.
Then a family of any finite depth has subpower growth.

Both R and the entire family G may change when we change k.
For instance, a smaller desired exponent calls for polynomials of
higher degree. That changes the dimension of the coefficient space.
To describe this honestly we allow even the index type J to be
chosen after k. The cap at a leaf must still hold uniformly over
the chosen index type.

Proof. At depth zero use the kth power of the cap. Suppose the
assertion holds for every index type at depth n. To prove the
estimate at order k choose the cover supplied at that order.
The induction hypothesis for its family G gives an estimate at
every order, in particular at 2k. The assumed estimate for R is
already at that order. Apply the preceding product argument.
This proves the required estimate for the arbitrarily chosen k.

A useful diagnostic is to follow a request for order five through
a depth-three cover. The three piece bounds are asked for orders
ten, twenty and forty. The leaf cap is raised to the fortieth
power. Feeding only order five into all three levels would not
justify the conclusion. In the next proof the type and the family
are introduced after induction precisely to allow the induction
hypothesis to work for the new family.
-/

def CoverDepth : Nat → (I : Type) → (I → Nat → Nat) → Prop
  | 0, _, F => UniformCap F
  | n+1, I, F => ∀ k : Nat, 0 < k →
      ∃ (J : Type) (R : I → Nat → Nat) (G : J → Nat → Nat),
        PowerEstimate R (2*k) ∧ CoverDepth n J G ∧ DominatedByCover F R G

theorem subpower_of_depth (n : Nat) :
    ∀ (I : Type) (F : I → Nat → Nat), CoverDepth n I F → Subpower F := by
  induction n with
  | zero =>
    intro I F h
    rw [CoverDepth] at h
    exact cap_subpower h
  | succ n ih =>
    intro I F h k pos
    rw [CoverDepth] at h
    obtain ⟨J, R, G, r, lower, cover⟩ := h k pos
    have g := ih J G lower
    exact estimate_from_cover pos r (g (2*k) (by omega)) cover

/-!
The hypothesis is useful only if it can be supplied for the
family at hand. In Theorem 23.1 the depth decreases when a
hypersurface cell is mapped to its free coordinates. One may
pad unused coordinates by zeros so every child in one step lives
in the same smaller space. Zero coordinates preserve the height
bound for T at least one. A finite choice of coordinate projections
can be carried as an additional parameter.

A cover by A times T^(1/(2k)) equations with at most M cells
per equation gives the required power estimate for the actual
number R of pieces. Its constant may be taken to be the least
integer at least (AM)^(2k). Thus the arithmetic proof above
accepts the form of control delivered by the geometric theorem.
Constructing such a cover from a definable set remains the
separate parameterization and determinant problem.

### Exercise 23.6. A maximum that escapes every fixed parameter

Level 4. For nonnegative integers i let G i T be the smaller of
i and T. Show that each individual counting function has subpower
growth with i fixed. Disprove the uniform conclusion. Finally
show that with just one piece at each height the parent count T
is dominated by this family.

Hint. In the proposed estimate of order two, let the parameter
move with the height. Choose the height after the constant.

### Solution 23.6

For fixed i, the cap i works at all heights. We use a one-element
index type to express this as a family with no varying parameter.
For a uniform estimate at order two, let A be a proposed constant,
take T equal to A plus one and choose i equal to T. The required
inequality is T² at most A T, contradicting T positive and larger
than A. For the parent, choose that same parameter T at every
height. The count on its only piece is exactly T. This example
shows why proving a separate estimate for each projected
intersection would leave a gap in the dimension induction.
-/

theorem fixed_child (i : Nat) :
    Subpower (fun (_ : Unit) (T : Nat) => min i T) := by
  apply cap_subpower
  refine ⟨i, ?_⟩
  intro _ T _
  change min i T ≤ i
  omega

theorem escaping_maximum :
    ¬ Subpower (fun (i T : Nat) => min i T) := by
  intro h
  obtain ⟨A, bound⟩ := h 2 (by decide)
  have b := bound (A+1) (A+1) (by omega)
  change min (A+1) (A+1) ^ 2 ≤ A * (A+1) at b
  rw [show min (A+1) (A+1) = A+1 by omega, Nat.pow_two] at b
  exact Nat.not_lt_of_ge b (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_succ_self A) (by omega))

theorem one_moving_piece :
    DominatedByCover (fun (_ : Unit) T => T)
      (fun _ _ => 1) (fun (i T : Nat) => min i T) := by
  intro _ T _
  right
  refine ⟨T, ?_⟩
  change T ≤ 1 * min T T
  omega


/-!
## 24. Algebraic entries and rational coefficient vectors

Consider the graph of a positive square root. At an integer argument
its ordinate can have degree two even though the argument is rational.
Could we count algebraic points merely by replacing every coordinate
with the coefficients of its defining polynomial?

### Definition 24.1. A coefficient height

For a real algebraic number take its primitive irreducible polynomial
over the integers with positive leading coefficient. Use the largest
absolute coefficient as its naive height. The primitive normalization
makes the choice unique by Gauss's lemma. In degree one the polynomial
is qX minus p and this agrees with our rational height. Algebraic
height conventions vary. A fixed power change in a height bound
can be absorbed by first choosing a smaller counting exponent.

### Theorem 24.2. The bounded-degree extension

Pila's algebraic point theorem gives, for fixed positive degree
bound k and any positive ε, a bound of the form C T^ε for the
points in Xtr with real algebraic coordinates of degree at most
k and naive height at most T, where X is a fixed definable set.
This statement uses the coordinatewise version. Passing to a
bound on the joint degree also works here, since adjoining n
entries of degrees at most k gives degree at most k^n by the tower
law. The theorem is cited, not derived from a finite fiber count.

### Why finite fibers are insufficient

For a polynomial of degree at most k that is not identically zero,
there are at most k real roots. This controls multiplicities when
passing from a tuple of coefficient vectors back to real points.
It does not imply that the vectors themselves belong to the
transcendental part of the parameter set. For the redundant family
of linear equations aX plus b equal to zero, every nonzero scalar
multiple describes the same solution. The coefficient pair runs
along a semialgebraic ray even when the chosen solution is isolated
in the original set.

Demanding primitive integer coefficients removes the scalar
ambiguity arithmetically. But the infinite set of positive integers
is not definable in an o-minimal expansion of the real field.
One cannot simply add a predicate for integer coordinates to the
definable family and appeal to the original theorem. Refinements
using definable blocks keep track of positive-dimensional pieces
instead of discarding all of them at once.

### Exercise 24.3. A redundant parameter

Level 3. Work over the integers. Show that if a times x plus b
is zero, multiplying both coefficients by any integer t still
gives a vanishing linear expression. Find a t for which the reverse
implication fails. What extra condition repairs the reverse step?

Hint. Factor out t. Use that an integer product has no zero divisors.

### Solution 24.3

The new expression equals t times the old one. A zero expression
remains zero. If t is zero, the new equation holds even for x equal
to one with a equal to one and b equal to zero. For nonzero t,
nonvanishing of the old expression would imply nonvanishing of
the product. This proves the repaired equivalence.
-/

theorem rescale_linear (a b x t : Int) :
    t*a*x + t*b = t*(a*x + b) := by
  grind only

theorem rescale_iff (a b x t : Int) (ht : t ≠ 0) :
    t*a*x + t*b = 0 ↔ a*x + b = 0 := by
  rw [rescale_linear]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact Int.mul_ne_zero ht hn h
  · intro h
    rw [h, Int.mul_zero]

theorem zero_rescale :
    ∃ a b x t : Int, t*a*x + t*b = 0 ∧ a*x + b ≠ 0 :=
  ⟨1, 0, 1, 0, by decide⟩

/-!
## 25. The exceptional set has geometry

The diagonal in a product of two modular curves has infinitely many
pairs of equal special coordinates. Any proposed finiteness theorem
must explain which geometric feature allows these examples.

### Definition 25.1. Special conditions in products of j-lines

A singular modulus is a value of j at an imaginary quadratic point.
A modular polynomial equation between two j-values expresses a
cyclic isogeny of a fixed positive degree between the corresponding
elliptic curves. Here an isogeny is a surjective algebraic group map
with finite kernel, and cyclic refers to the kernel. In a product
of j-lines take irreducible components of loci given by fixed
singular coordinates and modular polynomial equations. These are
the special subvarieties. The empty list of equations allows the
whole product. At degree one the modular condition gives equality.

Pila's theorem for products of j-lines says that the Zariski closure
of special points in an algebraic subvariety is a finite union of
special subvarieties. The diagonal is itself special. This says much
more than a count of points up to a height. It identifies the
positive-dimensional loci that can support a dense supply of them.

### Example 25.2. A relation upstairs

On the upper half-plane a real matrix with positive determinant
acts by the fractional transformation sending z to the quotient
of az plus b by cz plus d. In real coordinates its imaginary part
is the original imaginary part times the determinant divided by
the squared modulus of cz plus d. To derive this, put z equal to
x plus iy and multiply by the complex conjugate of the denominator.
The imaginary numerator is

ay(cx + d) − cy(ax + b) = (ad − bc)y.

The denominator cannot vanish for y positive. If c is nonzero its
imaginary component is nonzero. If c is zero, d is nonzero because
the determinant is positive. Positivity of the new imaginary part
follows. The graph can be expressed by real polynomial equations
and inequalities after clearing denominators. With rational matrix
entries one obtains the transformations relevant to modular
relations. Classification of all maximal algebraic pieces in lifts
requires a separate functional transcendence theorem.

### Exercise 25.3. An orientation test

Level 3. Verify the cancellation in the imaginary numerator as
a polynomial identity. Evaluate the determinant for the inversion
z sent to minus one divided by z and for z sent to one divided by z.
Which maps the upper half-plane to itself?

Hint. Compare the signs of b, taking c equal to one.

### Solution 25.3

The terms acxy and caxy cancel. The remaining terms are ady and
minus bcy. In both examples a and d vanish. With b equal to minus
one the determinant is one and the imaginary part is positive.
With b equal to one the determinant is minus one and the imaginary
part is negative. The integer identity below checks the polynomial
calculation on integral inputs. The upper half-plane assertion uses
the preceding argument over the real field.
-/

theorem imaginary_numerator (a b c d x y : Int) :
    a*y*(c*x+d) - c*y*(a*x+b) = (a*d-b*c)*y := by
  grind only

theorem inversion_signs :
    (0 : Int)*0 - (-1)*1 = 1 ∧ (0 : Int)*0 - 1*1 = -1 := by
  decide

/-!
## 26. An audit of the counting argument

Imagine a proof claiming that subpolynomial upper bounds alone
force a definable set to have finitely many rational points. Where
would the argument fail, even if the counting theorem were available
in its strongest form quoted here?

### Example 26.1. Infinite sets with slow counting

A model outside the definable setting is the set of reciprocal
powers of two with nonnegative integer exponents. For height T at
least one its size up to that height is one plus the integer part
of the base-two logarithm of T. To see this, the reduced denominator
is exactly two to the exponent. Hence the allowed exponents are
all integers between zero and that logarithm. The count grows more
slowly than any fixed positive power. For example, integrating the
inequality 1/x at most x^(ε − 1) from one to T bounds the natural
logarithm by (T^ε − 1)/ε. Yet the set is infinite. It is not a
counterexample to o-minimality, since it is an infinite discrete
set and cannot be definable on the line.

This example refutes a purely numerical inference. In the arithmetic
applications the extra step is a lower bound on the number of
points forced by one point of high complexity.

### Proposition 26.2. A comparison with integer exponents

Suppose a positive integer n measures complexity and N counts the
points it forces. If n^(r + 1) is at most N while N is at most
C times n^r, then n is at most C. Indeed expand the first power
as n^r times n. The factor n^r is positive, so the inequality
survives cancellation. If the exponent gap disappears, taking
N equal to n^r and C equal to one leaves n unrestricted.
-/

theorem orbit_comparison {n r C N : Nat} (pos : 0 < n)
    (lower : n^(r+1) ≤ N) (upper : N ≤ C * n^r) : n ≤ C := by
  rw [Nat.pow_succ, Nat.mul_comm] at lower
  have h := Nat.le_trans lower upper
  apply Nat.le_of_not_gt
  intro lt
  exact (Nat.not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos pos))

theorem no_exponent_gap (B r : Nat) :
    ∃ n N : Nat, B < n ∧ n^r ≤ N ∧ N ≤ 1 * n^r := by
  refine ⟨B + 1, (B + 1)^r, Nat.lt_succ_self _, Nat.le_refl _, ?_⟩
  rw [Nat.one_mul]
  exact Nat.le_refl _

/-!
### Exercise 26.3. Recover the missing exponent

Level 5. A height estimate has the form H at most A n³ and an
orbit supplies at least c times the square root of n distinct
points in the counted part. All constants are positive and uniform,
and n is at least one. Given an upper bound C(ε) H^ε for each
positive ε, choose ε and give an explicit bound on n. What fails
if the upper constant varies with the orbit?

Hint. Make the exponent contributed by the height half as large
as the exponent from the orbit. Isolate the remaining power of n.

### Solution 26.3

Take ε equal to one twelfth. Substitution gives c times the square
root of n at most C(1/12) times A^(1/12) times the fourth root
of n. Divide by c times the positive fourth root. Raising to the
fourth power bounds n by the quantity
(C(1/12) A^(1/12) / c)^4.
If C is allowed to depend on n the displayed right side can grow
with the left. In the integer model take C equal to n to see the
loss of uniformity.
-/

theorem moving_constant (n r : Nat) : n^(r+1) ≤ n * n^r := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.le_refl _

/-!
### Theorem 26.4. From subpower growth to bounded complexity

The comparison in Proposition 26.2 has a useful consequence that
does not require rational powers or a choice of real logarithm.
Suppose F is a family of counts with subpower growth as defined
in Chapter 23. Fix natural constants A, B, q and a positive
integer p. Consider any positive complexity n and any parameter
i and positive height H for which

H ≤ A n^q   and   n ≤ B (F i H)^p.

Then n is bounded by a constant depending only on the family and
the four fixed constants. It is harmless for the parameter and
the height to have been chosen in response to n.

The second inequality can encode an orbit lower bound. If there
are at least c times the pth root of n distinct counted points,
where c is positive and independent of n, take B to be the least
integer at least the reciprocal of c^p. One must still prove that
the points are distinct, of controlled height and in the required
part of the fiber. A lower bound for an orbit in a different space
does not automatically give this inequality.

Proof. Set k equal to p(q + 1). Request the power estimate for
this k and fix its constant C. Write N for F i H. Raising the
second inequality to the power q plus one gives

n^(q + 1) ≤ B^(q + 1) N^k.

Now N^k is at most C H, hence at most C A n^q. Combining the
inequalities and cancelling the positive factor n^q gives

n ≤ B^(q + 1) C A.

All operations used in this step preserve inequalities on natural
numbers. In particular, the power on B is essential. A frequent
mistake is to raise N to the required power while leaving its
coefficient unchanged.

There are two different ways to choose the exponent in the same
problem. In Exercise 26.3 the real argument used order twelve.
For p equal to two and q equal to three the present method uses
order eight. The latter still gives a strict gain, since three
eighths is below one half. Neither bound must be numerically
better. The constants at orders eight and twelve can be different.
-/

theorem raise_orbit_bound {n B N p q : Nat} (lower : n ≤ B*N^p) :
    n^(q+1) ≤ B^(q+1)*N^(p*(q+1)) := by
  have h := Nat.pow_le_pow_left lower (q+1)
  rw [Nat.mul_pow] at h
  rw [Nat.pow_mul]
  exact h

theorem orbit_from_estimate {n N H A B C p q : Nat} (pos : 0 < n)
    (height : H ≤ A*n^q) (lower : n ≤ B*N^p)
    (upper : N^(p*(q+1)) ≤ C*H) :
    n ≤ B^(q+1)*(C*A) := by
  have h := raise_orbit_bound (q := q) lower
  have h1 := Nat.le_trans upper (Nat.mul_le_mul_left C height)
  have h2 := Nat.mul_le_mul_left (B^(q+1)) h1
  rw [← Nat.mul_assoc C A, ← Nat.mul_assoc] at h2
  exact orbit_comparison pos h h2

theorem bounded_complexity {I : Type} {F : I → Nat → Nat}
    (slow : Subpower F) (A B p q : Nat) (hp : 0 < p) :
    ∃ D : Nat, ∀ (i : I) (n H : Nat), 0 < n → 0 < H →
      H ≤ A*n^q → n ≤ B*(F i H)^p → n ≤ D := by
  have hk : 0 < p*(q+1) := Nat.mul_pos hp (Nat.succ_pos q)
  obtain ⟨C, countAt⟩ := slow (p*(q+1)) hk
  refine ⟨B^(q+1)*(C*A), ?_⟩
  intro i n H hn hH hh lower
  exact orbit_from_estimate hn hh lower (countAt i H hH)

/-!
### Corollary 26.5. A conditional arithmetic criterion

Suppose an index i and a height H can be assigned to each
object in an arithmetic problem. Assume a cover of fixed depth
as in Theorem 23.5 for the counts, and the two numerical
inequalities of Theorem 26.4 for every object, with positive
heights and complexities. Then all complexities are bounded.

Proof. Theorem 23.5 supplies subpower growth. Apply Theorem 26.4
before selecting an object. The same bound works for all possible
choices of the assigned parameter and height. Thus one could
equally well have assumed that a suitable assignment exists
separately for each object. This order of reasoning avoids any
need to construct a global selection function.

There is one last step between a bound on complexity and
finiteness. Each fixed complexity must account for only finitely
many objects. For reduced triples of Chapter 22 the coefficient
bounds put every triple with bounded discriminant inside an
explicit finite box. In a different problem, an invariant can
have infinite fibers. Assigning complexity one to every natural
number already shows why a complexity bound alone cannot imply
finiteness.
-/

theorem arithmetic_criterion {I X : Type} {F : I → Nat → Nat}
    {depth : Nat} (cover : CoverDepth depth I F)
    (complexity : X → Nat) (A B p q : Nat) (hp : 0 < p)
    (data : ∀ x, 0 < complexity x ∧ ∃ (i : I) (H : Nat),
      0 < H ∧ H ≤ A*(complexity x)^q ∧
      complexity x ≤ B*(F i H)^p) :
    ∃ D : Nat, ∀ x, complexity x ≤ D := by
  have slow := subpower_of_depth depth I F cover
  obtain ⟨D, bound⟩ := bounded_complexity slow A B p q hp
  refine ⟨D, ?_⟩
  intro x
  obtain ⟨pos, i, H, hH, hh, lower⟩ := data x
  exact bound i (complexity x) H pos hH hh lower

/-!
### Exercise 26.6. A finite list after the complexity bound

Level 4. Suppose that for each natural number m we are given a
finite list of objects containing every object of complexity m.
Given a bound D on complexity, produce one finite list containing
every object. No equality test on objects is available. Explain
why no such test is needed.

Hint. Work with a bound of the form m less than s. Start with
s equal to zero. In the step to s plus one there is just one
new list to append.

### Solution 26.6

Define the list for a strict cutoff of zero to be empty. For a
cutoff of s plus one append the list at complexity s to the list
already constructed for cutoff s. To prove completeness fix an
object below the new cutoff. If its complexity is s the new list
contains it. Otherwise its complexity is below s and induction
puts it in the old list. There is no base case to check for an
object below zero. Use cutoff D plus one to include the last
possible complexity.

An object may appear more than once. Testing and removing repeated
entries would matter for an exact enumeration like the one in
Chapter 3. Here we only need a surjection from a finite set of
positions, so any number of repetitions is acceptable. The proof
uses a membership statement in either side of an append, with no
decision procedure for equality on X.
-/

def gatherBelow {X : Type} (rowsAt : Nat → List X) : Nat → List X
  | 0 => []
  | s+1 => gatherBelow rowsAt s ++ rowsAt s

theorem gather_complete {X : Type} (rowsAt : Nat → List X)
    (s m : Nat) (x : X) (lt : m < s) (mem : x ∈ rowsAt m) :
    x ∈ gatherBelow rowsAt s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [gatherBelow, List.mem_append]
    by_cases eq : m = s
    · right
      rw [← eq]
      exact mem
    · exact Or.inl (ih (by omega))

theorem finite_from_rows {X : Type} (complexity : X → Nat)
    (rowsAt : Nat → List X) (includeAll : ∀ x, x ∈ rowsAt (complexity x))
    (bounded : ∃ D : Nat, ∀ x, complexity x ≤ D) :
    ∃ all : List X, ∀ x, x ∈ all := by
  obtain ⟨D, h⟩ := bounded
  exact ⟨gatherBelow rowsAt (D+1), fun x =>
    gather_complete rowsAt (D+1) (complexity x) x
      (Nat.lt_succ_of_le (h x)) (includeAll x)⟩

/-!
The two arguments fit together without any assumption about
how efficiently one lists the fibers. Supply the bound from
the arithmetic criterion to the final argument of finite_from_rows.
The result is a list covering the entire collection. If the
original orbit or counting estimate supplies only the existence
of a constant, then this proof supplies only the existence of
a list. It need not give an executable method for finding that
constant.

The distinction is visible in the order of the quantifiers.
A proof that some D works is already sufficient for finiteness.
The search in Chapter 3, by contrast, accepts a specified height
and computes its exact answer. Passing from qualitative finiteness
to effective determination requires enough information to feed
a numerical bound into such a search.
-/


/-!
### From a proof on paper to a formal project

The comparison is the last step. A formalization of the entire
argument would also need structures on the reals, definable families,
a parameterization theorem with explicit derivative order, a
determinant estimate, a theory of rational and algebraic heights and
the relevant arithmetic orbit bound. A useful intermediate target
is Lemma 19.2 with a finite index type for the columns. A second
is the projection argument of Chapter 23 phrased in terms of
semialgebraic homeomorphisms. These are proposed formalization
projects. The mathematical results themselves are established.

The unifying question has been which operations preserve the property
being counted. A monotone pullback preserves convexity. Reduction
preserves a rational value while changing a raw height. A projection
of a graph preserves distinctness but may lower height. Lifting a
connected semialgebraic piece preserves the obstacle to counting.
Keeping those four operations separate prevents an arithmetic
calculation from claiming a geometric conclusion it cannot support.

### Annotated reading

Lou van den Dries, Tame Topology and O-minimal Structures, Cambridge
University Press, 1998. Use this for monotonicity, cylindrical cells
and dimension in Chapters 13 and 14. DOI 10.1017/CBO9780511525919.

Jonathan Pila and A. J. Wilkie, The rational points of a definable
set, Duke Mathematical Journal 133 (2006), 591–616. The primary
reference for the rational counting theorem, especially the role
of the algebraic part. DOI 10.1215/S0012-7094-06-13336-7.

Neer Bhardwaj and Lou van den Dries, On the Pila-Wilkie theorem,
arXiv 2010.14046, version 3, 2022. Read Sections 1 and 2 for the
uniform induction of Chapter 23 and the later sections for the
technical work behind bounded parameterizations and blocks.

Jonathan Pila and Umberto Zannier, Rational points in periodic
analytic sets and the Manin-Mumford conjecture, arXiv 0802.4016,
2008. Compare the orbit argument in Chapter 21 with their treatment
of the positive-dimensional pieces in the analytic lift.

Jonathan Pila, On the algebraic points of a definable set,
Selecta Mathematica 15 (2009). The source for extending the count
to algebraic coordinates of bounded degree in Chapter 24.

Jonathan Pila, O-minimality and the André-Oort conjecture for Cⁿ,
Annals of Mathematics 173 (2011),
1779–1840. Consult the paper for the modular uniformization and
special loci behind Chapters 22 and 25. DOI 10.4007/annals.2011.173.3.11.
-/

end F18

