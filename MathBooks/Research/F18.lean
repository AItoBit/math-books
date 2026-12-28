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

Suppose S is visited at every even time and missed at every odd time.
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

Find a single convex set of natural numbers and a moving observer for which
the colours alternate forever.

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

Two programmes test whether the point with parameter 4/6 has height
at most 10 on the parabola. One squares immediately. The other
reduces first. Predict their answers and identify the invalid step.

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

Write down the search at heights 0, 15 and 16. Which of these lists
would change if the arc excluded its endpoints?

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

A colleague predicts that the count on every definable plane curve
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

### Exercise

For d equal to three and T equal to 27, which denominators enter?
How many points are there?

### Solution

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

### Exercise

Compare the parabola and the cubic at height 8. Give a fraction
that occurs on one search but not the other, or explain why
none exists.

### Solution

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

### Exercise

Does the conclusion extend to a sequence of countably many
tests if every test eventually settles?

### Solution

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

### Exercise

Consider A given by the intervals from 0 to 2 and from 4 to 6,
and B given by the intervals from 1 to 5 and from 7 to 8.
Take all intervals closed. Compute the nonempty intersections.

### Solution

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

### Exercise

Compute the determinant for abscissas 0, 2 and 5 in that
order, and predict the result after exchanging 2 and 5.

### Solution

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
