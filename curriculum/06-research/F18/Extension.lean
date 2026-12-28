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

end F18
