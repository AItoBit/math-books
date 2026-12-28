import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Descriptive Set Theory and Borel Combinatorics

Take a row of lamps with one switch for each natural number. A move toggles a
single lamp. Paint every possible configuration red or blue so that a move
always changes the color. For a finite row the answer is the parity of the
number of lit lamps. For an infinite row, what color should we give the
configuration in which every second lamp is lit?

The answer depends on what we require of a coloring. We shall construct a
two-coloring by choice and then prove that no countable palette suffices
if each color class must be Borel. The gap between these answers gives us
a reason to develop topology, category and definability together.

The arguments need functions, induction and elementary logic. Coordinates
start at zero. In the formal text a set is a predicate, so writing A x
means that x belongs to A. Each proof in prose can be read on its own.
-/

namespace F17

/-!
## 1. What a finite observation can tell us

A point of Cantor space is an infinite stream of bits. Call two points
n-close if they agree at every position strictly below n. The cylinder
C(x,n) consists of the points n-close to x. Its name remembers a whole
stream x, but only the first n entries affect membership. At n = 0 we
obtain the entire space. At n = 3 a stream beginning 101 determines the
same cylinder as every other stream beginning 101.

A set is open if each of its points belongs to a cylinder around that
point contained in the set. This specifies which facts about an input
can be confirmed by a finite observation. Observing 101 confirms that
there is at least one lit lamp. No finite run of zeros can confirm that
every lamp is dark.
-/

abbrev Stream := Nat → Bool
abbrev Region := Stream → Prop

def Agree (n : Nat) (x y : Stream) : Prop := ∀ i, i < n → x i = y i

def OpenSet (U : Region) : Prop :=
  ∀ x, U x → ∃ n, ∀ y, Agree n x y → U y

/-!
### Lemma 1.1. Moving the center

Every stream is n-close to itself. Agreement is symmetric. If y is
n-close to x, and z is m-close to y for m at least n, then z is n-close
to x. Indeed, on an index i below n both given equalities apply, and
their middle value is y(i). In particular C(y,m) lies in C(x,n).
-/

theorem same (n : Nat) (x : Stream) : Agree n x x := fun _ _ => rfl

theorem reverse {n : Nat} {x y : Stream} (h : Agree n x y) :
    Agree n y x := fun i hi => (h i hi).symm

theorem nest {n m : Nat} {x y z : Stream} (h : Agree n x y)
    (l : n ≤ m) (g : Agree m y z) : Agree n x z :=
  fun i hi => (h i hi).trans (g i (Nat.lt_of_lt_of_le hi l))

/-!
### The graph of a single move

Write T(k,x) for x with bit k reversed. Join x to T(k,x) by an edge
for every k. The move changes the kth bit, so there are no loops.
Two applications restore every bit, so edges can be traversed in either
direction. Applying the same move to two streams preserves n-closeness.
At the changed position equal bits have equal negations. Elsewhere the
original equality still holds.

Exercise 1.2. Find an edge wholly inside each cylinder C(x,n).

Solution. Start at x and flip bit n itself. The test for membership
only inspects indices strictly below n. More generally every k at least n
works. Flipping bit n minus one would fail when n is positive.
-/

def flip (k : Nat) (x : Stream) : Stream :=
  fun i => if i = k then !(x i) else x i

theorem moves (k : Nat) (x : Stream) : flip k x ≠ x := by
  intro h
  have e := congrFun h k
  simp [flip] at e

theorem twice (k : Nat) (x : Stream) : flip k (flip k x) = x := by
  funext i
  by_cases h : i = k <;> simp [flip, h]

theorem preserve {n : Nat} {x y : Stream} (k : Nat)
    (h : Agree n x y) : Agree n (flip k x) (flip k y) := by
  intro i hi
  simp only [flip, h i hi]

theorem late {n k : Nat} (h : n ≤ k) (x : Stream) :
    Agree n x (flip k x) := by
  intro i hi
  have ne : i ≠ k := by omega
  simp [flip, ne]

/-!
### Theorem 1.3. The price of continuity

A coloring is proper if adjacent vertices always have different colors.
Give the colors the discrete topology, in which every singleton is open.
Continuity at x then means that some finite prefix of x determines its
color for all extensions. The length may depend on x.

Every proper coloring is discontinuous at every point. For suppose n
bits determined the color at x. The edge in Exercise 1.2 starts at x
and ends at a stream with exactly those n initial bits. Its endpoints
have equal colors, contradicting properness. No bound on the number of
colors was used.
-/

def Proper {K : Type} (c : Stream → K) : Prop :=
  ∀ x k, c x ≠ c (flip k x)

def LocallyFixed {K : Type} (c : Stream → K) (x : Stream) : Prop :=
  ∃ n, ∀ y, Agree n x y → c x = c y

theorem nowhere_continuous {K : Type} {c : Stream → K}
    (h : Proper c) (x : Stream) : ¬ LocallyFixed c x := by
  rintro ⟨n, hn⟩
  exact h x n (hn _ (late (Nat.le_refl n) x))

/-!
## 2. Two colors by a choice of origins

Can we prove that a proper coloring exists at all? A configuration with
infinitely many lit lamps has no ordinary finite count. Its difference
from another configuration may nevertheless have a perfectly good count.

Write E₀(x,y) when x and y agree from some index onward. The index can
be zero and may depend on both streams. This relation is reflexive and
symmetric by equality of bits. It is transitive because the larger of
two cutoffs works for the composite comparison. A flip at k leaves the
tail from k + 1 unchanged.

### Theorem 2.1. The connected components

Two streams can be joined by a finite walk exactly when they are E₀-related.
A walk of length zero ends where it begins. Appending an edge preserves
eventual agreement by transitivity. This proves one implication by induction
on the construction of the walk.

Conversely suppose x and y agree from n onward. Induct on n. Zero gives
equality of functions. At the successor step inspect bit n. If the bits
match, agreement already starts at n. Otherwise flip bit n of the target
y. The modified target agrees with x from n onward. Reach it by induction
and flip bit n once more to reach y. This procedure also explains why
allowing finitely many extra moves cannot connect different classes.
-/

def Tail (x y : Stream) : Prop := ∃ n, ∀ i, n ≤ i → x i = y i

theorem tail_self (x : Stream) : Tail x x := ⟨0, fun _ _ => rfl⟩

theorem tail_symm {x y : Stream} (h : Tail x y) : Tail y x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun i hi => (hn i hi).symm⟩

theorem tail_trans {x y z : Stream} (h : Tail x y) (g : Tail y z) :
    Tail x z := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  exact ⟨max n m, fun i hi => (hn i (by omega)).trans (hm i (by omega))⟩

theorem tail_flip (x : Stream) (k : Nat) : Tail x (flip k x) := by
  refine ⟨k + 1, ?_⟩
  intro i hi
  simp [flip, show i ≠ k by omega]

inductive Walk (x : Stream) : Stream → Prop
  | stay : Walk x x
  | step {y : Stream} (w : Walk x y) (k : Nat) : Walk x (flip k y)

theorem walk_iff_tail (x y : Stream) : Walk x y ↔ Tail x y := by
  constructor
  · intro w
    induction w with
    | stay => exact tail_self x
    | step _ k ih => exact tail_trans ih (tail_flip _ k)
  · rintro ⟨n, h⟩
    induction n generalizing y with
    | zero =>
      have e : x = y := funext fun i => h i (Nat.zero_le i)
      subst y
      exact Walk.stay
    | succ n ih =>
      by_cases e : x n = y n
      · apply ih
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | gt
        · exact e
        · exact h i gt
      · have w : Walk x (flip n y) := by
          apply ih
          intro i hi
          rcases Nat.eq_or_lt_of_le hi with rfl | gt
          · simp only [flip, ↓reduceIte]
            cases hx : x n <;> cases hy : y n <;> simp_all
          · simp [flip, show i ≠ n by omega, h i gt]
        simpa only [twice] using w.step n

/-!
### Counting disagreements

For a reference stream z let d(n,x,z) be false for an even number of
disagreements below n and true for an odd number. Begin at false. At
each index, keep the previous bit if the streams agree and toggle it
otherwise. For prefixes 01101 and 00110 the disagreements occur at
indices 1, 3 and 4. The successive parities, including the initial one,
are false, false, true, true, false, true.

Lemma 2.2. Once x and z agree from n onward, d(m,x,z) equals d(n,x,z)
for all m at least n. Also, changing bit k of x toggles d(m,x,z) exactly
when k is below m.

Proof. The first assertion follows by extending the count one index
at a time. For the second, until the kth index the two counts use the
same entries. At k exactly one of the two comparisons is a disagreement
because a bit has only two values. Every later comparison acts on both
counts in the same way, so opposite parities remain opposite.
-/

def parity (x z : Stream) : Nat → Bool
  | 0 => false
  | n + 1 => if x n = z n then parity x z n else !(parity x z n)

theorem stable {x z : Stream} {n m : Nat} (h : ∀ i, n ≤ i → x i = z i)
    (l : n ≤ m) : parity x z m = parity x z n := by
  induction l with
  | refl => rfl
  | step l ih => rw [parity, ite_eq_left (h _ l), ih]

theorem parity_flip (k : Nat) (x z : Stream) (m : Nat) :
    parity (flip k x) z m =
      if k < m then !(parity x z m) else parity x z m := by
  induction m with
  | zero => simp [parity]
  | succ m ih =>
    simp only [parity, ih]
    by_cases e : m = k
    · subst m
      cases hx : x k <;> cases hz : z k <;> simp [flip, hx]
    · have h : flip k x m = x m := by simp [flip, e]
      rw [h]
      by_cases q : k < m
      · have l : k < m + 1 := by omega
        simp [q, l]; split <;> simp
      · have l : ¬k < m + 1 := by omega
        simp [q, l]

/-!
### Theorem 2.3. Choosing a common reference

Each class is nonempty. By classical choice select one stream r(x)
satisfying E₀(x,r(x)). This selection depends only on the predicate
E₀(x,·). If x and y lie in the same class, symmetry and transitivity
make their predicates equal. The chosen references therefore coincide.

Color x by the stabilized parity of its disagreements with r(x). For
neighbors x and T(k,x) choose a common comparison length beyond k and
at least as large as both stabilization cutoffs. Lemma 2.2 computes both
colors at that length with the same reference. They are opposite.

This construction uses choice twice. The choice of comparison length
has no effect on the final color. The choice of reference can reverse
the colors of an entire component.
-/

theorem inhabited_class (x : Stream) : ∃ y, Tail x y := ⟨x, tail_self x⟩

noncomputable def origin (x : Stream) := Classical.choose (inhabited_class x)

theorem origin_spec (x : Stream) : Tail x (origin x) :=
  Classical.choose_spec (inhabited_class x)

theorem origin_eq {x y : Stream} (h : Tail x y) : origin x = origin y := by
  have eq : Tail x = Tail y := by
    funext z
    exact propext ⟨tail_trans (tail_symm h), tail_trans h⟩
  have pick {P Q : Stream → Prop} (p : ∃ z, P z) (q : ∃ z, Q z)
      (e : P = Q) : Classical.choose p = Classical.choose q := by
    cases e
    rfl
  exact pick (inhabited_class x) (inhabited_class y) eq

noncomputable def cutoff (x : Stream) := Classical.choose (origin_spec x)

noncomputable def paint (x : Stream) := parity x (origin x) (cutoff x)

theorem paint_at (x : Stream) {m : Nat} (h : cutoff x ≤ m) :
    paint x = parity x (origin x) m :=
  (stable (Classical.choose_spec (origin_spec x)) h).symm

theorem proper_paint : Proper paint := by
  intro x k e
  let m := max (k + 1) (max (cutoff x) (cutoff (flip k x)))
  have l : k < m := by unfold m; omega
  rw [paint_at x (m := m) (by unfold m; omega),
      paint_at (flip k x) (m := m) (by unfold m; omega),
      ← origin_eq (tail_flip x k), parity_flip, ite_eq_left l] at e
  exact (Bool.not_eq_self _).mp e.symm

/-!
### Exercise 2.4. Can a single class be dense?

A set is dense when it meets every cylinder. Fix a stream a. Prove
that its E₀-class is dense. Then explain why looking at the first
million coordinates cannot identify the component of a point.

Solution. For C(x,n), copy x below n and a thereafter. This stream
belongs to both sets. Taking a constantly zero and then constantly one
gives two extensions of any given initial segment. They eventually
disagree at every index, so they belong to distinct components.
-/

theorem dense_class (a x : Stream) (n : Nat) :
    ∃ y, Agree n x y ∧ Tail y a := by
  refine ⟨fun i => if i < n then x i else a i, ?_, n, ?_⟩
  · intro i hi
    simp [hi]
  · intro i hi
    simp [show ¬i < n by omega]

theorem two_tails (x : Stream) (n : Nat) :
    ∃ y z, Agree n x y ∧ Agree n x z ∧ ¬ Tail y z := by
  obtain ⟨y, hy, gy⟩ := dense_class (fun _ => false) x n
  obtain ⟨z, hz, gz⟩ := dense_class (fun _ => true) x n
  refine ⟨y, z, hy, hz, ?_⟩
  intro h
  obtain ⟨m, hm⟩ := tail_trans (tail_symm gy) (tail_trans h gz)
  exact Bool.false_ne_true (hm m (Nat.le_refl m))

/-!
## 3. Escaping countably many traps

To rule out Borel colorings, we must look beyond locally constant
functions. We need to know how much of an open set survives when we
remove exceptions. All of the work can be done inside cylinders.

Call a set A nowhere dense when every cylinder has a smaller cylinder
disjoint from A. Here smaller allows equality. The witness consists
of a new center, a longer or equal length, and the guarantee that
every extension misses A. A set is meager if countably many nowhere
dense sets cover it. The covering sets may overlap and may contain
extra points.

Example 3.1. The set of streams that are zero from a fixed position
k onward is nowhere dense. In any cylinder of length n, prescribe a
one at position max(n,k) and fix all bits through that position.
The resulting cylinder misses the given set. Consequently the eventually
zero streams form a meager set. Exercise 2.4 showed that they are dense.
Density alone therefore gives little information about size in this sense.
-/

def Thin (A : Region) : Prop :=
  ∀ x n, ∃ y m, n ≤ m ∧ Agree n x y ∧ ∀ z, Agree m y z → ¬ A z

def Meager (A : Region) : Prop :=
  ∃ D : Nat → Region, (∀ i, Thin (D i)) ∧ ∀ x, A x → ∃ i, D i x

theorem meager_constant (b : Bool) :
    Meager (fun x => Tail x (fun _ => b)) := by
  refine ⟨fun k x => ∀ i, k ≤ i → x i = b, ?_, fun _ h => h⟩
  intro k x n
  let j := max n k
  let y : Stream := fun i => if i = j then !b else x i
  refine ⟨y, j + 1, by unfold j; omega, ?_, ?_⟩
  · intro i hi
    simp [y, show i ≠ j by unfold j; omega]
  · intro z hz h
    have e := (hz j (by omega)).trans (h j (by unfold j; omega))
    simp [y] at e

theorem meager_zero : Meager (fun x => Tail x (fun _ => false)) :=
  meager_constant false

/-!
### Lemma 3.2. Combining exceptions

A finite union of nowhere dense sets is nowhere dense. For the empty
family keep the original cylinder. For the induction step first shrink
to avoid all the old sets. Inside the resulting cylinder shrink again
to avoid the new one. Nesting protects all earlier exclusions.

A countable union of meager sets is meager. For each row i choose
a cover by nowhere dense sets D(i,j). At stage n collect the entries
with both i and j strictly below n. The resulting finite square has
nowhere dense union by the preceding argument, first across each row
and then down the rows. Every entry appears by stage max(i,j) + 1.
This proof needs no particular enumeration of pairs of integers.

Two useful consequences are immediate. A subset of a meager set is
covered by the same sequence. A union of two meager sets is meager
by using the first at index zero and the second at every later index.
-/

theorem finite_thin (D : Nat → Region) (h : ∀ i, Thin (D i)) (r : Nat) :
    Thin (fun x => ∃ i, i < r ∧ D i x) := by
  induction r with
  | zero =>
    intro x n
    refine ⟨x, n, Nat.le_refl n, same n x, ?_⟩
    rintro _ _ ⟨i, hi, _⟩
    omega
  | succ r ih =>
    intro x n
    obtain ⟨y, m, le, a, old⟩ := ih x n
    obtain ⟨z, p, ge, b, new⟩ := h r y m
    refine ⟨z, p, Nat.le_trans le ge, nest a le b, ?_⟩
    rintro w c ⟨i, hi, e⟩
    by_cases eq : i = r
    · subst i
      exact new w c e
    · exact old w (nest b ge c) ⟨i, by omega, e⟩

theorem meager_union (A : Nat → Region) (h : ∀ i, Meager (A i)) :
    Meager (fun x => ∃ i, A i x) := by
  let D := fun i => Classical.choose (h i)
  have hd (i : Nat) : (∀ j, Thin (D i j)) ∧
      ∀ x, A i x → ∃ j, D i j x := Classical.choose_spec (h i)
  let row := fun n i x => ∃ j, j < n ∧ D i j x
  refine ⟨fun n x => ∃ i, i < n ∧ row n i x, ?_, ?_⟩
  · intro n
    exact finite_thin (row n) (fun i => finite_thin (D i) (hd i).1 n) n
  · rintro x ⟨i, e⟩
    obtain ⟨j, g⟩ := (hd i).2 x e
    exact ⟨max i j + 1, i, by omega, j, by omega, g⟩

theorem smaller {A B : Region} (h : Meager A) (g : ∀ x, B x → A x) :
    Meager B := by
  obtain ⟨D, t, c⟩ := h
  exact ⟨D, t, fun x e => c x (g x e)⟩

theorem combine {A B : Region} (h : Meager A) (g : Meager B) :
    Meager (fun x => A x ∨ B x) := by
  let C := fun i : Nat => if i = 0 then A else B
  have hc : ∀ i, Meager (C i) := by
    intro i
    unfold C
    split
    · exact h
    · exact g
  apply smaller (meager_union C hc)
  rintro x (a | b)
  · exact ⟨0, a⟩
  · exact ⟨1, b⟩

/-!
### Theorem 3.3. Baire category by nested cylinders

Every cylinder contains a point outside any prescribed meager set.

Proof. Let D(0), D(1), and so on be a nowhere dense cover. Starting
with the prescribed cylinder, at step i extend its prefix by one
coordinate from its current center. Shrink this new cylinder to miss
D(i). Record the resulting center and length as stage i + 1.

Why insist on the extra coordinate? After i + 1 steps the ith bit has
been fixed permanently. Define x(i) to be this bit at stage i + 1.
To check that x lies in the cylinder at an arbitrary stage j, compare
the centers at stages j and i + 1, for each i below the length at j.
Both agree on coordinate i with the center at the later of these two
stages, because i is fixed at both. This proves membership at every
stage. Stage zero gives the prescribed prefix. Stage i + 1 guarantees
avoidance of D(i), so x escapes the entire cover.

We separate the nested-cylinder argument from the choice of the next
cylinder. This lets us use the same convergence argument with completely
different avoidance requirements.
-/

structure Window where
  center : Stream
  len : Nat

def Extends (a b : Window) : Prop :=
  a.len < b.len ∧ Agree a.len a.center b.center

theorem nested_limit (w : Nat → Window) (step : ∀ i, Extends (w i) (w (i+1))) :
    ∃ x, ∀ i, Agree (w i).len (w i).center x := by
  have growth : ∀ i, i ≤ (w i).len := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      have e := (step i).1
      omega
  have chain (i j : Nat) (e : i ≤ j) :
      (w i).len ≤ (w j).len ∧ Agree (w i).len (w i).center (w j).center := by
    induction e with
    | refl => exact ⟨Nat.le_refl _, same _ _⟩
    | @step j _ ih =>
      exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt (step j).1),
        nest ih.2 ih.1 (step j).2⟩
  refine ⟨fun k => (w (k+1)).center k, ?_⟩
  intro i k hk
  let j := max i (k+1)
  have a := (chain i j (by unfold j; omega)).2 k hk
  have b := (chain (k+1) j (by unfold j; omega)).2 k (growth (k+1))
  exact a.trans b.symm

theorem escape {A : Region} (h : Meager A) (x : Stream) (n : Nat) :
    ∃ y, Agree n x y ∧ ¬ A y := by
  obtain ⟨D, thin, cover⟩ := h
  have next (i : Nat) (a : Window) :
      ∃ b, Extends a b ∧ ∀ z, Agree b.len b.center z → ¬ D i z := by
    obtain ⟨y, m, l, eq, out⟩ := thin i a.center (a.len+1)
    exact ⟨⟨y, m⟩, ⟨l, fun k hk => eq k (by omega)⟩, out⟩
  let w : Nat → Window := Nat.rec ⟨x,n⟩ (fun i a => Classical.choose (next i a))
  have spec (i : Nat) : Extends (w i) (w (i+1)) ∧
      ∀ z, Agree (w (i+1)).len (w (i+1)).center z → ¬ D i z :=
    Classical.choose_spec (next i (w i))
  obtain ⟨y, hy⟩ := nested_limit w (fun i => (spec i).1)
  refine ⟨y, hy 0, ?_⟩
  intro e
  obtain ⟨i, hi⟩ := cover y e
  exact (spec i).2 y (hy (i+1)) hi

/-!
### Exercise 3.4. Infinitely many of both bits

Prove that every cylinder contains a stream with infinitely many ones
and infinitely many zeros. Require that it also avoid an arbitrary
given meager set.

Hint. Repeat the argument of Example 3.1 for the opposite bit.

Solution. For either constant bit, streams eventually equal to that
bit form a meager class. To see this uniformly, fix the opposite bit
at the fresh position in Example 3.1. Combine the two exceptional
classes and the given set, then apply Theorem 3.3. If the resulting
point had only finitely many ones, it would eventually be zero. The
argument for zeros is identical. In the proof below, infinitely often
means that every proposed cutoff has a witness at or beyond it.
-/

theorem both_bits {A : Region} (h : Meager A) (x : Stream) (n : Nat) :
    ∃ y, Agree n x y ∧ ¬ A y ∧ ∀ b : Bool, ∀ k, ∃ i, k ≤ i ∧ y i = b := by
  have small := combine (meager_constant false) (meager_constant true)
  obtain ⟨y, e, g⟩ := escape (combine h small) x n
  refine ⟨y, e, fun a => g (.inl a), ?_⟩
  intro b k
  apply Classical.byContradiction
  intro absent
  have t : Tail y (fun _ => !b) := by
    refine ⟨k, ?_⟩
    intro i hi
    have ne : y i ≠ b := fun eq => absent ⟨i, hi, eq⟩
    cases b <;> cases hy : y i <;> simp_all
  cases b
  · exact g (.inr (.inr t))
  · exact g (.inr (.inl t))

/-!
## 4. Building the Borel sets

How can we describe a color class without specifying its membership one
point at a time? Begin with open sets. Allow complements and unions of
sequences of sets already obtained. The least family closed under these
rules is the family of Borel sets. A collection contains all Borel sets
if it contains the open sets and is closed under the two operations.
We use this induction principle to translate descriptions into information
about category.

For example, the singleton consisting of the all-zero stream is closed.
Its complement is open because a single observed one certifies membership.
More generally, the streams equal to a prescribed stream a from position k
onward form a closed set. A disagreement at any position i at least k
gives an entire cylinder of length i + 1 in its complement. Taking the
union over k shows that every E₀-class is Borel.
-/

inductive Borel : Region → Prop
  | opened {U : Region} (h : OpenSet U) : Borel U
  | complement {A : Region} (h : Borel A) : Borel (fun x => ¬ A x)
  | union (A : Nat → Region) (h : ∀ i, Borel (A i)) :
      Borel (fun x => ∃ i, A i x)

theorem closed_borel {A : Region} (h : OpenSet (fun x => ¬ A x)) :
    Borel A := by
  have e : (fun x => ¬ ¬ A x) = A := by
    funext x
    exact propext ⟨Classical.byContradiction, fun h f => f h⟩
  exact e ▸ Borel.complement (Borel.opened h)

theorem class_borel (a : Stream) : Borel (fun x => Tail x a) := by
  apply Borel.union (fun k x => ∀ i, k ≤ i → x i = a i)
  intro k
  apply closed_borel
  intro x h
  obtain ⟨i, bad⟩ := Classical.not_forall.mp h
  refine ⟨i+1, ?_⟩
  intro y e g
  exact bad fun hi => (e i (by omega)).trans (g i hi)

/-!
### Approximating by open sets

A set A has the Baire property if there are an open set U and a meager
set D such that outside D membership in A is equivalent to membership in
U. We may enlarge D whenever the larger exception is still meager. An open
set approximates itself with empty error, since every cylinder already
misses the empty set.

For the complement construction we need the interior of a set B. A point
lies in the interior of B when some cylinder around it is contained in B.
This defines an open set. Any point in the witnessing cylinder can serve
as a new center of that same cylinder by Lemma 1.1.
-/

def BP (A : Region) : Prop :=
  ∃ U D : Region, OpenSet U ∧ Meager D ∧ ∀ x, ¬ D x → (A x ↔ U x)

theorem thin_meager {A : Region} (h : Thin A) : Meager A :=
  ⟨fun _ => A, fun _ => h, fun _ e => ⟨0, e⟩⟩

theorem open_bp {U : Region} (h : OpenSet U) : BP U := by
  refine ⟨U, fun _ => False, h, thin_meager ?_, fun _ _ => Iff.rfl⟩
  exact fun x n => ⟨x, n, Nat.le_refl n, same n x, fun _ _ e => e⟩

def Interior (B : Region) : Region :=
  fun x => ∃ n, ∀ y, Agree n x y → B y

theorem interior_open (B : Region) : OpenSet (Interior B) := by
  rintro x ⟨n, h⟩
  refine ⟨n, ?_⟩
  intro y e
  exact ⟨n, fun z g => h z (nest e (Nat.le_refl n) g)⟩

/-!
### Lemma 4.1. What is lost at a boundary?

If U is open, put V equal to the interior of its complement. The points
in neither U nor V form a nowhere dense set.

Proof. Consider any cylinder. If it misses U, every one of its points
lies in V because the cylinder itself witnesses interior membership.
If it meets U at y, shrink around y far enough to stay in U. Taking
the maximum of the original and the new prefix lengths keeps the
smaller cylinder inside the original as well. In either case we have
found the required cylinder avoiding the boundary.

Consequently the complement of a set with the Baire property has the
Baire property. Replace U by V. Outside the old error and the boundary,
the alternatives U and V are mutually exclusive and exhaustive, so
membership has been reversed exactly as required.
-/

def Outside (U : Region) := Interior (fun x => ¬ U x)

def Boundary (U : Region) : Region := fun x => ¬ U x ∧ ¬ Outside U x

theorem boundary_thin {U : Region} (h : OpenSet U) : Thin (Boundary U) := by
  intro x n
  by_cases hit : ∃ y, Agree n x y ∧ U y
  · obtain ⟨y, eq, hy⟩ := hit
    obtain ⟨m, inside⟩ := h y hy
    refine ⟨y, max m n, by omega, eq, ?_⟩
    intro z g b
    exact b.1 (inside z (fun i hi => g i (by omega)))
  · refine ⟨x, n, Nat.le_refl n, same n x, ?_⟩
    intro y eq b
    apply b.2
    exact ⟨n, fun z g hz => hit ⟨z, nest eq (Nat.le_refl n) g, hz⟩⟩

theorem complement_bp {A : Region} (h : BP A) : BP (fun x => ¬ A x) := by
  obtain ⟨U, D, op, small, good⟩ := h
  refine ⟨Outside U, _, interior_open _, combine small
    (thin_meager (boundary_thin op)), ?_⟩
  intro x hx
  have e := good x (fun h => hx (.inl h))
  constructor
  · intro a
    exact Classical.byContradiction fun v => hx (.inr ⟨fun u => a (e.mpr u), v⟩)
  · rintro ⟨n, g⟩ a
    exact g x (same n x) (e.mp a)

/-!
### Theorem 4.2. Every Borel set has the Baire property

Proof. The open case and the complement step have already been settled.
For a sequence A(i), choose witnesses U(i) and D(i) to the Baire property
of each member. The union of the open witnesses is open. A point in it
belongs to one witness, which supplies a suitable cylinder. The union
of the errors is meager by Lemma 3.2. At any point outside that union
all comparisons are valid simultaneously. Hence some A(i) contains
the point exactly when some U(i) does. This verifies the last closure
rule and finishes the induction.

Notice the order of the quantifiers. We need a single meager exception
outside which all the membership tests agree. Countability is precisely
what allows us to pass from the individual errors to this common one.
-/

theorem union_bp (A : Nat → Region) (h : ∀ i, BP (A i)) :
    BP (fun x => ∃ i, A i x) := by
  let U := fun i => Classical.choose (h i)
  let D := fun i => Classical.choose (Classical.choose_spec (h i))
  have g (i : Nat) : OpenSet (U i) ∧ Meager (D i) ∧
      ∀ x, ¬ D i x → (A i x ↔ U i x) :=
    Classical.choose_spec (Classical.choose_spec (h i))
  refine ⟨fun x => ∃ i, U i x, _, ?_, meager_union D (fun i => (g i).2.1), ?_⟩
  · rintro x ⟨i, hi⟩
    obtain ⟨n, inside⟩ := (g i).1 x hi
    exact ⟨n, fun y e => ⟨i, inside y e⟩⟩
  · intro x hx
    have eq (i : Nat) := (g i).2.2 x (fun d => hx ⟨i, d⟩)
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (eq i).mp hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, (eq i).mpr hi⟩

theorem borel_bp {A : Region} (h : Borel A) : BP A := by
  induction h with
  | opened op => exact open_bp op
  | complement _ ih => exact complement_bp ih
  | union A _ ih => exact union_bp A ih

/-!
## 5. Where the colors must collide

The graph from Chapter 1 has a very simple description. The difficulty
will arise in trying to partition it. We first make the contrast precise
by specifying the topology on pairs of streams.

A neighborhood of (x,y) may prescribe finitely many initial digits of
each stream. We may always use the same length for both by extending
the shorter prescription. This gives the product topology. A relation
is closed if every pair outside it has a neighborhood disjoint from it.
The Borel relations are generated from the open relations by the same
two rules as before.

### Proposition 5.1. The edge relation is Borel

For fixed k the pairs (x,y) satisfying y = T(k,x) form a closed set.
If the equality fails, the two sides disagree at an index i. Fixing
the initial i + 1 bits of both streams preserves that disagreement,
by preservation of agreement under a flip. The edge relation is the
union of these closed graphs as k runs over the natural numbers.
-/

abbrev Relation2 := Stream → Stream → Prop

def OpenPair (R : Relation2) : Prop :=
  ∀ x y, R x y → ∃ n, ∀ u v, Agree n x u → Agree n y v → R u v

inductive BorelPair : Relation2 → Prop
  | opened {R : Relation2} (h : OpenPair R) : BorelPair R
  | complement {R : Relation2} (h : BorelPair R) :
      BorelPair (fun x y => ¬ R x y)
  | union (R : Nat → Relation2) (h : ∀ i, BorelPair (R i)) :
      BorelPair (fun x y => ∃ i, R i x y)

def Edge (x y : Stream) : Prop := ∃ k, y = flip k x

theorem edge_borel : BorelPair Edge := by
  apply BorelPair.union (fun k x y => y = flip k x)
  intro k
  have op : OpenPair (fun x y => ¬ y = flip k x) := by
    intro x y ne
    have bad : ¬ ∀ i, y i = flip k x i := fun h => ne (funext h)
    obtain ⟨i, diff⟩ := Classical.not_forall.mp bad
    refine ⟨i+1, ?_⟩
    intro u v eu ev e
    have hx := preserve k eu i (by omega)
    exact diff ((ev i (by omega)).trans ((congrFun e i).trans hx.symm))
  have eq : (fun x y => ¬ ¬ y = flip k x) = (fun x y => y = flip k x) := by
    funext x y
    exact propext ⟨Classical.byContradiction, fun h f => f h⟩
  exact eq ▸ BorelPair.complement (BorelPair.opened op)

/-!
### Lemma 5.2. Pulling an exception back through a move

For any meager D the set of points x with T(k,x) in D is meager.
First suppose D is nowhere dense. To refine C(x,n), start in the
cylinder centered at T(k,x) with length n. Shrink there to C(y,m)
avoiding D. Return to C(T(k,y),m). This new cylinder lies inside the
original one, since the move preserves agreement and is its own inverse.
Every point in the new cylinder is carried into C(y,m), as required.
For a meager set pull back its entire nowhere dense cover one member
at a time.
-/

theorem flip_thin {D : Region} (h : Thin D) (k : Nat) :
    Thin (fun x => D (flip k x)) := by
  intro x n
  obtain ⟨y, m, l, a, disj⟩ := h (flip k x) n
  refine ⟨flip k y, m, l, ?_, ?_⟩
  · simpa only [twice] using preserve k a
  · intro z g
    apply disj (flip k z)
    simpa only [twice] using preserve k g

theorem flip_meager {D : Region} (h : Meager D) (k : Nat) :
    Meager (fun x => D (flip k x)) := by
  obtain ⟨A, t, cov⟩ := h
  exact ⟨fun i x => A i (flip k x), fun i => flip_thin (t i) k,
    fun x hx => cov (flip k x) hx⟩

/-!
### Theorem 5.3. A large regular set contains an edge

Suppose A has the Baire property and is nonmeager. There is a cylinder
length n such that, for every k at least n, some pair x and T(k,x)
both belong to A. The witnessing x may depend on k.

Proof. Take an open approximation U with error D. If U were empty,
A would be contained in D and hence meager. Choose C(a,n) inside U.
Now fix k at least n. The bad inputs are those in D or those carried
into D by T(k,·). Their union is meager by Lemmas 3.2 and 5.2. Apply
Theorem 3.3 to find an x in the chosen cylinder avoiding both errors.
The flip preserves the first n coordinates. Thus both endpoints lie
in U, and neither is exceptional. They both belong to A.

A tempting shortcut is to choose any point of A in the cylinder and
flip it. That point might be carried directly into D. The second
exception is what gives control over the other endpoint.
-/

theorem edges_at_all_late_bits {A : Region} (h : BP A) (big : ¬ Meager A) :
    ∃ n, ∀ k, n ≤ k → ∃ x, A x ∧ A (flip k x) := by
  obtain ⟨U, D, op, small, eq⟩ := h
  have hit : ∃ a, U a := by
    apply Classical.byContradiction
    intro miss
    apply big
    apply smaller small
    intro x hx
    exact Classical.byContradiction fun out => miss ⟨x, (eq x out).mp hx⟩
  obtain ⟨a, ha⟩ := hit
  obtain ⟨n, inside⟩ := op a ha
  refine ⟨n, ?_⟩
  intro k hk
  obtain ⟨x, hx, good⟩ := escape (combine small (flip_meager small k)) a n
  have ht := nest hx (Nat.le_refl n) (late hk x)
  exact ⟨x, (eq x (fun d => good (.inl d))).mpr (inside x hx),
    (eq _ (fun d => good (.inr d))).mpr (inside _ ht)⟩

/-!
### Theorem 5.4. No countable Borel coloring

A set of vertices is independent if no edge has both endpoints in it.
By Theorem 5.3 any independent set with the Baire property must be
meager. A proper coloring partitions the space into independent sets.

Suppose each color class has the Baire property and name the colors
by natural numbers, leaving some classes empty if necessary. All classes
would be meager. Their union would be meager by Lemma 3.2. But a point
outside that union, supplied by Theorem 3.3 with initial length zero,
must itself have a color. This contradiction rules out the coloring.

For a countable discrete palette, a Borel coloring is a map whose color
classes are Borel. Theorem 4.2 therefore gives the advertised obstruction.
The two-coloring of Theorem 2.3 survives because at least one of its
classes fails the Baire property. In fact both fail, since each is the
complement of the other.
-/

def Independent (A : Region) : Prop := ∀ x k, A x → ¬ A (flip k x)

theorem independent_small {A : Region} (h : BP A) (ind : Independent A) :
    Meager A := by
  apply Classical.byContradiction
  intro big
  obtain ⟨n, g⟩ := edges_at_all_late_bits h big
  obtain ⟨x, a, b⟩ := g n (Nat.le_refl n)
  exact ind x n a b

theorem no_regular (c : Stream → Nat)
    (reg : ∀ i, BP (fun x => c x = i)) : ¬ Proper c := by
  intro good
  have small (i : Nat) : Meager (fun x => c x = i) := by
    apply independent_small (reg i)
    intro x k a b
    exact good x k (a.trans b.symm)
  have all := meager_union (fun i x => c x = i) small
  obtain ⟨x, _, out⟩ := escape all (fun _ => false) 0
  exact out ⟨c x, rfl⟩

theorem no_borel (c : Stream → Nat)
    (reg : ∀ i, Borel (fun x => c x = i)) : ¬ Proper c :=
  no_regular c (fun i => borel_bp (reg i))

theorem neither_regular (b : Bool) : ¬ BP (fun x => paint x = b) := by
  intro h
  have g := complement_bp h
  have small := independent_small h (by
    intro x k e f
    exact proper_paint x k (e.trans f.symm))
  have other := independent_small g (by
    intro x k e f
    apply proper_paint x k
    change paint x ≠ b at e
    change paint (flip k x) ≠ b at f
    cases b <;> cases hx : paint x <;> cases hy : paint (flip k x) <;>
      simp_all)
  obtain ⟨x, _, out⟩ := escape (combine small other) (fun _ => false) 0
  exact out (Classical.em (paint x = b))

/-!
### Exercise 5.5. Delete most of the edges

Keep only the moves with even indices. Does a countable Borel palette
now suffice? What if the retained set of indices is bounded?

Hint. Track the dependence on k in Theorem 5.3.

Solution. The proof needs only one permitted k beyond the chosen
length n. For the even indices, use 2n. For any unbounded set the
same argument applies. In contrast, if every allowed k is below m,
color by the parity of the first m bits relative to the all-zero
stream. This depends on a fixed finite prefix and each permitted
flip toggles it by Lemma 2.2. Every color class is open, hence Borel.
The empty set of moves is included by taking m equal to zero.

The formal version names the two colors by 0 and 1 and packages the
two directions as a criterion for a countable Borel coloring.
-/

def Allowed (J : Nat → Prop) (c : Stream → Nat) : Prop :=
  ∀ x k, J k → c x ≠ c (flip k x)

theorem parity_agrees {x y : Stream} (z : Stream) (m : Nat)
    (h : Agree m x y) : parity x z m = parity y z m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have g : Agree m x y := fun i hi => h i (by omega)
    simp only [parity, ih g, h m (by omega)]

theorem bounded_criterion (J : Nat → Prop) :
    (∃ c : Stream → Nat, Allowed J c ∧ ∀ i, Borel (fun x => c x = i)) ↔
      ∃ m, ∀ k, J k → k < m := by
  constructor
  · rintro ⟨c, good, reg⟩
    apply Classical.byContradiction
    intro unbounded
    have small (i : Nat) : Meager (fun x => c x = i) := by
      apply Classical.byContradiction
      intro big
      obtain ⟨m, hit⟩ := edges_at_all_late_bits (borel_bp (reg i)) big
      apply unbounded
      refine ⟨m, ?_⟩
      intro k hk
      apply Nat.lt_of_not_ge
      intro ge
      obtain ⟨x, a, b⟩ := hit k ge
      exact good x k hk (a.trans b.symm)
    have all := meager_union (fun i x => c x = i) small
    obtain ⟨x, _, out⟩ := escape all (fun _ => false) 0
    exact out ⟨c x, rfl⟩
  · rintro ⟨m, bound⟩
    let zero : Stream := fun _ => false
    let c := fun x => (parity x zero m).toNat
    refine ⟨c, ?_, ?_⟩
    · intro x k hk
      unfold c
      rw [parity_flip, ite_eq_left (bound k hk)]
      cases parity x zero m <;> decide
    · intro i
      apply Borel.opened
      intro x hx
      refine ⟨m, ?_⟩
      intro y hy
      unfold c at *
      rw [← parity_agrees zero m hy]
      exact hx

/-!
### Reading note

A. S. Kechris, S. Solecki and S. Todorcevic, Borel Chromatic Numbers
(1999), develops the broader problem of finding definable colorings.
Our proof treats the graph generated by individual bit flips and its
coordinate restrictions. The Borel and category constructions here use
explicit cylinders on binary streams. Extending the conclusions to
other spaces or obtaining a general graph dichotomy requires further
arguments.
-/

/-!
## 6. Moving a coloring along a map

Suppose a map f sends every edge of a graph R to an edge of S. A
coloring c of S then gives a coloring of R by assigning x the color
c (f x). If adjacent vertices in R acquired the same color, their
images would be adjacent vertices of S with the same color, a
contradiction. This is the direction in which colorings travel:
toward the domain of the edge-preserving map.

For Borel colorings we need control over inverse images. The new
class of color i is the inverse image of the old class of color i.
If f has Borel inverse images of Borel sets, each new class is
Borel. Thus an obstruction in R transfers toward S, in the
opposite direction from a coloring. This gives a reusable method:
construct the map by examining edges, then verify its regularity
by examining inverse images.

### Exercise

A graph has a three-coloring with all three colors in use. Give a
reason why a pullback along an edge-preserving map can use fewer colors.

### Solution

A color class can miss the range of the map. It then has empty
inverse image. In particular, a map from a single edge to two
adjacent vertices uses just the colors of those two vertices.
The empty inverse image is open and hence Borel.
-/

def GraphColoring {K : Type} (R : Stream → Stream → Prop) (c : Stream → K) : Prop :=
  ∀ x y, R x y → c x ≠ c y

def BorelPreimages (f : Stream → Stream) : Prop :=
  ∀ A : Region, Borel A → Borel (fun x => A (f x))

theorem graphColoring_pullback {K : Type} {R S : Stream → Stream → Prop}
    {f : Stream → Stream} {c : Stream → K}
    (mapEdge : ∀ x y, R x y → S (f x) (f y))
    (color : GraphColoring S c) : GraphColoring R (fun x => c (f x)) :=
  fun x y edge => color (f x) (f y) (mapEdge x y edge)

theorem borelColoring_pullback {K : Type} {R S : Stream → Stream → Prop}
    {f : Stream → Stream} {c : Stream → K}
    (mapEdge : ∀ x y, R x y → S (f x) (f y))
    (regular : BorelPreimages f) (color : GraphColoring S c)
    (classes : ∀ i, Borel (fun x => c x = i)) :
    GraphColoring R (fun x => c (f x)) ∧
      ∀ i, Borel (fun x => c (f x) = i) :=
  ⟨graphColoring_pullback mapEdge color, fun i => regular _ (classes i)⟩

/-!
## 7. Testing regularity on open sets

A continuous map has open inverse images of open sets. This suffices
for Borel inverse images. Indeed, membership in the inverse image
of the complement of A means that the image point does not belong
to A. Membership in the inverse image of a countable union means
that there is an index whose set contains the image point. Thus
inverse images preserve complements and countable unions. Induct on
the construction of a Borel set: the open case uses continuity,
and the two remaining cases apply these identities.

### Worked example

Prefix each stream with a zero. Two input streams agreeing below m
produce output streams that also agree below m. The outputs agree
at zero by construction. At coordinate j+1 below m agreement
follows from input agreement at j. If the image of x belongs to an
open set, choose a cylinder of length m around the image contained
in the set. All inputs in the cylinder of length m around x then
have images in the chosen output cylinder.

### Exercise

Give a continuous map of Cantor space whose image of an open set
is not open.

### Solution

Use the constant map to the all-zero stream. Each inverse image
is empty or the whole space. The image of the whole space is a
singleton. Every cylinder around the all-zero stream contains a
stream with a one after the prescribed prefix, so this singleton
contains no neighborhood of its point.
-/

theorem borel_preimages_of_open (f : Stream → Stream)
    (continuous : ∀ U : Region, OpenSet U → OpenSet (fun x => U (f x))) :
    BorelPreimages f := by
  intro A h
  induction h with
  | opened op => exact Borel.opened (continuous _ op)
  | complement _ ih => exact Borel.complement ih
  | union A _ ih => exact Borel.union (fun i x => A i (f x)) ih

def prefixZero (x : Stream) : Stream
  | 0 => false
  | n + 1 => x n

theorem prefixZero_agrees {x y : Stream} {m : Nat} (h : Agree m x y) :
    Agree m (prefixZero x) (prefixZero y) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

theorem prefixZero_open (U : Region) (h : OpenSet U) :
    OpenSet (fun x => U (prefixZero x)) := by
  intro x hx
  obtain ⟨m, inside⟩ := h (prefixZero x) hx
  exact ⟨m, fun y hy => inside (prefixZero y) (prefixZero_agrees hy)⟩

theorem prefixZero_borel : BorelPreimages prefixZero :=
  borel_preimages_of_open prefixZero prefixZero_open


/-!
## 8. Deleting the first move

Let the target graph permit flips at positive coordinates only. The
initial-zero map sends a flip at coordinate k to the flip at k+1
of the image stream. At zero both sides of this identity are zero.
At a positive coordinate j+1, the flip on either side changes the
bit precisely when j equals k. This proves equality at each
coordinate and therefore equality of streams.

If the target had a countable Borel coloring, compose it with the
initial-zero map. The identity makes the composite proper for the
full flip graph. The inverse-image theorem makes the new color
classes Borel. Chapter 5 would then give a bound for all natural
numbers, impossible because a proposed bound m does not exceed m.

### Exercise

Why does deleting all but the zeroth move give a different result?

### Solution

Color a stream by its zeroth bit. The only permitted move exchanges
the two colors, and each color class is a cylinder of length one.
The two cases illustrate why the earlier criterion distinguishes
a bounded set of moves from an unbounded one.
-/

theorem prefixZero_flip (x : Stream) (k : Nat) :
    prefixZero (flip k x) = flip (k + 1) (prefixZero x) := by
  funext i
  cases i with
  | zero => simp [prefixZero, flip]
  | succ i => simp [prefixZero, flip]

theorem positive_moves_obstruction :
    ¬ (∃ c : Stream → Nat, Allowed (fun k => 0 < k) c ∧
      ∀ i, Borel (fun x => c x = i)) := by
  rintro ⟨c, good, classes⟩
  have pulled : Allowed (fun _ => True) (fun x => c (prefixZero x)) := by
    intro x k _
    change c (prefixZero x) ≠ c (prefixZero (flip k x))
    rw [prefixZero_flip]
    exact good (prefixZero x) (k + 1) (by omega)
  obtain ⟨m, bound⟩ := (bounded_criterion (fun _ => True)).mp
    ⟨_, pulled, fun i => prefixZero_borel _ (classes i)⟩
  exact (Nat.lt_irrefl m) (bound m True.intro)


end F17
