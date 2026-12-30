import Std
import Mathlib.Order.Ideal

set_option doc.verso.suggestions false
set_option warningAsError true

namespace MathBooks.Forcing

/-!
# Forcing

## 1. Finite information

### 1.1  What a finite observation decides

Imagine an infinite row of switches behind a screen. A window shows
two switches, off and then on. Could the third switch be on? Could
it be off? Both answers fit the observation. The point of a forcing
condition is to record precisely the commitments already made.

A *branch* is a function from the natural numbers to the two truth
values, false for off and true for on. Positions start at zero. A *condition* is a finite list
of those values. A branch fits a condition when the two agree at
every position strictly below the length of the list. We call the set
of fitting branches its *cylinder*. Here a set can be given
by its membership predicate.

The empty condition puts no constraint on a branch. Indeed, the
index bound for a mismatch would be a natural number below zero.
In the formal statement, the proof of that bound also makes the
list lookup safe.
-/

abbrev Condition := List Bool
abbrev Branch := Nat → Bool

def Fits (x : Branch) (p : Condition) : Prop :=
  ∀ i, ∀ h : i < p.length, x i = p[i]

theorem fits_empty (x : Branch) : Fits x [] := by
  intro i hi
  exact False.elim (Nat.not_lt_zero i hi)

/-!
### 1.2  Two futures for one observation

Write a branch that is on at position one, takes a chosen value
at position two and is off everywhere else. This is a concrete
answer to the question about the third switch. The first two
entries fit either choice. The functions differ because evaluation
at two would turn an equality between them into an equality
between false and true.

There are two proof techniques here. To verify the observation,
use the bound on the index to reduce to positions zero and one.
To distinguish functions, a single argument with different outputs
suffices. In the last line of the proof, the arguments of the two
functions have already been fixed, so the contradiction reduces
by computation.
-/

def window (b : Bool) : Branch :=
  fun i => if i = 1 then true else if i = 2 then b else false

theorem window_fits (b : Bool) : Fits (window b) [false, true] := by
  intro i hi
  change i < 2 at hi
  have cases' : i = 0 ∨ i = 1 := by omega
  rcases cases' with rfl | rfl <;> rfl

theorem third_switch (b : Bool) : window b 2 = b := by rfl

theorem different_futures : window false ≠ window true := by
  intro h
  have bad : false = true := congrFun h 2
  exact Bool.false_ne_true bad

/-!
### 1.3  Why the order points backwards

A condition q *extends* p if p is an initial segment of q.
The notation in many texts is q ≤ p. A stronger condition sits
lower in the order. The argument order of `Extends q p` follows
that convention. The relation `p <+: q` in Lean means that
appending some list to p gives q.

The empty suffix witnesses reflexivity. For transitivity,
concatenate the two suffixes in the order in which the observations
were made. If each list extends the other, their lengths are equal
by the two length inequalities. A prefix of the full length is
the entire list. These three properties make extension a partial
order. We keep it separate from any other order on lists.
-/

def Extends (q p : Condition) : Prop := p <+: q

theorem extends_self (p : Condition) : Extends p p :=
  ⟨[], List.append_nil p⟩

theorem extends_trans {r q p : Condition}
    (hr : Extends r q) (hq : Extends q p) : Extends r p := by
  obtain ⟨s, rfl⟩ := hq
  obtain ⟨t, rfl⟩ := hr
  exact ⟨s ++ t, (List.append_assoc p s t).symm⟩

theorem extends_antisymm {p q : Condition}
    (h : Extends q p) (k : Extends p q) : p = q :=
  List.IsPrefix.eq_of_length h
    (Nat.le_antisymm (List.IsPrefix.length_le h)
      (List.IsPrefix.length_le k))

/-!
### 1.4  Reading the order on cylinders

The new information in an extension does not disturb any old
answer. More precisely, if q extends p, every branch fitting q
fits p. Fix a position below the length of p. It lies below the
length of q as well. The given branch reads the bit of q at
this position, and the prefix relation identifies it with the
bit of p. This proves inclusion of cylinders.

The converse direction of inclusion can fail for a particular
extension. Take the condition with two entries from our opening
example and append true. The branch with its third switch off
fits the shorter list. It cannot fit the longer one since the
entry at position two would have to be true. Together with the
first result this proves strict containment in this example.
-/

theorem restrict_fit {x : Branch} {p q : Condition}
    (h : Extends q p) (hx : Fits x q) : Fits x p := by
  intro i hi
  have hj := Nat.lt_of_lt_of_le hi (List.IsPrefix.length_le h)
  exact (hx i hj).trans (List.IsPrefix.getElem h hi).symm

theorem strict_example :
    Extends [false, true, true] [false, true] ∧
    Fits (window false) [false, true] ∧
    ¬ Fits (window false) [false, true, true] := by
  refine ⟨⟨[true], rfl⟩, window_fits false, ?_⟩
  intro h
  exact Bool.false_ne_true (h 2 (by decide))

/-!
### 1.5  A branch through every condition

Can a condition promise something impossible? To settle this,
fill every unrecorded position with a fixed bit. Looking up
an index with a question mark gives an optional bit. On an
index in range, the lookup returns the recorded bit and the
default plays no role. Outside that range, it returns no bit,
so the default takes effect.

This construction does more than establish that each cylinder
has a member. At every still unrecorded index it realizes either
answer on demand. In particular there is no need to appeal to
an infinite choice of future observations. A single uniform
default suffices for one requested answer.
-/

def fill (p : Condition) (b : Bool) : Branch :=
  fun i => p[i]?.getD b

theorem fill_fits (p : Condition) (b : Bool) : Fits (fill p b) p := by
  intro i hi
  unfold fill
  rw [List.getElem?_eq_getElem hi]
  rfl

theorem fill_outside (p : Condition) (b : Bool) {i : Nat}
    (hi : p.length ≤ i) : fill p b i = b := by
  unfold fill
  rw [List.getElem?_eq_none hi]
  rfl

theorem two_answers (p : Condition) {i : Nat} (hi : p.length ≤ i)
    (b : Bool) : ∃ x, Fits x p ∧ x i = b :=
  ⟨fill p b, fill_fits p b, fill_outside p b hi⟩

/-!
### 1.6  The exact test for an atomic decision

Say that p forces the atomic answer b at i if every branch in
its cylinder has that bit there. We are defining only the
coordinate relation. A forcing relation for set theoretic
formulas would also have to interpret names and quantifiers.

A condition forces the answer precisely when its lookup returns
that bit. First suppose the answer is forced. For an index in
range, evaluate on a branch obtained by filling the tail. For an
index out of range, fill the tail with the opposite bit. The
forced equality would equate a Boolean with its negation, which
fails for both Booleans. Conversely, a successful lookup gives
an index in range and the stored value. Every fitting branch
agrees with it by definition.
-/

def ForcesBit (p : Condition) (i : Nat) (b : Bool) : Prop :=
  ∀ x, Fits x p → x i = b

theorem bit_test (p : Condition) (i : Nat) (b : Bool) :
    ForcesBit p i b ↔ p[i]? = some b := by
  constructor
  · intro h
    by_cases hi : i < p.length
    · have hfit := fill_fits p false
      exact List.getElem?_eq_some_iff.mpr
        ⟨hi, (hfit i hi).symm.trans (h _ hfit)⟩
    · obtain ⟨x, hx, hv⟩ := two_answers p (Nat.le_of_not_gt hi) (!b)
      exact False.elim ((Bool.not_eq_self b).mp
        (hv.symm.trans (h x hx)))
  · intro h x hx
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
    exact (hx i hi).trans he

/-!
### 1.7  Splitting a condition

An atomic decision persists along extensions. Every branch
through the stronger condition passes through the weaker one,
where the assertion already holds.

Two conditions are *compatible* if one condition extends both.
Append false to p on one side and true on the other. Each child
extends p. At position equal to the old length the lookup is
now the first entry of the appended singleton. Thus each child
forces its chosen bit. If a common extension existed, filling
its tail would give a branch through both children. That
branch would take two different values at one position.

This is why a request to decide a bit must be distinguished
from a request to decide it in a prescribed way.
-/

theorem persists {p q : Condition} {i : Nat} {b : Bool}
    (h : Extends q p) (f : ForcesBit p i b) : ForcesBit q i b :=
  fun x hx => f x (restrict_fit h hx)

def Compatible (p q : Condition) : Prop :=
  ∃ r, Extends r p ∧ Extends r q

theorem child (p : Condition) (b : Bool) :
    Extends (p ++ [b]) p ∧ ForcesBit (p ++ [b]) p.length b := by
  refine ⟨List.prefix_append _ _, (bit_test _ _ _).mpr ?_⟩
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem split (p : Condition) :
    ¬ Compatible (p ++ [false]) (p ++ [true]) := by
  rintro ⟨r, hl, hr⟩
  have hx := fill_fits r false
  have l := persists hl (child p false).2 _ hx
  have r' := persists hr (child p true).2 _ hx
  exact Bool.false_ne_true (l.symm.trans r')

/-!
### 1.8  Exercise. When do cylinders intersect?

**Problem.** Prove that any two conditions fitting the same
branch are comparable by extension. Deduce that two cylinders
intersect exactly when the conditions are compatible.

**Difficulty.** ★★★

**Conceptual hint.** Picture the two observations ending at different times.

**Strategy.** Compare lengths before comparing bits. For the reverse
direction, decide how to continue a common extension forever.

**Solution.** Suppose p is no longer than q. At each position
of p both lists read the bit of the common branch. Hence p is
a prefix of q. If q is the shorter list, interchange the two
roles. In either case the longer list itself is a witness to
compatibility. Conversely, fill a common extension with false
beyond its end. Restriction puts the resulting branch into both
cylinders. Equal lengths cause no exception to the argument.
-/

theorem shared_prefix {x : Branch} {p q : Condition}
    (hp : Fits x p) (hq : Fits x q) (hl : p.length ≤ q.length) :
    Extends q p := by
  refine List.prefix_iff_getElem.mpr ⟨hl, ?_⟩
  intro i hi
  exact (hp i hi).symm.trans (hq i (Nat.lt_of_lt_of_le hi hl))

theorem comparable {x : Branch} {p q : Condition}
    (hp : Fits x p) (hq : Fits x q) : Extends q p ∨ Extends p q := by
  rcases Nat.le_total p.length q.length with h | h
  · exact Or.inl (shared_prefix hp hq h)
  · exact Or.inr (shared_prefix hq hp h)

theorem cylinder_test (p q : Condition) :
    (∃ x, Fits x p ∧ Fits x q) ↔ Compatible p q := by
  constructor
  · rintro ⟨x, hp, hq⟩
    rcases comparable hp hq with h | h
    · exact ⟨q, h, extends_self q⟩
    · exact ⟨p, extends_self p, h⟩
  · rintro ⟨r, hp, hq⟩
    have h := fill_fits r false
    exact ⟨_, restrict_fit hp h, restrict_fit hq h⟩

/-!
### 1.9  Exercise. Does failure force the opposite?

**Problem.** If the condition fails to force true at a
position, must it force false there? Replace the incorrect
claim by a criterion for the existence of some decision.

**Difficulty.** ★★

**Conceptual hint.** Separate a failed lookup from a recorded false bit.

**Strategy.** Examine coordinate zero of the empty condition.
For the general criterion, split according to whether the
lookup is in range.

**Solution.** The empty list has no entry at zero, so neither
of the two tests can succeed. In general a forced bit provides
a successful lookup, hence a bound on the index. Conversely
an index in range provides a witness, namely the recorded bit.
Notice that absence of a commitment leaves both possibilities
open. It is different from having recorded a negative answer.
-/

theorem undecided :
    ¬ ForcesBit [] 0 true ∧ ¬ ForcesBit [] 0 false := by
  rw [bit_test, bit_test]
  decide

theorem some_decision (p : Condition) (i : Nat) :
    (∃ b, ForcesBit p i b) ↔ i < p.length := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hi, _⟩ :=
      List.getElem?_eq_some_iff.mp ((bit_test p i b).mp hb)
    exact hi
  · intro hi
    exact ⟨p[i], (bit_test _ _ _).mpr
      (List.getElem?_eq_getElem hi)⟩

/-!
## 2. Meeting countably many requests

### 2.1  A finite response to any one request

A requirement D is a predicate on conditions. It is *dense*
when every starting condition has an extension in D. The
extension may depend on the starting condition. A branch *hits*
D if one of its finite prefixes belongs to D. These are two
different quantifier patterns. Density asks about all starting
conditions. A hit supplies one witness for one branch.

For any fixed position i it is dense to decide the bit there.
Append a block of i plus one zeroes. This preserves the initial
segment and gives length strictly greater than i, even if the
initial segment was empty. Apply the decision criterion of
Section 1.9. We have made no attempt to minimize the length
of the extension.
-/

abbrev Requirement := Condition → Prop

def Dense (D : Requirement) : Prop :=
  ∀ p, ∃ q, Extends q p ∧ D q

def Hits (x : Branch) (D : Requirement) : Prop :=
  ∃ p, Fits x p ∧ D p

def room (p : Condition) (i : Nat) : Condition :=
  p ++ List.replicate (i + 1) false

theorem room_spec (p : Condition) (i : Nat) :
    Extends (room p i) p ∧ i < (room p i).length := by
  refine ⟨List.prefix_append _ _, ?_⟩
  simp only [room, List.length_append, List.length_replicate]
  omega

theorem decisions_dense (i : Nat) :
    Dense (fun p => ∃ b, ForcesBit p i b) := by
  intro p
  obtain ⟨hp, hi⟩ := room_spec p i
  exact ⟨_, hp, (some_decision _ _).mpr hi⟩

/-!
### 2.2  Exercise. Two dense sets with empty intersection

**Problem.** Show that ending in a specified bit is a dense
requirement. Can a single condition satisfy both of these
requirements at once?

**Difficulty.** ★★

**Conceptual hint.** A hit belongs to a branch. A last bit belongs to a finite list.

**Strategy.** The appended bit becomes the last bit. Read the
last entry with an optional lookup so the empty condition is
included.

**Solution.** Appending the requested bit is always permitted
and produces the requested last entry. A list ending in both
bits would give two different values for a single lookup.
Even the empty list cannot do this. One branch can nevertheless
hit both sets. Our example from Section 1.2 has a prefix of
length one ending in false and a prefix of length two ending
in true. Hits can have distinct witnesses. We must remember
this distinction when constructing a sequence of responses.
-/

def Ends (b : Bool) (p : Condition) : Prop :=
  p.getLast? = some b

theorem ends_dense (b : Bool) : Dense (Ends b) := by
  intro p
  exact ⟨p ++ [b], List.prefix_append _ _, by simp [Ends]⟩

theorem disjoint_ends (p : Condition) :
    ¬ (Ends false p ∧ Ends true p) := by
  intro h
  have bad : some false = some true := h.1.symm.trans h.2
  contradiction

theorem hits_both : Hits (window false) (Ends false) ∧
    Hits (window false) (Ends true) := by
  have h := window_fits false
  exact ⟨⟨[false], restrict_fit (q := [false, true])
    ⟨[true], rfl⟩ h, rfl⟩, ⟨_, h, rfl⟩⟩

/-!
### 2.3  A schedule that cannot stall

Let the requests be indexed by the natural numbers and assume
each is dense. At stage n, first extend the current list p to
leave room for coordinate n. Then use density of request n to
obtain a further extension q in that set. Transitivity makes q
an extension of p. Its length is at least that of the padded
list, so it records the bit at n.

The order of these operations matters. Padding after meeting
the request can destroy the last-bit test. The one-bit list 1
ends in true. Padding it for index zero gives the two-bit list 10,
which fails that test by direct evaluation. The
construction below uses choice to select one available response
for each input. A proof that a response exists need not supply
an algorithm for finding one. This is the first noncomputable
construction in the argument.
-/

theorem padding_loses_hit :
    Ends true [true] ∧ ¬ Ends true (room [true] 0) := by
  constructor
  · rfl
  · intro h
    have he : some false = some true := h
    exact Bool.false_ne_true (Option.some.inj he)

theorem respond {D : Requirement} (hD : Dense D)
    (p : Condition) (n : Nat) :
    ∃ q, Extends q p ∧ n < q.length ∧ D q := by
  obtain ⟨q, hq, hd⟩ := hD (room p n)
  obtain ⟨hp, hn⟩ := room_spec p n
  exact ⟨q, extends_trans hq hp,
    Nat.lt_of_lt_of_le hn (List.IsPrefix.length_le hq), hd⟩

variable {D : Nat → Requirement}

noncomputable def play (hD : ∀ n, Dense (D n))
    (p : Condition) : Nat → Condition
  | 0 => p
  | n + 1 => Classical.choose (respond (hD n) (play hD p n) n)

/-!
### 2.4  The invariant across two stages

The condition at time zero is the prescribed starting condition.
At time n plus one the chosen response extends the condition
at time n, records the bit at n, and meets requirement n. These
are exactly the three properties in the existence proof just
given. Extract them with the specification of choice.

For any m at most n, the condition at n extends the one at m.
Induct on the evidence that m is at most n. Equality uses
reflexivity. A successor step adds one response to the extension
already obtained. The induction carries the prefix relation
only. We have made no assumption that membership in a request
survives a further extension.
-/

theorem step (hD : ∀ n, Dense (D n)) (p : Condition) (n : Nat) :
    Extends (play hD p (n + 1)) (play hD p n) ∧
    n < (play hD p (n + 1)).length ∧ D n (play hD p (n + 1)) := by
  rw [play]
  exact Classical.choose_spec (respond (hD n) (play hD p n) n)

theorem later (hD : ∀ n, Dense (D n)) (p : Condition)
    {m n : Nat} (h : m ≤ n) :
    Extends (play hD p n) (play hD p m) := by
  induction h with
  | refl => exact extends_self _
  | step _ ih => exact extends_trans (step hD p _).1 ih

/-!
### 2.5  Reading the infinite branch

Read the bit at position i from stage i plus one. The length
guarantee makes this possible at every position. Why should
this branch fit a prefix observed at a completely different
time n?

Take an index i present at stage n. Both stages contain the
index. If stage n is earlier, the bit at n persists to the
reading stage. If the reading stage is earlier, the bit read
there persists to n. In either case the entries agree. The
following proof compares the times directly, so it also
covers equality. The definition of the branch makes each
coordinate depend on a single finite observation.
-/

noncomputable def limit (hD : ∀ n, Dense (D n))
    (p : Condition) : Branch :=
  fun i => (play hD p (i + 1))[i]'(step hD p i).2.1

theorem limit_fits (hD : ∀ n, Dense (D n))
    (p : Condition) (n : Nat) : Fits (limit hD p) (play hD p n) := by
  intro i hi
  unfold limit
  rcases Nat.le_total n (i + 1) with h | h
  · exact (List.IsPrefix.getElem (later hD p h) hi).symm
  · exact List.IsPrefix.getElem (later hD p h) (step hD p i).2.1

/-!
### 2.6  The countable dense set lemma

**Theorem.** Given a sequence of dense requirements and any
finite starting condition, some branch fits the starting
condition and hits every requirement in the sequence.

**Proof.** Use the limit branch. Its agreement with stage
zero gives the prescribed start. For request n choose the
prefix at stage n plus one. It fits the branch and belongs
to the requested set by construction.

There is also a uniqueness statement with a narrower scope.
Once the entire sequence of chosen responses is fixed, only
one branch fits every stage. Another such branch agrees with
the reading at stage i plus one for every i. Extensionality
then identifies the two functions. This argument depends on
the actual responses selected for the list of requests.
-/

theorem meet_countably (hD : ∀ n, Dense (D n)) (p : Condition) :
    ∃ x, Fits x p ∧ ∀ n, Hits x (D n) := by
  refine ⟨limit hD p, ?_, ?_⟩
  · simpa only [play] using limit_fits hD p 0
  · intro n
    exact ⟨_, limit_fits hD p (n + 1), (step hD p n).2.2⟩

theorem unique_limit (hD : ∀ n, Dense (D n)) (p : Condition)
    (x : Branch) (h : ∀ n, Fits x (play hD p n)) :
    x = limit hD p := by
  funext i
  exact h (i + 1) i (step hD p i).2.1

/-!
### 2.7  Avoiding a prescribed branch

Fix a branch y. Consider the requirement that a condition
exclude y from its cylinder. This set is dense. Starting from
p, compute the bit of y at the first free position. Append its
opposite to p. If y fitted that child, its value there would
equal its own negation. This argument works even if p already
disagrees with y. Exclusion also persists under extension,
since a fit to a longer list restricts to the shorter one.

A useful boundary now appears. No single branch can hit
every dense requirement. Given any proposed branch, use the
dense set excluding that very branch. A witness for a hit
would have to fit the branch and simultaneously exclude it.
In the countable lemma the family of requests is fixed
before the branch is chosen.
-/

def Avoid (y : Branch) (p : Condition) : Prop := ¬ Fits y p

theorem avoid_dense (y : Branch) : Dense (Avoid y) := by
  intro p
  have hc := child p (!(y p.length))
  refine ⟨_, hc.1, ?_⟩
  intro h
  exact (Bool.not_eq_self _).mp (hc.2 y h).symm

theorem avoid_persists {y : Branch} {q p : Condition}
    (h : Extends q p) (a : Avoid y p) : Avoid y q :=
  fun hx => a (restrict_fit h hx)

theorem no_absolute_generic (x : Branch) :
    ¬ (∀ U : Requirement, Dense U → Hits x U) := by
  intro all
  obtain ⟨p, hx, ha⟩ := all (Avoid x) (avoid_dense x)
  exact ha hx

/-!
### 2.8  Exercise. Escaping an entire catalogue

**Problem.** A catalogue gives a branch for each natural
number. Prove that every cylinder contains a branch missing
from the catalogue. Deduce that no such catalogue is onto.

**Difficulty.** ★★★★

**Conceptual hint.** Let each catalogue entry determine one obstruction.

**Strategy.** Use one exclusion request per entry. A mismatch
may occur at any position in the witnessing prefix.

**Solution.** For the nth requirement take the conditions
that exclude the nth entry. Section 2.7 gives density, so the
countable lemma produces a branch x through the given cylinder.
If x equalled entry n, the prefix witnessing the nth hit
would both accept and exclude that entry. This proves the
first assertion. Starting with the empty list produces a
branch absent from the whole enumeration. Repeated entries
in the catalogue do not affect either argument.
-/

theorem escape (ys : Nat → Branch) (p : Condition) :
    ∃ x, Fits x p ∧ ∀ n, x ≠ ys n := by
  obtain ⟨x, hx, hits⟩ :=
    meet_countably (D := fun n => Avoid (ys n))
      (fun n => avoid_dense (ys n)) p
  refine ⟨x, hx, ?_⟩
  intro n he
  obtain ⟨q, hq, ha⟩ := hits n
  exact ha (he ▸ hq)

theorem no_enumeration (ys : Nat → Branch) :
    ¬ (∀ x : Branch, ∃ n, ys n = x) := by
  intro onto
  obtain ⟨x, _, fresh⟩ := escape ys []
  obtain ⟨n, hn⟩ := onto x
  exact fresh n hn.symm

/-!
### 2.9  A filter of observations

In our convention a *filter* contains some condition, contains
every weaker condition above a member, and supplies a common
stronger member for each pair of members. The last clause says
more than compatibility in the ambient order. The common
extension must still belong to the filter.

For a fixed branch x, take all the conditions it fits. The
empty condition witnesses nonemptiness. Restriction gives
closure under weakening. Finally, any two prefixes of x are
comparable by Section 1.8. The longer of the pair belongs to
the filter and extends both. Thus the finite observations of
a single infinite object form a filter without having to make
a new choice for each pair.
-/

def IsFilter (G : Condition → Prop) : Prop :=
  (∃ p, G p) ∧
  (∀ p q, G q → Extends q p → G p) ∧
  (∀ p q, G p → G q → ∃ r, G r ∧ Extends r p ∧ Extends r q)

theorem branch_filter (x : Branch) : IsFilter (Fits x) := by
  refine ⟨⟨[], fits_empty x⟩, ?_, ?_⟩
  · intro p q hq h
    exact restrict_fit h hq
  · intro p q hp hq
    rcases comparable hp hq with h | h
    · exact ⟨q, hq, h, extends_self q⟩
    · exact ⟨p, hp, extends_self p, h⟩

/-!
### 2.10  Exercise. A generic filter for a given list

**Problem.** Call a filter generic for a listed family if
it meets each set on the list. Produce one through a given
condition p for any sequence of dense sets. Can the filter
be required to contain both children of p?

**Difficulty.** ★★★

**Conceptual hint.** Use the same branch for all the requirements.

**Strategy.** Read a hit as a witness to an intersection. For
the second question use the last clause of the filter laws.

**Solution.** Take the branch given by the countable lemma.
Its prefix filter contains p. A hit on request n supplies a
prefix that is both a member and a witness to that request.
If a filter contained both children, directedness would give
a common extension, contradicting the splitting result.

This is the countable dense set argument for binary strings.
The family is an explicit sequence in the surrounding universe.
The result by itself says nothing about the truth of formulas
in an extension of a model of set theory.
-/

def GenericFor (G : Condition → Prop) (U : Nat → Requirement) :
    Prop := IsFilter G ∧ ∀ n, ∃ q, G q ∧ U n q

theorem generic_through (hD : ∀ n, Dense (D n)) (p : Condition) :
    ∃ G, GenericFor G D ∧ G p := by
  obtain ⟨x, hx, hits⟩ := meet_countably hD p
  exact ⟨Fits x, ⟨branch_filter x, hits⟩, hx⟩

theorem filter_cannot_split {G : Condition → Prop} (h : IsFilter G)
    (p : Condition) : ¬ (G (p ++ [false]) ∧ G (p ++ [true])) := by
  rintro ⟨hl, hr⟩
  obtain ⟨r, _, h1, h2⟩ := h.2.2 _ _ hl hr
  exact split p ⟨r, h1, h2⟩

/-!
## 3. Recovering a branch from a filter

### 3.1  Agreement before existence

The filter in Chapter 2 came from a branch. Suppose instead
that someone hands us a filter G with no branch attached. How
could we read position i? We would like to take the bit from
any member long enough to show it. Two separate problems arise.
Such a member has to exist, and the answer must be independent
of the witness.

First handle independence. If p and q belong to G, take a member
r extending both. At an index visible in both lists, the prefix
relations identify each bit with the corresponding entry of r.
Transitivity of equality gives agreement. The proof uses
directedness alone. Existence of long members will require a
different hypothesis.

In Lean the hypotheses hp and hq of membership are separate from
the index bounds hi and hj. The common list r carries the two
comparisons. The proof of an index bound has no effect on the
value of the bit read there.
-/

variable {G : Condition → Prop}

theorem overlap (hg : IsFilter G) {p q : Condition}
    (hp : G p) (hq : G q) (i : Nat)
    (hi : i < p.length) (hj : i < q.length) : p[i] = q[i] := by
  obtain ⟨r, _, rp, rq⟩ := hg.2.2 p q hp hq
  have hr := Nat.lt_of_lt_of_le hi (List.IsPrefix.length_le rp)
  calc
    p[i] = r[i] := List.IsPrefix.getElem rp hi
    _ = q[i] := (List.IsPrefix.getElem rq hj).symm

/-!
### 3.2  Enough information for every bit

Call a family *unbounded in length* if, for every natural i,
it has a member of length strictly greater than i. This
quantifies over i first. No single finite list is required to
work for all i.

Let the ith length requirement ask for a list of length
greater than i. It is dense by the padding construction of
Section 2.1. A filter generic for these particular requests is
unbounded in length. Conversely, for a filter, unboundedness
supplies a witness for each of the requests, so it is generic
for this family.

The two directions merely unpack the same witnesses. A useful
reason to name the equivalence is that later families of dense
sets can include the length requirements among other requests.
-/

def UnboundedLength (G : Condition → Prop) : Prop :=
  ∀ i : Nat, ∃ p, G p ∧ i < p.length

def Long (i : Nat) (p : Condition) : Prop := i < p.length

theorem long_dense (i : Nat) : Dense (Long i) := by
  intro p
  exact ⟨room p i, room_spec p i⟩

theorem length_criterion (hg : IsFilter G) :
    GenericFor G Long ↔ UnboundedLength G := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨hg, h⟩

/-!
### 3.3  Reading with arbitrary witnesses

For each i, choose a member of G long enough to display
position i. Read that entry to obtain a function x on the
natural numbers. The choices need not have been arranged by
length or made in any particular order.

**Claim.** The branch x fits every filter member p. Indeed,
whenever i lies in p, the selected list for i and p are both
members showing i. The overlap lemma identifies their entries.
This proves agreement at all positions of p. □

Notice the division of labour in the proof. Length supplies
the data read by the function. Directedness ensures the
consistency of separate readings. The proof term called
`spec` records both membership and the strict length bound.
-/

noncomputable def recover (h : UnboundedLength G) : Branch :=
  fun i => (Classical.choose (h i))[i]'(Classical.choose_spec (h i)).2

theorem recover_fits (hg : IsFilter G) (h : UnboundedLength G)
    {p : Condition} (hp : G p) : Fits (recover h) p := by
  intro i hi
  have spec := Classical.choose_spec (h i)
  exact overlap hg spec.1 hp i spec.2 hi

/-!
### 3.4  The missing inclusion

Knowing that every observation in G agrees with the recovered
branch leaves a possible gap. Could some prefix of that branch
be missing from G?

Let p be any fitting prefix, including the empty one. Pick a
member q whose length exceeds the length of p. Both fit the
recovered branch by hypothesis and Section 3.3. Apply the
shared prefix lemma of Section 1.8 to conclude that q extends
p. Closure under weakening brings p into G. Together with
the preceding inclusion this recovers the family exactly.

Remove the empty list from an unbounded filter. Every strict
length witness survives. Two surviving members still have a
common strengthening in the family, since its length is at
least that of the first member. Yet weakening any surviving
member to the empty list would give positive length to the
empty list. This exposes the role of closure in the last step.
-/

theorem all_prefixes (hg : IsFilter G) (h : UnboundedLength G)
    {p : Condition} (hp : Fits (recover h) p) : G p := by
  obtain ⟨q, hq, hl⟩ := h p.length
  have ext := shared_prefix hp (recover_fits hg h hq)
    (Nat.le_of_lt hl)
  exact hg.2.1 p q hq ext

theorem recover_exact (hg : IsFilter G) (h : UnboundedLength G)
    (p : Condition) : G p ↔ Fits (recover h) p :=
  ⟨recover_fits hg h, all_prefixes hg h⟩

def positivePart (A : Condition → Prop) (p : Condition) : Prop :=
  A p ∧ 0 < p.length

theorem missing_empty (hg : IsFilter G) (h : UnboundedLength G) :
    UnboundedLength (positivePart G) ∧
    (∀ p q, positivePart G p → positivePart G q →
      ∃ r, positivePart G r ∧ Extends r p ∧ Extends r q) ∧
    ¬ IsFilter (positivePart G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨p, hp, hi⟩ := h i
    exact ⟨p, ⟨hp, Nat.lt_of_le_of_lt (Nat.zero_le i) hi⟩, hi⟩
  · intro p q hp hq
    obtain ⟨r, hr, rp, rq⟩ := hg.2.2 p q hp.1 hq.1
    have hl := Nat.lt_of_lt_of_le hp.2 (List.IsPrefix.length_le rp)
    exact ⟨r, ⟨hr, hl⟩, rp, rq⟩
  · intro hf
    obtain ⟨p, hp, hl⟩ := h 0
    exact (Nat.lt_irrefl 0) (hf.2.1 [] p ⟨hp, hl⟩ ⟨p, rfl⟩).2

/-!
### 3.5  Exercise. A filter that stops

**Problem.** Fix a finite list t. Show that its prefixes form
a filter of bounded length. Exhibit two different branches
consistent with every member of this filter.

**Difficulty.** ★★★

**Conceptual hint.** All recorded bits can agree while the next bit stays free.

**Strategy.** Find the longest member. Where can the two branches
first disagree?

**Solution.** The list t witnesses nonemptiness and is a common
extension for every pair. A prefix of a prefix of t is a
prefix of t by transitivity. All lengths are at most the length
of t. Fill t with false in one branch and true in the other.
Restriction shows that both branches fit every member, while
the bit just beyond t distinguishes them. This is a failure of
uniqueness even though directedness and closure both hold.
-/

def Stopped (t p : Condition) : Prop := Extends t p

theorem stopped_filter (t : Condition) : IsFilter (Stopped t) := by
  refine ⟨⟨t, extends_self t⟩, ?_, ?_⟩
  · exact fun _ _ h e => extends_trans h e
  · exact fun _ _ hp hq => ⟨t, extends_self t, hp, hq⟩

theorem stopped_bounded (t : Condition) :
    ¬ UnboundedLength (Stopped t) := by
  intro h
  obtain ⟨p, hp, hl⟩ := h t.length
  exact (Nat.not_lt_of_ge (List.IsPrefix.length_le hp)) hl

theorem stopped_ambiguous (t : Condition) :
    (∀ p, Stopped t p → Fits (fill t false) p ∧ Fits (fill t true) p)
    ∧ fill t false ≠ fill t true := by
  constructor
  · exact fun _ h => ⟨restrict_fit h (fill_fits t false),
      restrict_fit h (fill_fits t true)⟩
  · intro e
    have bad := congrFun e t.length
    rw [fill_outside t false (Nat.le_refl _),
        fill_outside t true (Nat.le_refl _)] at bad
    exact Bool.false_ne_true bad

/-!
### 3.6  Uniqueness without synchronized choices

**Theorem.** A filter with unbounded lengths is the prefix
filter of a unique branch.

**Proof.** Existence is the equality of membership predicates
from Section 3.4. For uniqueness, take any two candidate branches.
At an arbitrary index i, select a single member long enough
to read that index. Both candidates agree with this member,
so their values coincide at i. Function extensionality makes
the candidates equal. □

The uniqueness argument is useful even for a family that is
not a filter. Its only inputs are unboundedness and agreement
of both branches with the family. We record that more general
lemma first. The second proof supplies the two agreement
hypotheses by applying the forward implications of the two
membership equivalences.
-/

theorem same_reading (h : UnboundedLength G) {x y : Branch}
    (hx : ∀ p, G p → Fits x p) (hy : ∀ p, G p → Fits y p) :
    x = y := by
  funext i
  obtain ⟨p, hp, hl⟩ := h i
  exact (hx p hp i hl).trans (hy p hp i hl).symm

theorem representation (hg : IsFilter G) (h : UnboundedLength G) :
    ∃ x, (∀ p, G p ↔ Fits x p) ∧
      ∀ y, (∀ p, G p ↔ Fits y p) → y = x := by
  refine ⟨recover h, recover_exact hg h, ?_⟩
  intro y hy
  exact same_reading h (fun p => (hy p).mp)
    (fun p => (recover_exact hg h p).mp)

/-!
### 3.7  Exercise. What counts as a generic branch?

**Problem.** Let G be a filter with unbounded lengths. For an
arbitrary requirement U prove that G meets U exactly when its
recovered branch hits U. Extend the equivalence to a sequence
of requirements. Must those requirements be dense?

**Difficulty.** ★★★★

**Conceptual hint.** Check which implication needs closure under weakening.

**Strategy.** Keep the condition witnessing the intersection.
Only its membership proof needs to change.

**Solution.** A witness p in G that satisfies U fits the
recovered branch by the forward inclusion. Conversely any
witness to a hit belongs to G by the reverse inclusion.
In both directions p still satisfies U. Apply the equivalence
to every member of the sequence and use the given filter
laws. No density assumption was used. Density entered in the
existence argument of Chapter 2. This theorem concerns an
already given filter.
-/

theorem transport_hit (hg : IsFilter G) (h : UnboundedLength G)
    (U : Requirement) :
    (∃ p, G p ∧ U p) ↔ Hits (recover h) U := by
  constructor
  · rintro ⟨p, hp, hu⟩
    exact ⟨p, (recover_exact hg h p).mp hp, hu⟩
  · rintro ⟨p, hp, hu⟩
    exact ⟨p, (recover_exact hg h p).mpr hp, hu⟩

theorem transport_generic (hg : IsFilter G) (h : UnboundedLength G)
    (U : Nat → Requirement) :
    GenericFor G U ↔ ∀ n, Hits (recover h) (U n) := by
  constructor
  · exact fun g n => (transport_hit hg h (U n)).mp (g.2 n)
  · exact fun g => ⟨hg, fun n => (transport_hit hg h (U n)).mpr (g n)⟩

/-!
### 3.8  Reversing the convention in Mathlib

The argument for a generic filter can survive the loss of
coordinates. Let P be a preorder, a type with a reflexive and
transitive relation. A smaller condition is stronger. A set U
is dense below every starting point when for each p some
member q satisfies q ≤ p.

Mathlib supplies a construction for the reversed convention.
A cofinal set has a member above each point. The order dual
uses the same points with every comparison reversed. Thus a
dense set on P gives a cofinal set on the dual. For a point
in the dual take its underlying point in P, find a stronger
member and return that member in the dual. Conversely, an
upper witness in the dual is a lower witness in P. Only the
order changes. Membership remains unchanged.
-/

variable {P : Type} [Preorder P]

def DenseBelow (U : Set P) : Prop :=
  ∀ p : P, ∃ q ∈ U, q ≤ p

def asCofinal (U : Set P) (h : DenseBelow U) :
    Order.Cofinal (OrderDual P) where
  carrier := {x | OrderDual.ofDual x ∈ U}
  isCofinal := by
    intro x
    obtain ⟨q, hq, hl⟩ := h (OrderDual.ofDual x)
    exact ⟨OrderDual.toDual q, hq, hl⟩

theorem dual_dense (U : Set P) :
    DenseBelow U ↔
      IsCofinal {x : OrderDual P | OrderDual.ofDual x ∈ U} := by
  constructor
  · exact fun h => (asCofinal U h).isCofinal
  · intro h p
    obtain ⟨q, hq, hl⟩ := h (OrderDual.toDual p)
    exact ⟨OrderDual.ofDual q, hq, hl⟩

/-!
### 3.9  From ideals to filters

An order ideal is a nonempty lower set in which every pair
has a common upper bound belonging to the set. Take an ideal
I on the order dual. Declare p accepted when its dual belongs
to I. A member of I gives an accepted point after forgetting
the dual order. If q is accepted and q ≤ p, the dual of p is
below the dual of q. Downward closure of I accepts p. Finally,
an upper bound in I turns into a common stronger accepted point.

This is the filter convention from Section 2.9 with an
arbitrary preorder in place of extension. The projections
`lower` and `directed` supply the two closure arguments.
Reversing the order a second time in one of these arguments
would turn a common strengthening into a common weakening.
-/

def ForcingFilter (A : P → Prop) : Prop :=
  (∃ p, A p) ∧ (∀ p q, A q → q ≤ p → A p) ∧
  (∀ p q, A p → A q → ∃ r, A r ∧ r ≤ p ∧ r ≤ q)

def accepts (I : Order.Ideal (OrderDual P)) (p : P) : Prop :=
  OrderDual.toDual p ∈ I

theorem ideal_filter (I : Order.Ideal (OrderDual P)) :
    ForcingFilter (accepts I) := by
  obtain ⟨x, hx⟩ := I.nonempty
  refine ⟨⟨OrderDual.ofDual x, hx⟩, ?_, ?_⟩
  · intro p q hq h
    have le : OrderDual.toDual p ≤ OrderDual.toDual q := h
    exact I.lower le hq
  · intro p q hp hq
    obtain ⟨r, hr, rp, rq⟩ :=
      I.directed (OrderDual.toDual p) hp (OrderDual.toDual q) hq
    exact ⟨OrderDual.ofDual r, hr, rp, rq⟩

/-!
### 3.10  The Rasiowa–Sikorski lemma

**Theorem.** For any starting point p of a preorder and
a sequence of dense sets, there is a forcing filter containing
p and meeting every set on the list.

**Proof.** Convert the dense sets to cofinal subsets of the
dual. Use the countable cofinal ideal lemma of Mathlib. Its
two guarantees are that the ideal contains the starting
point and that for each index it contains a member of the
corresponding cofinal set. Apply it at the dual of p. Pull
the ideal back by Section 3.9 to obtain a filter containing p.
For each index take the guaranteed member and forget the dual
order. It belongs to the filter and to the original dense set.
This proves both conclusions. □

The imported lemma is the order theoretic form of the same
existence principle. This proof teaches how to transfer that
principle between conventions. Chapter 2 supplied a direct
construction for strings. Here the index is still a natural
number, but the conditions need no length function.
-/

theorem rasiowa_sikorski (p : P) (U : Nat → Set P)
    (hd : ∀ i, DenseBelow (U i)) :
    ∃ A, ForcingFilter A ∧ A p ∧ ∀ i, ∃ q, A q ∧ q ∈ U i := by
  let V := fun i => asCofinal (U i) (hd i)
  let a := OrderDual.toDual p
  let I := Order.idealOfCofinals a V
  refine ⟨accepts I, ideal_filter I,
    Order.mem_idealOfCofinals a V, ?_⟩
  intro i
  obtain ⟨q, hq, hI⟩ :=
    Order.cofinal_meets_idealOfCofinals a V i
  exact ⟨OrderDual.ofDual q, hI, hq⟩

/-!
## 4. External enumerations

### 4.1  Who gets to write the list?

Suppose a library contains subsets of a preorder P. Some are
dense, some are empty and some appear in several editions.
An observer can list its holdings. Must the library contain
that list? Keep this question open until Section 4.11.

Call a filter *generic for the family* when it meets each
dense member of the family. To meet a set means to contain a
point of that set. We test density in P. For now a family is
simply a set of subsets of P. We make no assumption that this
family is a model of set theory.

Here is a first check on the definition. Enlarging the family
can only make genericity harder. Suppose that every member of
the smaller family also belongs to the larger one. Retain the
same filter. For each dense member of the smaller family,
pass its membership across the inclusion and use its original
density proof to obtain the required meeting point.
-/

def Meets (A : P → Prop) (U : Set P) : Prop :=
  ∃ q, A q ∧ q ∈ U

def RelativeGeneric (A : P → Prop) (S : Set (Set P)) : Prop :=
  ForcingFilter A ∧ ∀ U ∈ S, DenseBelow U → Meets A U

theorem shrink_family {A : P → Prop} {S T : Set (Set P)}
    (h : RelativeGeneric A T) (sub : S ⊆ T) :
    RelativeGeneric A S :=
  ⟨h.1, fun U hU hd => h.2 U (sub hU) hd⟩

/-!
### 4.2  What a blank entry requests

An external list assigns each natural number either a set
or a blank. Blanks let us describe an empty collection without
choosing a first element. Two properties matter. Coverage says
that every desired set occurs somewhere. Accuracy says that
each occupied slot represents a desired set.

We want every slot to give a dense request. Keep a dense
entry as it stands. Replace a blank or a nondense entry by
the whole preorder. Implement the latter instruction by an
implication. For every set recorded in this slot, membership
is required if the set is dense. At a blank slot no such
set exists. At an occupied slot equality of the two option
values identifies the set uniquely. These observations give
the two evaluation rules below.
-/

def Covers (L : Nat → Option (Set P)) (S : Set (Set P)) : Prop :=
  ∀ U ∈ S, ∃ n, L n = some U

def Accurate (L : Nat → Option (Set P)) (S : Set (Set P)) : Prop :=
  ∀ n U, L n = some U → U ∈ S

def screen (e : Option (Set P)) : Set P :=
  {p | ∀ U, e = some U → DenseBelow U → p ∈ U}

theorem screen_blank (p : P) : p ∈ screen none := by
  intro U he
  cases he

theorem screen_entry (p : P) (U : Set P) :
    p ∈ screen (some U) ↔ (DenseBelow U → p ∈ U) := by
  constructor
  · exact fun h => h U rfl
  · intro h V he
    cases he
    exact h

/-!
### 4.3  Screening preserves the construction

**Lemma.** Each screened slot is dense, even when the
unfiltered catalogue contains an impossible request.

**Proof.** Fix a starting point p. At a blank, retain p.
At an occupied slot with entry U, distinguish two cases.
If U is dense, take a member q below p. Whenever asked for
membership of q in U, give the membership already obtained.
If U is not dense, keep p. The premise that would require
membership now contradicts the case assumption. Reflexivity
validates each step where we kept p. □

The case distinction is classical. One need not be able to
decide density by a terminating algorithm in order to prove
existence. The operation of screening itself does not inspect
a decision procedure for density.
-/

theorem screen_dense (e : Option (Set P)) :
    DenseBelow (screen e) := by
  intro p
  cases e with
  | none => exact ⟨p, screen_blank p, le_rfl⟩
  | some U =>
    by_cases h : DenseBelow U
    · obtain ⟨q, hq, hle⟩ := h p
      exact ⟨q, (screen_entry q U).2 (fun _ => hq), hle⟩
    · exact ⟨p, (screen_entry p U).2
        (fun hd => False.elim (h hd)), le_rfl⟩

/-!
### 4.4  From a covering list to the family

**Theorem.** If an external list covers a family S, every
starting condition p belongs to a filter generic for S.

**Proof.** First suppose A is a filter meeting all screened
slots. Let U be a dense member of S. Coverage chooses a slot
listing U. Take the witness q of a meeting at that slot.
After rewriting the slot as an occupied entry, apply the
first direction of the evaluation rule to the given proof
of density. Thus q belongs both to A and to U.

For existence use Section 3.10 with the sequence of screened
slots. Section 4.3 proves its density hypothesis. Keep the
starting condition supplied by that theorem and apply the
preceding argument to its meeting witnesses. □

We did not use accuracy. A list containing extra sets may
impose extra work, but the conclusion asks only about S.
-/

theorem from_slots {A : P → Prop} {L : Nat → Option (Set P)}
    {S : Set (Set P)} (ha : ForcingFilter A) (hc : Covers L S)
    (hh : ∀ n, Meets A (screen (L n))) : RelativeGeneric A S := by
  refine ⟨ha, ?_⟩
  intro U hU hd
  obtain ⟨n, hn⟩ := hc U hU
  obtain ⟨q, hq, he⟩ := hh n
  rw [hn] at he
  exact ⟨q, hq, (screen_entry q U).1 he hd⟩

theorem generic_from_cover (p : P) {L : Nat → Option (Set P)}
    {S : Set (Set P)} (hc : Covers L S) :
    ∃ A, RelativeGeneric A S ∧ A p := by
  obtain ⟨A, ha, hp, hh⟩ := rasiowa_sikorski p
    (fun n => screen (L n)) (fun n => screen_dense (L n))
  exact ⟨A, from_slots ha hc hh, hp⟩

/-!
### 4.5  Exercise. When does the converse hold?

**Problem.** Prove that a filter generic for S meets all
screened slots of every accurate list for S. Where does
nonemptiness enter?

**Difficulty.** ★★★

**Conceptual hint.** At a blank slot there is no entry from
which to extract a point.

**Strategy.** Pick one member of the filter before inspecting
the slot. Keep it in both cases where screening is vacuous.

**Solution.** Take a member p by nonemptiness. It works for a
blank by Section 4.2. If the slot contains a dense set U,
accuracy gives membership in S and genericity gives a meeting
point q. Its membership in U suffices for the implication
defining the screened slot. If U fails density, that implication
holds at p by contradiction. Coverage was never needed. Together
with Section 4.4 this gives both directions for an accurate
covering list and a fixed filter.
-/

theorem to_slots {A : P → Prop} {L : Nat → Option (Set P)}
    {S : Set (Set P)} (hg : RelativeGeneric A S)
    (ha : Accurate L S) (n : Nat) : Meets A (screen (L n)) := by
  obtain ⟨p, hp⟩ := hg.1.1
  cases he : L n with
  | none => exact ⟨p, hp, screen_blank p⟩
  | some U =>
    by_cases hd : DenseBelow U
    · obtain ⟨q, hq, hu⟩ := hg.2 U (ha n U he) hd
      exact ⟨q, hq, (screen_entry q U).2 (fun _ => hu)⟩
    · exact ⟨p, hp, (screen_entry p U).2
        (fun h => False.elim (hd h))⟩

/-!
### 4.6  Empty and repeated entries

Two extreme lists test the quantifiers. Put a blank in every
slot. This covers the empty family because there can be no
membership witness to check. Section 4.4 therefore gives a
filter through p even with no requirements. Nothing in that
argument asks for a point of the empty set.

Now put the same U in every slot. A meeting of the screened
entry at zero works at every index since the entries agree.
Conversely all meetings include the one at zero. The test
still works if U is empty. Indeed, given a starting point p,
a claim that the empty set is dense would give a member of
the empty set below p. Thus in this last case screening accepts
p, even though no filter meets the original entry.
-/

theorem empty_family (p : P) :
    ∃ A, RelativeGeneric A (∅ : Set (Set P)) ∧ A p := by
  apply generic_from_cover p (L := fun _ => none)
  intro U hu
  cases hu

theorem repeat_entry (A : P → Prop) (U : Set P) :
    (∀ _ : Nat, Meets A (screen (some U))) ↔
      Meets A (screen (some U)) :=
  ⟨fun h => h 0, fun h _ => h⟩

theorem empty_entry (p : P) (A : P → Prop) :
    p ∈ screen (some (∅ : Set P)) ∧ ¬ Meets A ∅ := by
  constructor
  · apply (screen_entry p ∅).2
    intro hd
    obtain ⟨q, hq, _⟩ := hd p
    exact False.elim hq
  · rintro ⟨q, _, hq⟩
    exact hq

/-!
### 4.7  Countable codes need no first element

A code type I is *encodable* when we have a natural number
for each code and a partial decoder that recovers each code
at its own number. This is the data carried by the Mathlib
class Encodable. The decoder may be undefined at other numbers.

Given an interpretation V of codes as sets, form the family
of all values of V. Decode each number and, on success, apply
V to the decoded code. To see coverage, write a member as V i
and use the number assigned to i. The decoder law gives that
exact entry. For accuracy inspect the decoded value. Failure
cannot yield an occupied slot. Success supplies the desired
code directly. These two proofs work even if distinct codes
have the same interpretation.
-/

variable {I : Type}

def holdings (V : I → Set P) : Set (Set P) :=
  {U | ∃ i, V i = U}

def roster [Encodable I] (V : I → Set P) (n : Nat) :
    Option (Set P) :=
  (Encodable.decode n : Option I).map V

theorem roster_exact {X : Type} [Encodable I] (V : I → Set X) :
    Covers (roster V) (holdings V) ∧
    Accurate (roster V) (holdings V) := by
  constructor
  · rintro U ⟨i, rfl⟩
    refine ⟨Encodable.encode i, ?_⟩
    simp only [roster, Encodable.encodek, Option.map_some]
  · intro n U hn
    unfold roster at hn
    cases h : (Encodable.decode n : Option I) with
    | none => rw [h] at hn; cases hn
    | some i =>
      rw [h] at hn
      exact ⟨i, Option.some.inj hn⟩

/-!
### 4.8  Genericity over interpreted codes

**Corollary.** For an encodable collection of codes and any
interpretation V of them as subsets of P, a filter through a
given p can meet every dense interpreted set.

**Proof.** Use the covering half of Section 4.7 and the
existence theorem of Section 4.4. For a particular code i,
the code itself witnesses that V i belongs to the holdings.
Apply relative genericity there. The result gives one filter
before any code or proof of density is provided. □

There is a useful second route when all entries are dense.
Apply the ideal construction of Section 3.10 directly with
index type I. Convert each entry to a cofinal set on the dual.
The starting point lies in the resulting ideal. For each i
take the point at which the ideal meets the corresponding
cofinal set and forget the dual order. This route makes no
demands on a decoder outside the ideal construction.
-/

theorem generic_for_codes [Encodable I] (V : I → Set P) (p : P) :
    ∃ A, ForcingFilter A ∧ A p ∧
      ∀ i, DenseBelow (V i) → Meets A (V i) := by
  obtain ⟨A, hg, hp⟩ :=
    generic_from_cover p (roster_exact V).1
  exact ⟨A, hg.1, hp, fun i => hg.2 (V i) ⟨i, rfl⟩⟩

theorem direct_for_codes [Encodable I] (V : I → Set P) (p : P)
    (hd : ∀ i, DenseBelow (V i)) :
    ∃ A, ForcingFilter A ∧ A p ∧ ∀ i, Meets A (V i) := by
  let W := fun i => asCofinal (V i) (hd i)
  let a := OrderDual.toDual p
  let J := Order.idealOfCofinals a W
  refine ⟨accepts J, ideal_filter J,
    Order.mem_idealOfCofinals a W, ?_⟩
  intro i
  obtain ⟨q, hq, hj⟩ := Order.cofinal_meets_idealOfCofinals a W i
  exact ⟨OrderDual.ofDual q, hj, hq⟩

/-!
### 4.9  Exercise. The cost of an extra entry

**Problem.** Find a covering list for the empty family and a
filter generic for that family that misses a screened slot.

**Difficulty.** ★★★★

**Conceptual hint.** In the reverse order on natural numbers
a larger number gives a stronger condition.

**Strategy.** Keep only zero. Request a positive number at
every slot. Use the successor of any given number for density.

**Solution.** In the reversed order a weakening of zero has
underlying value at most zero and hence equals zero. Any two
accepted points have zero as a common strengthening. The
filter is generic for the empty family by vacuity. Positivity
is dense by the successor construction. A list repeating that
request covers the empty family, yet a meeting at zero would
give an accepted positive number. This contradicts the
definition of the filter. Thus coverage cannot replace the
accuracy hypothesis in Section 4.5.
-/

def atZero (q : OrderDual Nat) : Prop := OrderDual.ofDual q = 0

def positive : Set (OrderDual Nat) :=
  {q | 0 < OrderDual.ofDual q}

theorem positive_dense : DenseBelow positive := by
  intro p
  let n := OrderDual.ofDual p
  exact ⟨OrderDual.toDual (n + 1), Nat.succ_pos n,
    Nat.le_succ n⟩

theorem zero_generic :
    RelativeGeneric atZero (∅ : Set (Set (OrderDual Nat))) := by
  refine ⟨⟨⟨OrderDual.toDual 0, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro p q hq h
    change OrderDual.ofDual p ≤ OrderDual.ofDual q at h
    exact Nat.eq_zero_of_le_zero (h.trans (le_of_eq hq))
  · intro p q hp hq
    refine ⟨p, hp, le_rfl, ?_⟩
    exact le_of_eq (OrderDual.ofDual.injective (hp.trans hq.symm))
  · intro U hu
    cases hu

/-!
### 4.10  A witness against the converse

Finish the exercise by keeping the offending list in view.
Every one of its slots records the positive numbers. Coverage
of the empty family holds because that family has no member.
Accuracy would place the positive numbers in the empty family
by inspecting slot zero. Finally, a screened hit at slot zero
would give a positive number whose underlying value equals
zero. Replacing that number by zero would yield the strict
inequality of zero with itself.

The distinction matters when enumerating a collection from
outside. A larger collection can suffice to construct some
generic filter. It may impose tests that an independently
given generic filter for the smaller collection fails.
-/

def extra (_ : Nat) : Option (Set (OrderDual Nat)) := some positive

theorem extra_slot :
    Covers extra ∅ ∧ ¬ Accurate extra ∅ ∧
      ¬ Meets atZero (screen (extra 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hu
    cases hu
  · intro h
    exact h 0 positive rfl
  · rintro ⟨q, hq, hs⟩
    have hpos : 0 < OrderDual.ofDual q :=
      (screen_entry q positive).1 hs positive_dense
    unfold atZero at hq
    rw [hq] at hpos
    exact (Nat.lt_irrefl 0) hpos

/-!
### 4.11  A diagonal test for internal lists

Return to the opening question. Let B be a collection of
binary branches. A sequence lists B exactly if its entries
belong to B and every member occurs. Its diagonal complement
changes the nth bit of the nth entry. For any proposed index
n, equality of the complement with entry n would imply that
a bit equals its negation by evaluation at n. Hence the
complement never occurs.

Suppose B is closed under the diagonal operation for a
specified class of sequences. An exact list in that class
would put its diagonal complement in B by closure. Surjectivity
would put it back on the list, which we just ruled out.
The closure assumption here is restricted to that class. It
does not apply to an arbitrary list made by an observer.
-/

def ListsExactly (L : Nat → Branch) (B : Set Branch) : Prop :=
  (∀ n, L n ∈ B) ∧ ∀ x ∈ B, ∃ n, L n = x

def diagonal (L : Nat → Branch) : Branch := fun n => !(L n n)

theorem diagonal_fresh (L : Nat → Branch) (n : Nat) :
    diagonal L ≠ L n := by
  intro h
  exact (Bool.not_eq_self _).mp (congrFun h n)

theorem no_closed_listing {B : Set Branch}
    {C : Set (Nat → Branch)}
    (closed : ∀ L ∈ C, (∀ n, L n ∈ B) → diagonal L ∈ B)
    {L : Nat → Branch} (hl : L ∈ C) (he : ListsExactly L B) :
    False := by
  obtain ⟨n, hn⟩ := he.2 _ (closed L hl he.1)
  exact diagonal_fresh L n hn.symm

/-!
### 4.12  Exercise. A collection with an outside list

**Problem.** Give a nonempty collection B of branches and a
nonempty class C of sequences satisfying the closure property
of Section 4.11. Exhibit an exact list of B outside C.

**Difficulty.** ★★★

**Conceptual hint.** Make the complement of the diagonal
of your first constant sequence the second branch.

**Strategy.** Use the two constant branches. Allow as internal
sequences only the constant sequences of these branches.

**Solution.** A constant sequence of copies of the branch
with bit b has diagonal complement the constant branch with
bit opposite to b. Thus closure holds. An outside list places
the false branch at zero and the true branch at each successor.
Both positions witness coverage, and every entry is constant.
Section 4.11 now excludes the list from C. This is an example
about two collections. It makes no claim that either is a
model of set theory.
-/

def constants : Set Branch := {x | ∃ b : Bool, x = fun _ => b}

def internalLists : Set (Nat → Branch) :=
  {L | ∃ b : Bool, L = fun _ _ => b}

def outsideList (n : Nat) : Branch := fun _ => decide (n ≠ 0)

theorem constant_closure :
    ∀ L ∈ internalLists, (∀ n, L n ∈ constants) →
      diagonal L ∈ constants := by
  rintro L ⟨b, rfl⟩ _
  exact ⟨!b, rfl⟩

theorem outside_exact : ListsExactly outsideList constants := by
  constructor
  · exact fun n => ⟨decide (n ≠ 0), rfl⟩
  · rintro x ⟨b, rfl⟩
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem outside_only :
    constants.Nonempty ∧ internalLists.Nonempty ∧
    outsideList ∉ internalLists :=
  ⟨⟨_, false, rfl⟩, ⟨_, false, rfl⟩,
    fun h => no_closed_listing constant_closure h outside_exact⟩

/-!
### 4.13  A generic branch escapes the old collection

A branch is generic for a collection of string requirements
when it hits every dense member. Suppose R contains the
avoidance request for each branch of B. If x belongs to B,
the request excluding x belongs to R. It is dense by Section
2.7. A generic x would have a prefix both fitting and excluding
x. Thus any generic branch lies outside B.

Existence needs a separate hypothesis. Given an external
sequence of dense requests covering R, use Section 2.6 to
obtain a branch through any prescribed condition. For each
member of R, choose its occurrence and use the hit there.
Apply the preceding exclusion argument. The external sequence
never had to be an element of the collection under discussion.

We have isolated the hypotheses needed from a future model.
Interpreting its sets, justifying density in the intended
order and proving closure under the relevant definitions are
still mathematical obligations.
-/

def BranchGeneric (x : Branch) (R : Set Requirement) : Prop :=
  ∀ U ∈ R, Dense U → Hits x U

theorem fresh_over {x : Branch} {R : Set Requirement}
    {B : Set Branch} (h : BranchGeneric x R)
    (avoid : ∀ y ∈ B, Avoid y ∈ R) : x ∉ B := by
  intro hx
  obtain ⟨p, hp, hn⟩ := h (Avoid x) (avoid x hx) (avoid_dense x)
  exact hn hp

theorem generic_outside (p : Condition) {R : Set Requirement}
    {B : Set Branch} (U : Nat → Requirement)
    (hd : ∀ n, Dense (U n)) (hc : ∀ V ∈ R, ∃ n, U n = V)
    (avoid : ∀ y ∈ B, Avoid y ∈ R) :
    ∃ x, Fits x p ∧ BranchGeneric x R ∧ x ∉ B := by
  obtain ⟨x, hp, hh⟩ := meet_countably hd p
  have hg : BranchGeneric x R := by
    intro V hv _
    obtain ⟨n, hn⟩ := hc V hv
    rw [← hn]
    exact hh n
  exact ⟨x, hp, hg, fresh_over hg avoid⟩

/-!
## 5. Local density and dense embeddings

### 5.1  A promise made below one condition

A condition p may already decide the first bit of a new branch.
What use is a requirement that can only be met by changing that
bit? We need a test that pays attention to our starting point.
Throughout this chapter a smaller condition carries more information,
as in Section 3.8. The cone below p consists of all q with q ≤ p.

A set U is *dense below p* if every q in that cone has a stronger
member of U. The witness need not be unique. Two conditions
are *compatible* if they have a common strengthening. The local
hypothesis says nothing about a condition incompatible with p.

**Lemma 5.1.** A globally dense set is dense below every p.
Local density persists when the starting point is strengthened.

**Proof.** In the first claim apply global density at q.
For the second, if r is below q and q is below p, transitivity
puts r below p. The witness supplied there already extends r.
Lean discards one unused cone hypothesis in the first argument
and composes two order proofs in the second. □
-/

def LocalDense (p : P) (U : Set P) : Prop :=
  ∀ q, q ≤ p → ∃ r ∈ U, r ≤ q

def Joint (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

theorem global_local {U : Set P} (d : DenseBelow U) (p : P) :
    LocalDense p U := fun q _ => d q

theorem local_strengthen_base {U : Set P} {p q : P}
    (d : LocalDense p U) (h : q ≤ p) : LocalDense q U :=
  fun _ hr => d _ (le_trans hr h)

/-!
### 5.2  Making a local requirement global

Simply adjoining every point outside the cone is dangerous.
A point outside it may still be compatible with p. A filter
through p could use that point to satisfy the enlarged request
and give no witness in U. Instead adjoin only points
incompatible with p. Write this enlarged set as the escape set.

**Lemma 5.2.** The escape set is dense everywhere if and only
if U is dense below p.

**Proof.** Given any q compatible with p, choose a common
strengthening t. Apply local density at t and follow the
order back to q. If q is incompatible with p, q itself meets
the enlarged request. Conversely start at q below p and use
global density of the escape set. A witness r below q lies
below p, so r witnesses its own compatibility with p. It must
belong to U. The case split uses classical logic, while the
reverse implication only uses the witness. □
-/

def EscapeSet (p : P) (U : Set P) : Set P :=
  {q | q ∈ U ∨ ¬ Joint q p}

theorem escape_test (p : P) (U : Set P) :
    DenseBelow (EscapeSet p U) ↔ LocalDense p U := by
  constructor
  · intro d q hq
    obtain ⟨r, hr, h⟩ := d q
    exact ⟨r, Or.resolve_right hr
      (fun bad => bad ⟨r, le_rfl, le_trans h hq⟩), h⟩
  · intro d q
    by_cases h : Joint q p
    · obtain ⟨t, hq, hp⟩ := h
      obtain ⟨r, hr, ht⟩ := d t hp
      exact ⟨r, Or.inl hr, le_trans ht hq⟩
    · exact ⟨q, Or.inr h, le_rfl⟩

/-!
### 5.3  Why a filter cannot escape

A filter need only contain some member of a requested set.
It need not contain the particular witness we used when proving
density. We must therefore exclude every unwanted witness.

**Lemma 5.3.** If a filter A contains p, then A meets the
escape set exactly when A meets U.

**Proof.** Let q in A meet the enlarged request. Directedness
gives an r in A below both q and p. Forget membership of r.
What remains proves compatibility, eliminating the extra
alternative. Thus the same q meets U. The reverse implication
uses the inclusion of U in its enlargement. □

The definition of a hit in Section 4.1 uses a predicate for A and
membership notation for U. Their types differ in the source,
but a witness to the hit carries both pieces of evidence.
-/

theorem filter_joint {A : P → Prop} (ha : ForcingFilter A)
    {p q : P} (hp : A p) (hq : A q) : Joint p q := by
  obtain ⟨r, _, rp, rq⟩ := ha.2.2 p q hp hq
  exact ⟨r, rp, rq⟩

theorem no_escape {A : P → Prop} (ha : ForcingFilter A)
    {p : P} (hp : A p) (U : Set P) :
    Meets A (EscapeSet p U) ↔ Meets A U := by
  constructor
  · rintro ⟨q, hq, h | h⟩
    · exact ⟨q, hq, h⟩
    · exact False.elim (h (filter_joint ha hq hp))
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, Or.inl h⟩

/-!
### 5.4  Local Rasiowa–Sikorski

**Theorem 5.4.** For a sequence of sets dense below p there
is a single forcing filter through p meeting every set.

**Proof.** Replace each set by its escape set. Lemma 5.2
gives a sequence of globally dense sets in the same preorder.
Apply Section 3.10 with the original starting point p.
For each index use Lemma 5.3 on the resulting filter. This
gives the original requirements simultaneously. □

Observe the order of the quantifiers. We construct one filter
before asking for the index. The earlier theorem takes a
sequence enumerated in the universe where we perform the
construction. An assertion about a model's internal cardinals
cannot replace that enumeration. Later we will need to specify
the universe from which a list of dense sets is obtained.
-/

theorem local_rasiowa (p : P) (U : Nat → Set P)
    (hd : ∀ n, LocalDense p (U n)) :
    ∃ A, ForcingFilter A ∧ A p ∧ ∀ n, Meets A (U n) := by
  obtain ⟨A, ha, hp, hall⟩ :=
    rasiowa_sikorski p (fun n => EscapeSet p (U n))
      (fun n => (escape_test p (U n)).mpr (hd n))
  exact ⟨A, ha, hp, fun n =>
    (no_escape ha hp (U n)).mp (hall n)⟩

/-!
### 5.5  Exercise. Outside is too large

**Problem.** On the natural numbers in their usual order,
take p equal to one, and U containing only zero. Find a
forcing filter through p that meets the complement of the cone
but misses U. Verify that U is even globally dense.

**Difficulty.** ★★★

**Conceptual hint.** Closure under weakening goes toward
larger numbers.

**Strategy.** Try all numbers at least one. Find the same
common strengthening for every pair in this family.

**Solution.** Zero is below every natural number. The family
of positive numbers contains one, is closed upward and admits
one as a common strengthening. It contains two, which is outside
the cone, but omits zero. Two is compatible with one, since one
itself is below both. Adjoining the whole complement would let
the filter pass the test for the wrong reason. □
-/

def PositiveCone (n : Nat) : Prop := 1 ≤ n

theorem outside_fails :
    DenseBelow ({0} : Set Nat) ∧ ForcingFilter PositiveCone ∧
    PositiveCone 1 ∧ Meets PositiveCone {n | ¬ n ≤ 1} ∧
    ¬ Meets PositiveCone {0} ∧ Joint (2 : Nat) 1 := by
  have hf : ForcingFilter PositiveCone :=
    ⟨⟨1, le_rfl⟩, fun _ _ h e => le_trans h e,
      fun _ _ h k => ⟨1, le_rfl, h, k⟩⟩
  refine ⟨fun n => ⟨0, rfl, Nat.zero_le n⟩, hf, le_rfl,
    ⟨2, show 1 ≤ 2 by decide, show ¬ 2 ≤ 1 by decide⟩, ?_,
    ⟨1, by decide, le_rfl⟩⟩
  rintro ⟨n, hn, h⟩
  have he : n = 0 := h
  exact Nat.not_succ_le_zero 0 (he ▸ hn : 1 ≤ 0)

/-!
### 5.6  Predensity

For many arguments a refinement of a member of U suffices.
Call the set of all such refinements its *downward closure*.
A family is *predense below p* if every condition below p
is compatible with at least one member of the family.

**Proposition 5.6.** A family is predense below p exactly when
its downward closure is dense below p.

**Proof.** For each q below p choose a member u of the family
compatible with q. A common strengthening r belongs to the
downward closure and lies below q. Conversely a point r of the
downward closure below q comes with some u above it in U.
Use r as the joint witness for q and u. Only the order of
the witnesses changes. □
-/

def Refinements (U : Set P) : Set P :=
  {r | ∃ u ∈ U, r ≤ u}

def PredenseAt (p : P) (U : Set P) : Prop :=
  ∀ q, q ≤ p → ∃ u ∈ U, Joint q u

theorem predense_test (p : P) (U : Set P) :
    PredenseAt p U ↔ LocalDense p (Refinements U) := by
  constructor
  · intro h q hq
    obtain ⟨u, hu, r, hr, e⟩ := h q hq
    exact ⟨r, ⟨u, hu, e⟩, hr⟩
  · intro h q hq
    obtain ⟨r, ⟨u, hu, e⟩, hr⟩ := h q hq
    exact ⟨u, hu, r, hr, e⟩

/-!
### 5.7  Countably many predense families

**Theorem 5.7.** A countable sequence of predense families
below p can be met by a single filter containing p.

**Proof.** Apply Proposition 5.6 to each family and invoke
Theorem 5.4 on the downward closures. For a given index the
filter contains a condition r below a member u of that family.
Closure under weakening puts u itself into the filter. The
converse observation is useful too. Every member of a family
belongs to its downward closure by reflexivity. Hence meeting
either version of a requirement is equivalent for filters. □

Directedness prevented escape in Section 5.3. Closure under
weakening now allows us to move back from r to u. Inspecting
the two Lean proofs explains why the definition of a filter
needs both clauses.
-/

theorem meets_refinements {A : P → Prop} (ha : ForcingFilter A)
    (U : Set P) : Meets A (Refinements U) ↔ Meets A U := by
  constructor
  · rintro ⟨r, hr, u, hu, e⟩
    exact ⟨u, ha.2.1 u r hr e, hu⟩
  · rintro ⟨u, hu, e⟩
    exact ⟨u, hu, u, e, le_rfl⟩

theorem predense_filter (p : P) (U : Nat → Set P)
    (hd : ∀ n, PredenseAt p (U n)) :
    ∃ A, ForcingFilter A ∧ A p ∧ ∀ n, Meets A (U n) := by
  obtain ⟨A, ha, hp, h⟩ :=
    local_rasiowa p (fun n => Refinements (U n))
      (fun n => (predense_test p (U n)).mp (hd n))
  exact ⟨A, ha, hp, fun n =>
    (meets_refinements ha (U n)).mp (h n)⟩

/-!
### 5.8  Exercise. The difference between the two tests

**Problem.** On the natural numbers with smaller conditions
stronger, exhibit a set predense below one but not dense
below one. Show that every dense family below any p is
predense below p.

**Difficulty.** ★★

**Conceptual hint.** A condition can be compatible with a
strictly weaker condition.

**Strategy.** Consider the singleton containing one. To
refute density use zero as the condition to strengthen.

**Solution.** Every q below one is compatible with one,
witnessed by q. But no member of the singleton lies below
zero. For the general assertion let r in the dense family
strengthen q. The point r lies below q and below itself,
so it witnesses compatibility. Thus the implication holds
and its converse fails even in a linear order. □
-/

theorem dense_predense {p : P} {U : Set P}
    (h : LocalDense p U) : PredenseAt p U := by
  intro q hq
  obtain ⟨r, hr, e⟩ := h q hq
  exact ⟨r, hr, r, e, le_rfl⟩

theorem predense_only :
    PredenseAt (1 : Nat) {1} ∧ ¬ LocalDense (1 : Nat) {1} := by
  refine ⟨fun q hq => ⟨1, rfl, q, le_rfl, hq⟩, ?_⟩
  intro h
  obtain ⟨r, hr, hle⟩ := h 0 (Nat.zero_le _)
  have he : r = 1 := hr
  exact Nat.not_succ_le_zero 0 (he ▸ hle : 1 ≤ 0)

/-!
### 5.9  Changing the presentation

Can a choice of simpler conditions leave every dense test
available? Let j map a preorder Q into P. We require that
j preserve and reflect the order and that every p in P have
an image point below it. Call such a map a *dense embedding*
in the preorder sense. In a partial order, reflection would
also let us recover equality from equality of images.

For a family A in Q define its lift to P by taking all the
weakenings of images of members of A. The image alone might
omit a weaker point. This extra closure is essential.

**Lemma 5.9.** Pulling the lift back to Q recovers any
forcing filter A.

**Proof.** If the image of q lies in the lift, there is some
r in A with j r below j q. Reflection gives r below q.
Weakening puts q into A. Conversely q itself provides the
needed witness to membership of its image. Density of the
image plays no role in this identity. □
-/

variable {Q : Type} [Preorder Q]

def DenseMap (j : Q → P) : Prop :=
  (∀ a b, j a ≤ j b ↔ a ≤ b) ∧ ∀ p, ∃ a, j a ≤ p

def LiftFamily (j : Q → P) (A : Q → Prop) (p : P) : Prop :=
  ∃ q, A q ∧ j q ≤ p

theorem recover_source {j : Q → P} (hj : DenseMap j)
    {A : Q → Prop} (ha : ForcingFilter A) (q : Q) :
    LiftFamily j A (j q) ↔ A q := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact ha.2.1 q r hr ((hj.1 r q).mp h)
  · exact fun h => ⟨q, h, le_rfl⟩

/-!
### 5.10  Directedness survives lifting

**Proposition 5.10.** The lift of a forcing filter is a
forcing filter.

**Proof.** Map any member of A and use reflexivity. This
proves nonemptiness. For weakening, retain the witness and
compose inequalities. To handle directedness, choose witnesses
a and b in A for p and q. Take a common strengthening c in A.
Order preservation puts j c below both images and therefore
below p and q. It belongs to the lift by reflexivity. □

The proof isolates the exact use of each map property.
Only preservation is used here. If we replaced the condition
on the map by order preservation alone, this argument would
survive but the recovery argument could fail.
-/

theorem lift_filter {j : Q → P} (hj : DenseMap j)
    {A : Q → Prop} (ha : ForcingFilter A) :
    ForcingFilter (LiftFamily j A) := by
  obtain ⟨a, h⟩ := ha.1
  refine ⟨⟨j a, a, h, le_rfl⟩, ?_, ?_⟩
  · rintro p q ⟨b, hb, e⟩ hqp
    exact ⟨b, hb, le_trans e hqp⟩
  · rintro p q ⟨b, hb, eb⟩ ⟨d, hd, ed⟩
    obtain ⟨c, hc, cb, cd⟩ := ha.2.2 b d hb hd
    exact ⟨j c, ⟨c, hc, le_rfl⟩,
      le_trans ((hj.1 c b).mpr cb) eb,
      le_trans ((hj.1 c d).mpr cd) ed⟩

/-!
### 5.11  Moving a dense test

A direct inverse image of a dense set may miss every point
of Q. Instead ask for an image that refines some member
of the target set. Call this translated test the pull test.

**Lemma 5.11.** If U is dense in P, its pull test is dense
in Q. A family meets the pull test exactly when its lift
meets U.

**Proof.** Given a in Q, strengthen j a to a member p of U.
Use image density to choose b with j b below p. Reflection
shows that b is below a. This proves density. A hit on the
pull test gives a member b of the source family and a member
p of U with j b below p. Interchange these two witnesses to
obtain a hit by the lift. The interchange is reversible and
requires no filter properties. □
-/

def PullTest (j : Q → P) (U : Set P) : Set Q :=
  {b | ∃ p ∈ U, j b ≤ p}

theorem pull_dense {j : Q → P} (hj : DenseMap j)
    {U : Set P} (hu : DenseBelow U) :
    DenseBelow (PullTest j U) := by
  intro a
  obtain ⟨p, hp, e⟩ := hu (j a)
  obtain ⟨b, h⟩ := hj.2 p
  exact ⟨b, ⟨p, hp, h⟩, (hj.1 b a).mp (le_trans h e)⟩

omit [Preorder Q] in
theorem pull_hit (j : Q → P) (A : Q → Prop) (U : Set P) :
    Meets A (PullTest j U) ↔ Meets (LiftFamily j A) U := by
  constructor
  · rintro ⟨b, hb, p, hp, e⟩
    exact ⟨p, ⟨b, hb, e⟩, hp⟩
  · rintro ⟨p, ⟨b, hb, e⟩, hp⟩
    exact ⟨b, hb, p, hp, e⟩

/-!
### 5.12  One filter for all the translated tests

**Theorem 5.12.** Fix a dense embedding j from Q into P,
a starting condition p in P and a sequence of dense sets in P.
There exists a filter on Q whose lift contains p and meets
every listed set. The lift is itself a filter.

**Proof.** Start by choosing a with j a below p. Translate
the sequence by Lemma 5.11 and apply Section 3.10 in Q at a.
Call the resulting filter A. Its lift contains p by the
initial choice. Proposition 5.10 gives the filter laws and
the hit equivalence in Lemma 5.11 applies at every index. □

The witnesses for different requirements can be unrelated.
The same source filter supplies all of them. The proof uses
the dense embedding to choose an initial point and to make
each translated request dense, two logically separate steps.
-/

theorem lift_through {j : Q → P} (hj : DenseMap j)
    (p : P) (U : Nat → Set P) (hd : ∀ n, DenseBelow (U n)) :
    ∃ A, ForcingFilter A ∧ ForcingFilter (LiftFamily j A) ∧
      LiftFamily j A p ∧ ∀ n, Meets (LiftFamily j A) (U n) := by
  obtain ⟨a, e⟩ := hj.2 p
  obtain ⟨A, ha, h, hm⟩ := rasiowa_sikorski a
    (fun n => PullTest j (U n)) (fun n => pull_dense hj (hd n))
  exact ⟨A, ha, lift_filter hj ha, ⟨a, h, e⟩,
    fun n => (pull_hit j A (U n)).mp (hm n)⟩

/-!
### 5.13  Exercise. Failure of the direct inverse image

**Problem.** Order the natural numbers in reverse. Embed
them by doubling. Prove that the image is dense and that
the odd numbers are dense, but that the direct inverse image
of the odd numbers is empty.

**Difficulty.** ★★★

**Conceptual hint.** Density in the reversed order asks for
an arbitrarily large witness in the usual arithmetic order.

**Strategy.** Starting at n, try the witnesses 2n and 2n+1.
For the direct inverse image compare parity.

**Solution.** Doubling preserves and reflects ordinary order,
hence also its reverse. Both proposed witnesses are at least
n. The first is even and belongs to the image. The second is
odd. Equality of an even and an odd natural number is
impossible. The pull test from Section 5.11 still works.
For example each positive even number refines the preceding
odd number in this order. □
-/

def twiceDual (n : OrderDual Nat) : OrderDual Nat :=
  OrderDual.toDual (2 * OrderDual.ofDual n)

def oddDual : Set (OrderDual Nat) :=
  {n | ∃ k : Nat, OrderDual.ofDual n = 2*k + 1}

theorem doubling_dense : DenseMap twiceDual := by
  constructor
  · intro a b
    change 2 * OrderDual.ofDual b ≤ 2 * OrderDual.ofDual a ↔
      OrderDual.ofDual b ≤ OrderDual.ofDual a
    omega
  · intro p
    refine ⟨p, ?_⟩
    change OrderDual.ofDual p ≤ 2 * OrderDual.ofDual p
    omega

theorem odd_test : DenseBelow oddDual ∧
    ∀ n, twiceDual n ∉ oddDual := by
  constructor
  · intro p
    let n := OrderDual.ofDual p
    refine ⟨OrderDual.toDual (2*n+1), ⟨n, rfl⟩, ?_⟩
    change n ≤ 2*n+1
    omega
  · rintro n ⟨k, h⟩
    change 2 * OrderDual.ofDual n = 2*k+1 at h
    omega

/-!
### 5.14  A condition inside the filter

Let B be a forcing filter in P. Its trace on Q consists of
the q for which j q belongs to B. Density of the range gives
an image point below each member p of B. Will the point itself
belong to B? The filter laws permit us to move upward from p.
The direction we want here is downward.

Say that the image is *cofinal inside B toward stronger
conditions* if every p in B has an image below it in B.
We use the short predicate Inside for this property.

**Proposition 5.14.** The lift of the trace equals B precisely
when this internal refinement property holds.

**Proof.** If the lift recovers B, membership of p in B gives
a witness q to membership in the lift. The two parts of the
witness are exactly the desired refinement. Conversely the
internal refinement property puts every member of B in the
lift. The opposite inclusion uses closure of B under weakening.
The equivalence is pointwise and uses no choice of witnesses
simultaneously. □
-/

def TraceFamily (j : Q → P) (B : P → Prop) (q : Q) : Prop :=
  B (j q)

def Inside (j : Q → P) (B : P → Prop) : Prop :=
  ∀ p, B p → ∃ q, B (j q) ∧ j q ≤ p

omit [Preorder Q] in
theorem lift_trace (j : Q → P) {B : P → Prop}
    (hb : ForcingFilter B) :
    (∀ p, LiftFamily j (TraceFamily j B) p ↔ B p) ↔
      Inside j B := by
  constructor
  · exact fun h p hp => (h p).mpr hp
  · intro h p
    constructor
    · rintro ⟨q, hq, e⟩
      exact hb.2.1 p (j q) hq e
    · exact h p

/-!
### 5.15  Directedness of the trace

**Theorem 5.15.** For a dense embedding, internal refinement
implies that the trace of B is a forcing filter in Q.

**Proof.** Start at any member of B and refine internally.
This proves nonemptiness. Preservation of the order and
weakening in B give weakening of the trace. Now take two
trace members a and b. Find a common strengthening p of
their images inside B. Refine p internally once more to
obtain j c in B. Reflection of order shows that c lies
below both a and b, exactly as required. □

In the formal proof the two uses of the same hypothesis
are separated by the closure argument. The first use would
suffice for a single point in the trace. Directedness needs
a witness below the particular p supplied by the filter.
-/

theorem trace_filter {j : Q → P} (hj : DenseMap j)
    {B : P → Prop} (hb : ForcingFilter B) (h : Inside j B) :
    ForcingFilter (TraceFamily j B) := by
  obtain ⟨p, hp⟩ := hb.1
  obtain ⟨a, ha, _⟩ := h p hp
  refine ⟨⟨a, ha⟩, ?_, ?_⟩
  · intro b c hc e
    exact hb.2.1 (j b) (j c) hc ((hj.1 c b).mpr e)
  · intro b c h₁ h₂
    obtain ⟨r, hr, eb, ec⟩ := hb.2.2 (j b) (j c) h₁ h₂
    obtain ⟨d, hd, e⟩ := h r hr
    exact ⟨d, hd, (hj.1 d b).mp (le_trans e eb),
      (hj.1 d c).mp (le_trans e ec)⟩

/-!
### 5.16  Exercise. A dense image can miss the filter

**Problem.** Produce a dense embedding and a forcing filter
whose trace is empty.

**Difficulty.** ★★★

**Conceptual hint.** Use the filter containing only the
weakest condition. Arrange that it is absent from the image.

**Strategy.** Shift the reversed natural numbers by one.
Reuse the filter at zero from Section 4.9.

**Solution.** The successor function preserves and reflects
both the ordinary and the reversed inequalities. Its value
at n is stronger than n in the reversed order, so its image
is dense. A successor can never equal zero. Thus the trace
of the filter at zero has no members and, in particular, it
cannot be a filter. This also explains why image density alone
cannot prove the conclusion of Theorem 5.15. □
-/

def shiftDual (n : OrderDual Nat) : OrderDual Nat :=
  OrderDual.toDual (OrderDual.ofDual n + 1)

theorem shift_dense : DenseMap shiftDual := by
  constructor
  · intro a b
    change OrderDual.ofDual b + 1 ≤ OrderDual.ofDual a + 1 ↔
      OrderDual.ofDual b ≤ OrderDual.ofDual a
    omega
  · intro p
    exact ⟨p, Nat.le_succ (OrderDual.ofDual p)⟩

theorem trace_empty :
    ForcingFilter atZero ∧ (∀ n, ¬ TraceFamily shiftDual atZero n) ∧
    ¬ ForcingFilter (TraceFamily shiftDual atZero) := by
  have empty (n : OrderDual Nat) : ¬ TraceFamily shiftDual atZero n :=
    Nat.succ_ne_zero (OrderDual.ofDual n)
  refine ⟨zero_generic.1, empty, ?_⟩
  rintro ⟨⟨n, hn⟩, _⟩
  exact empty n hn

/-!
### 5.17  A sufficient list of tests

For each p ask for a point incompatible with p or an image
point below p. This request is dense. At a compatible condition
form a common strengthening and then refine it into the image.
At an incompatible condition no change is necessary.

**Theorem 5.17.** A filter meeting all these requests has the
internal refinement property.

**Proof.** For a member p of the filter take a hit on its
request. The incompatible alternative is impossible because
two filter members have a common strengthening. The other
alternative gives exactly the desired image in the filter. □

There is one request per target condition. When the target
is uncountable the preceding countable existence theorem
does not by itself provide all those hits.
-/

def ImageBelow (j : Q → P) (p : P) : Set P :=
  {r | r ≤ p ∧ ∃ q, j q = r}

theorem image_request {j : Q → P} (hj : DenseMap j) (p : P) :
    DenseBelow (EscapeSet p (ImageBelow j p)) := by
  apply (escape_test p _).mpr
  intro r hr
  obtain ⟨q, hq⟩ := hj.2 r
  exact ⟨j q, ⟨le_trans hq hr, q, rfl⟩, hq⟩

omit [Preorder Q] in
theorem hits_inside (j : Q → P) {B : P → Prop}
    (hb : ForcingFilter B)
    (hits : ∀ p, Meets B (EscapeSet p (ImageBelow j p))) :
    Inside j B := by
  intro p hp
  obtain ⟨r, hr, h, q, e⟩ :=
    (no_escape hb hp (ImageBelow j p)).mp (hits p)
  exact ⟨q, e.symm ▸ hr, le_trans (le_of_eq e) h⟩

/-!
### 5.18  Recovering a filter on a countable target

**Theorem 5.18.** Suppose target conditions have a specified
encoding by natural numbers. For a dense embedding and a
starting point p, some forcing filter B contains p, has a
filter as its trace, and is recovered by lifting that trace.

**Proof.** Index the requests of Section 5.17 by the target
conditions. Their density and the code theorem in Section 4.8
supply a single filter through p with all the required hits.
Apply Section 5.17 to get internal refinement. The trace is
a filter by Section 5.15. Section 5.14 gives the final
pointwise equivalence. □

The encoding is external and concerns conditions. A separate
list of formulas, names or subsets need not come with it.
Neither direction of transport proves that such a list is
available inside a model.
-/

theorem coded_trace [Encodable P] {j : Q → P} (hj : DenseMap j)
    (p : P) :
    ∃ B, ForcingFilter B ∧ B p ∧ ForcingFilter (TraceFamily j B) ∧
      ∀ r, LiftFamily j (TraceFamily j B) r ↔ B r := by
  obtain ⟨B, hb, hp, hall⟩ :=
    direct_for_codes (fun r => EscapeSet r (ImageBelow j r)) p
      (image_request hj)
  have h := hits_inside j hb hall
  exact ⟨B, hb, hp, trace_filter hj hb h, (lift_trace j hb).mpr h⟩

end MathBooks.Forcing
