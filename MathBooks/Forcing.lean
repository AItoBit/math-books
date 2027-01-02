import Std
import Mathlib.Basic.Countable.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Ideal
import Mathlib.Data.W.Basic
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.SetTheory.ZFC.Basic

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

/-!
### 5.19  What does a code describe?

A list of external requests says nothing yet about how an
internal description becomes one of those requests. We need
two dictionaries. A condition code c represents a point j c.
A request code i comes with a membership test M i c on
condition codes. Write U i for the external set we intend
it to represent.

**Definition 5.19.** The membership test is exact along j
when M i c holds precisely for the codes whose represented
point lies in U i. The statement concerns the image of j.
Points outside that image have no entry in this dictionary.

**Lemma 5.19.** Under exactness the set of codes passing
test i is the inverse image of U i.

**Proof.** Test an arbitrary code. Membership on the left
means that its membership test succeeds. Membership on the
right means that its represented point belongs to U i.
Exactness identifies the two assertions. □

We are specifying a mathematical interface. A later model
construction must establish each of these properties for
the interpretation it actually uses.
-/

def ExactTests {C X J : Type} (j : C → X) (M : J → C → Prop)
    (U : J → Set X) : Prop :=
  ∀ i c, M i c ↔ j c ∈ U i

theorem decoded_set {C X J : Type} {j : C → X}
    {M : J → C → Prop} {U : J → Set X}
    (hm : ExactTests j M U) (i : J) :
    {c | M i c} = j ⁻¹' U i :=
  Set.ext (hm i)

/-!
### 5.20  From an internal witness to an external one

Suppose every external condition can be strengthened to a
represented point. An internal search below that code can
then give a witness below the original external condition.

**Proposition 5.20.** Suppose j is a dense embedding and
the membership tests are exact along j. If every code can
be strengthened to a code passing test i, then U i is dense
in the external order.

**Proof.** Given p, choose a with j a below p. The internal
density assertion provides b below a passing the test.
Exactness puts j b in U i, and preservation of order puts
j b below j a. Transitivity supplies the desired bound. □

Only the forward implications about membership and order
are needed here. We retain the full interface because the
reverse argument will use the other implications.
-/

theorem dense_out {j : Q → P} (hj : DenseMap j)
    {M : I → Q → Prop} {U : I → Set P}
    (hm : ExactTests j M U) (i : I)
    (h : DenseBelow {c | M i c}) : DenseBelow (U i) := by
  intro p
  obtain ⟨a, ha⟩ := hj.2 p
  obtain ⟨b, hb, e⟩ := h a
  exact ⟨j b, (hm i b).mp hb, le_trans ((hj.1 b a).mpr e) ha⟩

/-!
### 5.21  Which witnesses can be brought back?

Section 5.13 shows that a dense image and a dense request
can miss each other. The missing property concerns the
witness chosen below a represented starting point.

**Definition 5.21.** A request U has represented refinements
if, for each a and each p in U below j a, one can find a
represented point in U below p.

**Lemma 5.21.** Every request closed under strengthening
has represented refinements along a dense embedding.

**Proof.** Start at p. Density of the image gives j b below
p. Closure under strengthening keeps j b in U, so b is
the required code. The starting point a no longer enters
the proof. □

Closure is sufficient. The more precise condition will
also handle requests that lose some of their members on
strengthening.
-/

def HasRepresentatives (j : Q → P) (U : Set P) : Prop :=
  ∀ a p, p ∈ U → p ≤ j a → ∃ b, j b ∈ U ∧ j b ≤ p

theorem representatives_closed {j : Q → P} (hj : DenseMap j)
    {U : Set P} (h : ∀ p q, p ∈ U → q ≤ p → q ∈ U) :
    HasRepresentatives j U := by
  intro _ p hp _
  obtain ⟨b, e⟩ := hj.2 p
  exact ⟨b, h p (j b) hp e, e⟩

/-!
### 5.22  A two-way density test

**Theorem 5.22.** Assume j is a dense embedding with exact
membership tests. For any request having represented
refinements, internal and external density are equivalent.

**Proof.** The forward implication is Section 5.20. For the
reverse implication fix code a. External density supplies p
in U i below j a. Take a represented refinement j b that
still lies in U i. Membership exactness now gives M i b.
The inequalities j b below p and p below j a compose.
Reflection of order gives b below a, finishing the search
in the code order. □

A surjection provides a special case. For any external
witness take a preimage of that very witness. Reflexivity
gives the refinement bound.
-/

theorem dense_iff_codes {j : Q → P} (hj : DenseMap j)
    {M : I → Q → Prop} {U : I → Set P}
    (hm : ExactTests j M U) (i : I)
    (hr : HasRepresentatives j (U i)) :
    DenseBelow {c | M i c} ↔ DenseBelow (U i) := by
  refine ⟨dense_out hj hm i, ?_⟩
  intro h a
  obtain ⟨p, hp, e⟩ := h (j a)
  obtain ⟨b, hb, f⟩ := hr a p hp e
  exact ⟨b, (hm i b).mpr hb, (hj.1 b a).mp (le_trans f e)⟩

omit [Preorder Q] in
theorem representatives_onto {j : Q → P}
    (hj : Function.Surjective j) (U : Set P) :
    HasRepresentatives j U := by
  intro _ p hp _
  obtain ⟨b, rfl⟩ := hj p
  exact ⟨b, hp, le_rfl⟩

/-!
### 5.23  Exercise. How much exactness is enough?

**Problem.** The condition dictionary represents every
point, and its order test is exact. Can a membership test
which accepts too many codes still turn an empty external
request into a dense internal one?

**Difficulty.** ★★

**Conceptual hint.** Try a dictionary with no ambiguity
at all about conditions.

**Strategy.** Use the identity on the natural numbers.
Let the membership test accept everything. Check exactly
which implication fails.

**Solution.** Take a single request code. The identity
preserves and reflects order, and any number represents
itself. The test accepts the current code at every starting
point. The external request is empty, so at zero there is
no external witness. In particular acceptance at zero
cannot imply genuine membership. Conversely, membership
would imply acceptance vacuously. □
-/

theorem accepting_too_much :
    DenseMap (id : Nat → Nat) ∧
    DenseBelow {_n : Nat | True} ∧
    ¬DenseBelow (∅ : Set Nat) ∧
    ¬ExactTests (id : Nat → Nat) (fun _ : Unit => fun _ => True)
      (fun _ => ∅) ∧
    (∀ n : Nat, n ∈ (∅ : Set Nat) → True) := by
  refine ⟨⟨fun _ _ => Iff.rfl, fun n => ⟨n, le_rfl⟩⟩,
    fun n => ⟨n, trivial, le_rfl⟩, ?_, ?_, fun _ _ => trivial⟩
  · intro h
    obtain ⟨n, hn, _⟩ := h 0
    exact hn
  · intro h
    exact (h () 0).mp trivial

/-!
### 5.24  A generic filter for the decoded requests

**Theorem 5.24.** Let the request codes have an external
encoding by natural numbers. Suppose j is a dense embedding
and the tests are exact. Through any external p there is
a forcing filter meeting U i whenever the code test for i
is dense in the code order.

**Proof.** Apply Section 4.8 to the externally indexed family
of sets U. It gives a filter through p with a hit for each
externally dense request. When a code test is dense, Section
5.20 supplies the required external density. Use the hit for
that same index. The filter is chosen before the index. □

The order of conditions can be large. The countability
hypothesis concerns the requests indexed by I. This argument
does not construct an internal enumeration or a model of
set theory.
-/

theorem generic_decoded [Encodable I] {j : Q → P}
    (hj : DenseMap j) {M : I → Q → Prop} {U : I → Set P}
    (hm : ExactTests j M U) (p : P) :
    ∃ B, ForcingFilter B ∧ B p ∧
      ∀ i, DenseBelow {c | M i c} → Meets B (U i) := by
  obtain ⟨B,hB,hp,hits⟩ := generic_for_codes U p
  exact ⟨B,hB,hp,fun i h => hits i (dense_out hj hm i h)⟩

/-!
### 5.25  Where the quantifiers range

Let X be a collection of objects with a membership relation
E. Read E a b as "a belongs to b". Fix a collection M of
objects and a code d in M for the set of conditions.
We also fix an order test R on objects. Conditions in the
ambient preorder P have representatives j p in X.

**Definition 5.25.** The domain is exact when the members
of d are precisely the representatives. The order test is
exact when R on representatives agrees in both directions
with the given order on P. The collection M is transitive
for E when it contains every member of each of its objects.

**Lemma 5.25.** If the domain is exact, d belongs to M and
M is transitive, then every representative belongs to M.

**Proof.** The point p itself witnesses that j p is represented.
Exactness puts j p in d. Apply transitivity at d. □

Transitivity here concerns the collection M. We do not
assume that the membership relation E is transitive.
-/

variable {X : Type}

def ExactDomain (E : X → X → Prop) (d : X) (j : P → X) :=
  ∀ a, E a d ↔ ∃ p, j p = a

def ExactOrder (R : X → X → Prop) (j : P → X) :=
  ∀ p q, R (j p) (j q) ↔ p ≤ q

def TransitiveOn (M : Set X) (E : X → X → Prop) :=
  ∀ b ∈ M, ∀ a, E a b → a ∈ M

omit [Preorder P] in
theorem represented_in {M : Set X} {E : X → X → Prop}
    {d : X} {j : P → X} (ht : TransitiveOn M E)
    (hd : d ∈ M) (hj : ExactDomain E d j) (p : P) :
    j p ∈ M :=
  ht d hd (j p) ((hj (j p)).mpr ⟨p, rfl⟩)

/-!
### 5.26  Reading a bounded search

A request D may contain objects which are not conditions.
Interpret it as the set of p for which j p belongs to D.
Write "dense inside M" for this bounded assertion. For
each a in M belonging to d, there is b in M belonging
to both d and D with R b a.

**Proposition 5.26.** Under domain and order exactness, if
all representatives belong to M, density inside M implies
external density of the interpreted request.

**Proof.** Start at an external p. Its representative belongs
to M by hypothesis and to d by domain exactness. Apply the
bounded assertion. Its witness b belongs to d and so has
the form j q. Substituting j q for b puts q in the request.
The order test gives q below p. □

The witness b was selected in M. The passage back to q
uses the description of d, without needing a choice of one
fixed inverse for j.
-/

def interpretRequest (E : X → X → Prop) (j : P → X)
    (D : X) : Set P := {p | E (j p) D}

def DenseInside (M : Set X) (E R : X → X → Prop)
    (d D : X) : Prop :=
  ∀ a ∈ M, E a d → ∃ b ∈ M, E b d ∧ E b D ∧ R b a

theorem internal_to_dense {M : Set X} {E R : X → X → Prop}
    {d D : X} {j : P → X} (hj : ExactDomain E d j)
    (hr : ExactOrder R j) (ha : ∀ p, j p ∈ M)
    (h : DenseInside M E R d D) :
    DenseBelow (interpretRequest E j D) := by
  intro p
  have hp := (hj (j p)).mpr ⟨p, rfl⟩
  obtain ⟨b, _, hb, hD, e⟩ := h (j p) (ha p) hp
  obtain ⟨q, rfl⟩ := (hj b).mp hb
  exact ⟨q, hD, (hr q p).mp e⟩

/-!
### 5.27  Bringing the witness inside

**Theorem 5.27.** Suppose M is transitive, d lies in M
and the domain and order tests are exact. A request D
is dense inside M precisely when its interpretation is
externally dense.

**Proof.** Section 5.25 supplies all the representatives
needed in Section 5.26. Conversely let a in M belong to d.
Write a as j p and find q below p meeting the external
request. The object j q belongs to M by Section 5.25.
It belongs to d by domain exactness and to D by the
definition of the request. Since q is below p, the order
test gives R (j q) (j p). This supplies the bounded
witness. □

D need not itself belong to M for this equivalence of
predicates. To speak of D as an available parameter of
the structure we will require D in M. The relation R
is supplied here. If it is defined by a formula, the
accuracy of that formula requires its own argument.
-/

theorem dense_absolute {M : Set X} {E R : X → X → Prop}
    {d : X} {j : P → X} (ht : TransitiveOn M E)
    (hd : d ∈ M) (hj : ExactDomain E d j) (hr : ExactOrder R j)
    (D : X) :
    DenseInside M E R d D ↔ DenseBelow (interpretRequest E j D) := by
  have ha := represented_in ht hd hj
  refine ⟨internal_to_dense hj hr ha, ?_⟩
  intro h a _ ha'
  obtain ⟨p, rfl⟩ := (hj a).mp ha'
  obtain ⟨q, he, hqp⟩ := h p
  exact ⟨j q, ha q, (hj (j q)).mpr ⟨q, rfl⟩, he,
    (hr q p).mpr hqp⟩

/-!
### 5.28  Exercise. A missing starting point

**Problem.** Can a request look dense when a bounded
search forgets one of the conditions? Use the two points
zero and one, with zero stronger. Arrange for one to be
the only point seen inside the collection.

**Difficulty.** ★★★

**Conceptual hint.** Density tests every possible starting
point. Removing a starting point removes an obligation.

**Strategy.** Use four objects numbered zero through three.
Let object two have members zero and one, and let three
have just the member one. Omit zero from the collection.

**Solution.** In the collection of objects one, two and
three the only member of two is one. It witnesses its own
extension into three. Outside the collection, zero has
no extension in the singleton request. This collection
fails transitivity at object two. The example uses an
explicit relation on codes, with no assertion that these
objects form a model of set theory. □
-/

def tinyMember (a b : Nat) : Prop :=
  (b = 2 ∧ a < 2) ∨ (b = 3 ∧ a = 1)

def visible : Set Nat := {a | 1 ≤ a ∧ a ≤ 3}

theorem lost_start :
    DenseInside visible tinyMember (· ≤ ·) 2 3 ∧
    ¬DenseBelow (interpretRequest tinyMember
      (fun p : Fin 2 => p.val) 3) ∧
    ¬TransitiveOn visible tinyMember := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha _
    exact ⟨1, ⟨le_rfl, by decide⟩, Or.inl ⟨rfl, by decide⟩,
      Or.inr ⟨rfl, rfl⟩, ha.1⟩
  · intro h
    obtain ⟨q, hq, e⟩ := h 0
    have le : q.val ≤ 0 := e
    have eq : q.val = 1 := (Or.resolve_left hq
      (fun h => (by decide : (3 : Nat) ≠ 2) h.1)).2
    rw [eq] at le
    exact Nat.not_succ_le_zero 0 le
  · intro h
    have bad := h 2 (by decide : 1 ≤ 2 ∧ (2 : Nat) ≤ 3) 0
      (Or.inl ⟨rfl, by decide⟩)
    exact Nat.not_succ_le_zero 0 bad.1

/-!
### 5.29  One filter for all the available parameters

**Theorem 5.29.** In the setting of Section 5.27 suppose
there is an external encoding of the objects of M by
natural numbers. Through each p there is a forcing filter
which meets the interpretation of every D in M dense
inside M.

**Proof.** Use as indices pairs consisting of an object
and evidence that it is in M. Section 4.8 supplies one
filter through p meeting every externally dense request
indexed this way. Given D in M, use the index consisting
of D and this membership proof. Section 5.27 transfers
the internal density hypothesis. The previously chosen
filter therefore meets the desired request. □

In the intended application M is a countable transitive
ground structure. We have isolated the assumptions used
by this existence proof. We have neither constructed such
a model nor assumed that it contains its own enumeration.
-/

theorem generic_over_structure {M : Set X} [Encodable ↥M]
    {E R : X → X → Prop} {d : X} {j : P → X}
    (ht : TransitiveOn M E) (hd : d ∈ M)
    (hj : ExactDomain E d j) (hr : ExactOrder R j) (p : P) :
    ∃ B, ForcingFilter B ∧ B p ∧
      ∀ D ∈ M, DenseInside M E R d D →
        Meets B (interpretRequest E j D) := by
  let V : ↥M → Set P := fun t => interpretRequest E j t.val
  obtain ⟨B, hb, hp, hits⟩ := generic_for_codes V p
  refine ⟨B, hb, hp, ?_⟩
  intro D hD h
  exact hits ⟨D, hD⟩ ((dense_absolute ht hd hj hr D).mp h)

/-!
## 6. Names and well-founded recursion

### 6.1  A label on a door

A condition p may or may not enter the filter G. Imagine
a box with just one door, labelled p. Behind it is an
empty box. Opening all the doors whose labels lie in G
gives either an empty collection or a collection containing
the empty collection. How do we describe that object before
we have chosen G?

First separate a collection from the way we display it.
A *presentation* consists of an index type and, for each
index, a presentation of one member. The empty presentation
has no indices. The construction is inductive. Every child
is built before its parent. We use Mathlib's type of
pre-sets, written `PSet`. Index types here are small types
in Lean's first universe. The collection of all such
presentations lives one universe higher.

**Example 6.1.** A presentation with one index displaying
the empty set has the empty set as a member.

**Proof.** Give the unique index. Its displayed value agrees
with the empty presentation itself. The library lemma
`PSet.Mem.mk` implements exactly this witness. □

The import for pre-sets is `Mathlib.SetTheory.ZFC.PSet`.
The labelled trees in Section 6.3 use `Mathlib.Data.W.Basic`.
-/

abbrev Display := PSet.{0}

def oneDisplay : Display :=
  PSet.mk Unit (fun _ => ∅)

theorem one_has_empty : (∅ : Display) ∈ oneDisplay :=
  PSet.Mem.mk (fun _ : Unit => (∅ : Display)) ()

/-!
### 6.2  Two labels may show the same member

**Definition 6.2.** Presentations x and y are *equivalent*
if every child of x has an equivalent child of y and every
child of y has an equivalent child of x. The recursive
comparisons descend to children. Membership of z in x
means that z is equivalent to a child of x. These are
the relations `PSet.Equiv` and `PSet.Mem` from Section 6.1.

**Example 6.2.** Displaying the empty set twice produces
a presentation equivalent to displaying it once.

**Proof.** Match either Boolean index to the unique unit
index. In the reverse direction choose the Boolean index
false. Every matched pair consists of two empty sets, so
reflexivity suffices. □

This matching is allowed to reuse an index. Demanding
a bijection here would make multiplicity visible and would
change the meaning of a set. We will compare values by
equivalence even when their chosen indices differ.
-/

def twiceDisplay : Display :=
  PSet.mk Bool (fun _ => ∅)

theorem repeat_empty : PSet.Equiv twiceDisplay oneDisplay := by
  apply PSet.equiv_iff.mpr
  exact ⟨fun _ => ⟨(), PSet.Equiv.rfl⟩,
    fun _ => ⟨false, PSet.Equiv.rfl⟩⟩

/-!
### 6.3  A condition on each edge

**Definition 6.3.** A *name* is a well-founded tree.
A node has a small type I of outgoing edges, a labelling
function from I to the conditions and a child name at
each index. We call the label the guard of that child.
A leaf has an empty index type. An index may code a pair
of a proposed member and a condition, as in the usual
description of a name by pairs.

The tree constructor requires a child for each index.
The library type `WType` packages this rule. The label of
a node in that library must hold both I and the guard
function. The dependent pair symbol in the code records
that the domain of the function is exactly I.

**Example 6.3.** A name can be built even when no condition
exists. Choose the empty type of edges. Both required
functions then exist by elimination from that type. No
condition has to be chosen. □
-/

variable {C S : Type}

abbrev Layout (C : Type) := Σ I : Type, I → C

abbrev NameTree (C : Type) :=
  WType (fun t : Layout C => t.1)

def guarded (g : S → C) (child : S → NameTree C) :
    NameTree C :=
  WType.mk ⟨S, g⟩ child

def leaf (C : Type) : NameTree C :=
  guarded (S := Empty) Empty.elim Empty.elim

theorem leaf_exists (C : Type) : Nonempty (NameTree C) :=
  ⟨leaf C⟩

/-!
### 6.4  Evaluating a name

Fix any predicate G on conditions. Read G p as "p has
been selected". The recursion uses no order on conditions.
The filter laws enter other questions, such as which guards
can be selected together.

**Definition 6.4.** Evaluate a node by retaining exactly
the indices whose guards satisfy G. At each retained index
display the recursively evaluated child. We keep the
evidence of selection with the index in a subtype. That
evidence is forgotten when we look up the child.

**Lemma 6.4.** The value of a guarded family is presented
by its selected indices and the values of the corresponding
children.

**Proof.** The elimination rule for well-founded trees gives
a function of the label and the results for the children.
At the current node form the selected subtype and restrict
the function of child values to that subtype. Unfolding
the constructor gives the stated equation directly. □

The recursive calls only use children. Deciding selection
by an algorithm is unnecessary. The subtype of selected
indices can be formed for any proposition.
-/

def readName (G : C → Prop) : NameTree C → Display :=
  WType.elim Display (fun t =>
    PSet.mk {i : t.1.1 // G (t.1.2 i)}
      (fun i => t.2 i.val))

theorem read_guarded (G : C → Prop) (g : S → C)
    (f : S → NameTree C) :
    readName G (guarded g f) =
      PSet.mk {i : S // G (g i)}
        (fun i => readName G (f i.val)) :=
  rfl

/-!
### 6.5  Reading a membership claim in both directions

**Theorem 6.5.** A presentation x is a member of the value
of a guarded family precisely when there is an edge i
whose guard is selected and whose child value is equivalent
to x.

**Proof.** Expand the value by Section 6.4. A witness for
membership is a selected index together with an equivalence.
The index contains the original i and its selection proof.
Unpack the pair to obtain the forward implication. Conversely
assemble the pair from an index and the proof that its
guard is selected. Keep the equivalence witness. □

Notice the position of the existential quantifier. There
need be no distinguished edge representing a member. Two
different edges may even carry different guards and display
equivalent values when both guards are selected.
-/

theorem mem_read (G : C → Prop) (g : S → C)
    (f : S → NameTree C) (x : Display) :
    x ∈ readName G (guarded g f) ↔
      ∃ i, G (g i) ∧ PSet.Equiv x (readName G (f i)) := by
  rw [read_guarded, PSet.mem_def]
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, h⟩

/-!
### 6.6  When does a box stay empty?

**Proposition 6.6.** A guarded family has value equivalent
to the empty set if and only if every guard fails its test.
In particular the leaf always has empty value.

**Proof.** A selected edge supplies a member, namely its
own child value. Transferring this member across an
equivalence with the empty set would give a contradiction.
For the converse, a member would have a selected edge by
Section 6.5. No such edge exists. Both presentations have
no members and are equivalent by extensionality, the
principle that presentations with the same members are
equivalent. A leaf has no edges to select. □
-/

theorem read_empty (G : C → Prop) (g : S → C)
    (f : S → NameTree C) :
    PSet.Equiv (readName G (guarded g f)) (∅ : Display) ↔
      ∀ i, ¬G (g i) := by
  constructor
  · intro h i hi
    have mem := (mem_read G g f (readName G (f i))).mpr
      ⟨i, hi, PSet.Equiv.rfl⟩
    exact PSet.notMem_empty _ ((PSet.Mem.congr_right h).mp mem)
  · intro h
    apply PSet.Mem.ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, _⟩ := (mem_read G g f x).mp hx
      exact (h i hi).elim
    · intro hx
      exact (PSet.notMem_empty x hx).elim

theorem leaf_value (G : C → Prop) :
    PSet.Equiv (readName G (leaf C)) (∅ : Display) :=
  (read_empty G _ _).mpr (fun i : Empty => i.elim)

/-!
### 6.7  Returning to the single door

**Example 6.7.** Label one edge by c and put the leaf
behind it. The empty set belongs to the evaluated name
exactly when G selects c.

**Proof.** By Section 6.5 a membership witness must give
an index with a selected guard. The unique index is
labelled c. Conversely if G selects c, take that unique
index. Section 6.6 identifies the child value with the
empty set. Reverse the equivalence to put the proposed
member on the left. □

The name exists before the selection is made. Its value
records one answer about G. These objects will let us
recognize a predicate by asking membership questions.
-/

def signal (c : C) : NameTree C :=
  guarded (fun _ : Unit => c) (fun _ => leaf C)

theorem signal_test (G : C → Prop) (c : C) :
    (∅ : Display) ∈ readName G (signal c) ↔ G c := by
  unfold signal
  rw [mem_read]
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  · intro h
    exact ⟨(), h, (leaf_value G).symm⟩

/-!
### 6.8  Exercise. Reconstruct the predicate

**Problem.** Suppose G and H give equivalent values to
each single-door name on C. Prove that G and H select
exactly the same elements of C. Is the converse true?

**Difficulty.** ★★

**Conceptual hint.** Equivalent presentations have the
same members.

**Strategy.** Test the empty set at the door labelled by
the particular condition under consideration. For the
reverse implication use equality of predicates.

**Solution.** For each c the test in Section 6.7 gives
G c. Transfer membership across the equivalence and use
the same test for H. Each step is reversible. Pointwise
logical equivalence gives equality of predicates by
propositional and functional extensionality. Conversely
equal predicates give identical readings, hence equivalent
ones by reflexivity. □
-/

theorem signal_separates (G H : C → Prop) :
    (∀ c, PSet.Equiv (readName G (signal c))
      (readName H (signal c))) ↔ G = H := by
  constructor
  · intro h
    funext c
    apply propext
    exact (signal_test G c).symm.trans
      ((PSet.Mem.congr_right (h c)).trans (signal_test H c))
  · rintro rfl c
    exact PSet.Equiv.rfl

/-!
### 6.9  Exercise. A disjunction with two edges

**Problem.** Give a single name whose value contains the
empty set exactly when at least one of two conditions p
and q is selected. Include the case p equals q.

**Difficulty.** ★★

**Conceptual hint.** The membership test asks for one
edge, even when two edges have the same child.

**Strategy.** Index the edges by booleans. Use the same
child at both and split a proposed witness by its index.

**Solution.** Label false by p and true by q. Both children
are leaves. An incoming membership witness at false gives
G p, and at true gives G q. For each of the two conclusions
in the reverse direction choose its corresponding edge.
The selected child has empty value by Section 6.6. Nothing
in the argument requires the two labels to differ. □
-/

def eitherSignal (p q : C) : NameTree C :=
  guarded (fun b : Bool => if b then q else p)
    (fun _ => leaf C)

theorem either_test (G : C → Prop) (p q : C) :
    (∅ : Display) ∈ readName G (eitherSignal p q) ↔
      G p ∨ G q := by
  unfold eitherSignal
  rw [mem_read]
  constructor
  · rintro ⟨b, hb, _⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (hp | hq)
    · exact ⟨false, hp, (leaf_value G).symm⟩
    · exact ⟨true, hq, (leaf_value G).symm⟩

/-!
### 6.10  What can be proved by induction on a name?

Fix a property of names. A proof by *structural induction*
may use the property at every immediate child in order
to prove it at the current node. Since a leaf has no
indices, the step at a leaf has no induction hypotheses.

**Theorem 6.10.** If the property passes from every family
of children to the guarded node they form, then every
name has the property.

**Proof.** Apply induction for the underlying well-founded
tree. Its node label is a pair consisting of the index
type and a guard function. Unpack the pair. For each
index the induction rule supplies the property at the
corresponding child. This is exactly the premise of the
given step. □

No bound on the number of children was used. In particular,
a node may have one child for each natural number.
-/

theorem name_induction {A : NameTree C → Prop}
    (step : ∀ (I : Type) (g : I → C) (f : I → NameTree C),
      (∀ i, A (f i)) → A (guarded g f))
    (t : NameTree C) : A t := by
  induction t with
  | mk label f ih =>
    obtain ⟨I, g⟩ := label
    exact step I g f ih

/-!
### 6.11  How many tests matter?

Two selectors may disagree on most of the order and
still give a particular name the same value. To make
this precise we need to refer to all the guards used by
the name, including those deep in the tree. We can do so
without first collecting them into a list.

**Definition 6.11.** Say that a tree *uses only* guards
with property A if each edge leaving the root has that
property and each of its child trees also uses only such
guards. This is a recursively defined assertion. It does
not require the set of guards to be finite.

**Lemma 6.11.** A guarded family uses only guards with
property A exactly when A holds at every root edge and
the recursive assertion holds at every child. In particular
a leaf uses only guards satisfying any prescribed property.

**Proof.** At a constructor the recursion gives a pair of
universal assertions, one for the immediate guards and the
other for the recursive results. These are precisely the
two tests. At a leaf each assertion is over an empty
index type. □
-/

def usesOnly (A : C → Prop) : NameTree C → Prop :=
  WType.elim Prop (fun t =>
    (∀ i, A (t.1.2 i)) ∧ ∀ i, t.2 i)

theorem uses_node (A : C → Prop) (g : S → C)
    (f : S → NameTree C) :
    usesOnly A (guarded g f) ↔
      (∀ i, A (g i)) ∧ ∀ i, usesOnly A (f i) :=
  Iff.rfl

theorem uses_leaf (A : C → Prop) : usesOnly A (leaf C) :=
  ⟨fun i => Empty.elim i, fun i => Empty.elim i⟩

/-!
### 6.12  Locality of evaluation

**Theorem 6.12.** Let G and H be predicates on conditions.
If they agree on every guard used by a name, its two
values are equivalent.

**Proof.** Induct on the name. At a node split the assumption
using Section 6.11. The selectors agree on the immediate
guards. The induction hypothesis applies separately at each
child because the second half of the assumption supplies
agreement throughout that child.

Take any member of the value for G. Section 6.5 gives an
index i selected by G and an equivalence with the value of
child i. The same index is selected by H. Compose the
given equivalence with the one from the induction hypothesis
at i. These witnesses give membership for H. In the reverse
direction use the reverse implication at the guard and
symmetry at the child. Extensionality finishes the proof. □
-/

theorem read_local (G H : C → Prop) (t : NameTree C)
    (h : usesOnly (fun c => G c ↔ H c) t) :
    PSet.Equiv (readName G t) (readName H t) := by
  revert h
  induction t using name_induction with
  | step I g f ih =>
    intro h
    obtain ⟨now, later⟩ := (uses_node _ _ _).mp h
    apply PSet.Mem.ext
    intro x
    rw [mem_read, mem_read]
    constructor
    · rintro ⟨i, hi, e⟩
      exact ⟨i, (now i).mp hi, e.trans (ih i (later i))⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i, (now i).mpr hi, e.trans (ih i (later i)).symm⟩

/-!
### 6.13  Exercise. A hidden difference

**Problem.** Give a tree with two levels of guards on
which two selectors disagree at a guard but produce
equivalent values. Ask also whether this can happen for
the one-edge tree of Section 6.7.

**Difficulty.** ★★

**Conceptual hint.** A recursive difference can become
invisible at a higher level.

**Strategy.** Put a guard rejected by both selectors above
an edge where they disagree. For the one-edge tree, look
for membership of the empty set.

**Solution.** Take Boolean guards. The first selector rejects
both values. The second selects only true. Put false at
the root edge and true at the edge immediately beneath it.
The test for agreement fails in the child. The root edge
never opens, so both results are equivalent to the empty
set by Section 6.6. For a single edge with guard c, equivalent
values have the same members. Testing for the empty set
and using Section 6.7 gives agreement at c. □
-/

def hidden : NameTree Bool :=
  guarded (fun _ : Unit => false) (fun _ => signal true)

theorem hidden_difference :
    let G := fun _ : Bool => False
    let H := fun b : Bool => b = true
    ¬usesOnly (fun b => G b ↔ H b) hidden ∧
      PSet.Equiv (readName G hidden) (readName H hidden) := by
  refine ⟨fun h => ?_, ?_⟩
  · exact (h.2 ()).1 () |>.mpr rfl
  · unfold hidden
    exact ((read_empty _ _ _).mpr (fun _ h => h)).trans
      ((read_empty _ _ _).mpr (by simp)).symm

theorem single_agreement (G H : C → Prop) (c : C)
    (e : PSet.Equiv (readName G (signal c))
      (readName H (signal c))) : G c ↔ H c := by
  rw [← signal_test G c, ← signal_test H c]
  exact PSet.Mem.congr_right e

/-!
### 6.14  Changing the guard language

Consider a map j from the original conditions to a new
set of labels. It might identify conditions. A translated
tree keeps the same index at every node, even when two
new labels coincide. This is why it is convenient to have
separate data for an index and for its guard.

**Definition 6.14.** Relabel a tree along j by replacing
each guard c with j c and recursively relabelling each
child.

**Lemma 6.14.** At a node the new guard function is the
composition of j with the old guard function. The child
at each original index is the translation of the original
child at that index.

**Proof.** In the recursion, take the first component of
the node label as the new index type. Compose its second
component with j. Use the family of recursive results
as the new family of children. The constructor equation
then gives both claims. □
-/

variable {D : Type}

def relabelName (j : C → D) : NameTree C → NameTree D :=
  WType.elim (NameTree D) (fun t =>
    guarded (j ∘ t.1.2) t.2)

theorem relabel_node (j : C → D) (g : S → C)
    (f : S → NameTree C) :
    relabelName j (guarded g f) =
      guarded (j ∘ g) (fun i => relabelName j (f i)) :=
  rfl

/-!
### 6.15  Pulling the selector back

**Theorem 6.15.** Evaluating the translated name under H
gives a value equivalent to that of the original name
under the predicate sending c to H applied to j c.
No order or injectivity hypothesis is required.

**Proof.** Use structural induction. A member on the
translated side comes from an index i with H selecting
the translated guard. By definition the original guard
passes the pulled-back test. The child induction hypothesis
turns the equivalence witnessing membership into the
required equivalence on the original side. Thus the same
index works. To reverse the implication, retain the
original index and use the symmetric child equivalence.
Extensionality proves the assertion. □

In an application to an ordered map we may want the
pulled-back predicate to be a filter. This is a separate
question about orders. Section 5.15 illustrates where
refinements inside the image enter that argument.
-/

theorem read_relabel (j : C → D) (H : D → Prop)
    (t : NameTree C) :
    PSet.Equiv (readName H (relabelName j t))
      (readName (H ∘ j) t) := by
  induction t using name_induction with
  | step I g f ih =>
    rw [relabel_node]
    apply PSet.Mem.ext
    intro x
    rw [mem_read, mem_read]
    constructor
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, e.trans (ih i)⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, e.trans (ih i).symm⟩

/-!
### 6.16  One translation or two?

Suppose a tree is first relabelled along j and then along
k. Each edge has the same final guard as it would under the
single composite. Can the two changes also produce exactly
the same tree?

**Proposition 6.16.** Relabelling twice gives the tree
obtained by relabelling along the composite.

**Proof.** Induct on the original tree. At a node both
constructions retain its index type and assign the guard
k applied to j of the original label. At each index the
two new child trees are equal by induction. Function
extensionality gives equality of the two child families.
Applying the common node constructor proves equality of
trees, a stronger conclusion than equivalence of readings. □
-/

theorem relabel_comp {E : Type} (j : C → D) (k : D → E)
    (t : NameTree C) :
    relabelName k (relabelName j t) =
      relabelName (k ∘ j) t := by
  induction t using name_induction with
  | step I g f ih =>
    rw [relabel_node, relabel_node, relabel_node]
    exact congrArg (guarded (k ∘ j ∘ g)) (funext ih)

/-!
### 6.17  Transport with a local hypothesis

**Corollary 6.17.** Suppose G on C and H on D give the same
answer at each pair c and j c whenever c occurs in a given
name. Then reading that name under G agrees up to equivalence
with reading its translation under H.

**Proof.** On the guards that occur, G agrees with the
pullback of H. Locality identifies the original reading
with the reading for this pullback. Section 6.15 identifies
the translated reading with the same intermediate one.
Reverse the latter equivalence and compose. □

This gives a way to use the result even when a selector on
the target is only known to agree with the source on the
part of the order relevant to the calculation.
-/

theorem read_transport (j : C → D)
    (G : C → Prop) (H : D → Prop) (t : NameTree C)
    (h : usesOnly (fun c => G c ↔ H (j c)) t) :
    PSet.Equiv (readName G t) (readName H (relabelName j t)) :=
  (read_local G (H ∘ j) t h).trans (read_relabel j H t).symm

/-!
### 6.18  Adding a selected edge

If a selector accepts more guards, must the old members
remain? Start by keeping track of the child attached to
each old selection.

**Lemma 6.18.** Suppose H accepts every guard selected by
G at the root of a given family. Assume also that each
child selected there by G has equivalent readings under
G and H. Then every member of the old value is a member
of the new one.

**Proof.** Choose the witnessing edge for a member of the
old value. The first assumption makes it available under H.
The witness includes an equivalence with the old child
value. Compose it with the second assumption at the chosen
edge. This gives the required witness under H. No condition
was imposed on the old reading of any newly selected child. □
-/

theorem retain_members (G H : C → Prop) (g : S → C)
    (f : S → NameTree C)
    (more : ∀ i, G (g i) → H (g i))
    (stable : ∀ i, G (g i) →
      PSet.Equiv (readName G (f i)) (readName H (f i))) :
    ∀ x : Display, x ∈ readName G (guarded g f) →
      x ∈ readName H (guarded g f) := by
  intro x hx
  obtain ⟨i, hi, e⟩ := (mem_read G g f x).mp hx
  exact (mem_read H g f x).mpr
    ⟨i, more i hi, e.trans (stable i hi)⟩

/-!
### 6.19  A family with only leaves

**Corollary 6.19.** If the children are all leaves, extending
a selector preserves every member of the reading, regardless
of the number of root edges.

**Proof.** Each leaf evaluates to a presentation of the
empty set under either selector. The old reading of that
child is therefore equivalent to the new one by symmetry
and transitivity. The extension hypothesis keeps all the
old edges. Apply Lemma 6.18. □

At this depth a selected guard can contribute only the
empty set. The next exercise tests whether keeping an
edge suffices when that edge leads to another decision.
-/

theorem retain_leaves (G H : C → Prop)
    (more : ∀ c, G c → H c) (g : S → C) :
    ∀ x : Display,
      x ∈ readName G (guarded g (fun _ => leaf C)) →
      x ∈ readName H (guarded g (fun _ => leaf C)) := by
  apply retain_members G H g (fun _ => leaf C)
  · exact fun i => more (g i)
  · exact fun _ _ => (leaf_value G).trans (leaf_value H).symm

/-!
### 6.20  Exercise. Can a member disappear?

**Problem.** Construct selectors G and H with every guard
accepted by G also accepted by H. Give a name whose value
under G contains the empty set and whose value under H
does not. Identify which premise of Lemma 6.18 fails.

**Difficulty.** ★★★

**Conceptual hint.** Selecting an extra edge can change
an old child value.

**Strategy.** Use the name from Section 6.13. This time
keep its outer door open and change the inner test.

**Solution.** Select just false for G and both Boolean
values for H. The outer edge remains selected. Its child
has a single guard true. Under G that child displays the
empty set as its value, so the root value contains the
empty set. Under H the same child has a member, the empty
set. It cannot itself be equivalent to the empty set.
Since the root has only this one edge, membership of the
empty set at the root is lost. The child stability hypothesis
fails. This example concerns arbitrary selectors. It assumes
no filter laws. □
-/

theorem member_can_disappear :
    let G := fun b : Bool => b = false
    let H := fun _ : Bool => True
    (∀ b, G b → H b) ∧
      (∅ : Display) ∈ readName G hidden ∧
      (∅ : Display) ∉ readName H hidden := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · unfold hidden
    rw [mem_read]
    refine ⟨(), rfl, ?_⟩
    unfold signal
    exact ((read_empty _ _ _).mpr (by simp)).symm
  · unfold hidden
    rw [mem_read]
    rintro ⟨i, _, e⟩
    have mem := (signal_test (fun _ => True) true).mpr trivial
    exact PSet.notMem_empty _ ((PSet.Mem.congr_right e).mpr mem)

/-!
### 6.21  Direct subnames and accessibility

We now give names to the three pieces of data exposed by
unpacking a tree. The *slots* are the indices of its root.
Each slot has a label and leads to a child. In Lean, toSigma
unpacks the root into its layout and its family of children.
The layout itself contains the slot type and the labels.

A *direct subname* is a child in some slot. This relation is
well founded. Recall that a node is accessible if all its direct
predecessors are accessible. By Section 6.10 suppose every
indexed child is accessible. Any direct subname equals one
of those children by definition. Substituting that equality proves
accessibility at the parent, including the case of no slots.

The point of naming the relation is that we will need to combine
two descents in Chapter 8. Structural induction will supply the
starting point for that argument.
-/

def slots (t : NameTree X) : Type := t.toSigma.1.1

def labelAt (t : NameTree X) : slots t → X := t.toSigma.1.2

def childAt (t : NameTree X) : slots t → NameTree X :=
  t.toSigma.2

def Subname (s t : NameTree X) : Prop :=
  ∃ i : slots t, childAt t i = s

theorem subname_wf (X : Type) :
    WellFounded (Subname (X := X)) := by
  constructor
  intro t
  induction t using name_induction with
  | step J u f ih =>
    constructor
    rintro s ⟨i, rfl⟩
    exact ih i

/-!
### 6.22  The set represented by a display

Pass from the display in Section 6.4 to its equivalence class.
The resulting *value* belongs to Mathlib's ZFSet. This quotient
turns equivalence of displays into equality of sets. The operation
mk takes a class and out chooses a representative of that class.

Membership of z in a value amounts to an active slot whose
child value equals z. Choose a representative w of z and unpack
the root of the tree. Membership of classes reduces to membership
of displays. Section 6.5 gives an active index and equivalence
of w with the corresponding child display. Reverse that
equivalence and pass to equality of classes. Conversely,
given a slot and equality of classes, recover equivalence of
their representatives and reverse it. These witnesses give
the display membership required.
-/

def value (A : X → Prop) (t : NameTree X) : ZFSet.{0} :=
  ZFSet.mk (readName A t)

theorem value_mem (A : X → Prop) (t : NameTree X)
    (z : ZFSet.{0}) :
    z ∈ value A t ↔
      ∃ i : slots t, A (labelAt t i) ∧ value A (childAt t i) = z := by
  obtain ⟨w, rfl⟩ : ∃ w : Display, ZFSet.mk w = z :=
    ⟨z.out, ZFSet.mk_out z⟩
  cases t with
  | mk u f =>
    obtain ⟨J, g⟩ := u
    change ZFSet.mk w ∈ ZFSet.mk (readName A (guarded g f)) ↔ _
    rw [ZFSet.mk_mem_iff, mem_read]
    constructor
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, ZFSet.sound e.symm⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, (ZFSet.exact e).symm⟩

/-!
### 6.23  Uniqueness from membership alone

Suppose someone proposes a second evaluator v. How much must we
check to know it is the same function? It suffices that v obey
the membership equivalence of Section 6.22 with v itself used on
the children. This is a specification independent of the choice
of the chosen implementation.

Fix a tree and induct on its construction. Assume the two
evaluators agree on each child. By extensionality, test an
arbitrary z. A witness for membership in the proposed value
gives a slot, an activity proof and an equality from the proposed
child value to z. Reverse the induction equality at that slot
and compose with the witness equality. This proves membership
in the constructed value.

For the opposite direction keep the same slot and compose the
induction equality in its original direction. Extensionality of
functions then gives equality of the two evaluators.
-/

theorem valuation_unique (A : X → Prop)
    (v : NameTree X → ZFSet.{0})
    (rule : ∀ t z, z ∈ v t ↔
      ∃ i : slots t, A (labelAt t i) ∧ v (childAt t i) = z) :
    v = value A := by
  funext t
  induction t using name_induction with
  | step J u f ih =>
    apply ZFSet.ext
    intro z
    rw [rule, value_mem]
    constructor
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, (ih i).symm.trans e⟩
    · rintro ⟨i, hi, e⟩
      exact ⟨i, hi, (ih i).trans e⟩

/-!
### 6.24  The leaf and the gate

A *gate* with label p has just one slot, pointing to a
specified child. We use the one-point type to describe that
slot. The signal in Section 6.7 was the special case where
the child is a leaf.

The leaf always evaluates to the empty set. Section 6.6
already identified its display up to equivalence. Passing
to the quotient turns that proof into the needed equality.

For a gate, membership of z says exactly that p is accepted
and the child evaluates to z. In one direction forget the
one-point index of the witness. In the other direction insert
the unique index. This small rule will let us compute with
nested names without unpacking a representative every time.
-/

def gate (p : X) (t : NameTree X) : NameTree X :=
  guarded (fun _ : Unit => p) (fun _ => t)

theorem blank_value (A : X → Prop) :
    value A (leaf X) = ∅ :=
  ZFSet.sound (leaf_value A)

theorem gate_mem (A : X → Prop) (p : X) (t : NameTree X)
    (z : ZFSet.{0}) :
    z ∈ value A (gate p t) ↔ A p ∧ value A t = z := by
  rw [value_mem]
  constructor
  · rintro ⟨_, hp, e⟩
    exact ⟨hp, e⟩
  · rintro ⟨hp, e⟩
    exact ⟨(), hp, e⟩

/-!
### 6.25  Opening a gate

If the guard p passes, the gate gives the singleton of the
child value. For each candidate member use Section 6.24 and
turn the equation around to match the membership test for a
singleton. To go back, supply the known activity proof. If p
fails, any member would supply the missing activity proof.
Consequently the value is empty.

A useful check on computations is that no active child can have
the same value as its parent. Otherwise the active slot and the
alleged equality would put the parent value in itself. We use
the irreflexivity of membership for ZFSet here. This conclusion
concerns values, whereas Section 6.21 proved well-foundedness of
the original syntax.
-/

theorem gate_on {A : X → Prop} {p : X} (hp : A p)
    (t : NameTree X) : value A (gate p t) = {value A t} := by
  apply ZFSet.ext
  intro z
  rw [gate_mem, ZFSet.mem_singleton]
  exact ⟨fun h => h.2.symm, fun h => ⟨hp, h.symm⟩⟩

theorem gate_off {A : X → Prop} {p : X} (hp : ¬ A p)
    (t : NameTree X) : value A (gate p t) = ∅ := by
  apply (ZFSet.eq_empty _).mpr
  intro z hz
  exact hp ((gate_mem A p t z).mp hz).1

theorem active_child_ne (A : X → Prop) (t : NameTree X)
    (i : slots t) (hi : A (labelAt t i)) :
    value A (childAt t i) ≠ value A t := by
  intro e
  exact ZFSet.mem_irrefl _ ((value_mem A t _).mpr ⟨i, hi, e⟩)

/-!
### 6.26  A commuting square for dense maps

Now return to a dense map of preorders. Start with a source
filter A and a source name. Along the first route, evaluate
immediately. Along the second, lift the filter and relabel the
name, then evaluate on the target. The two routes end at the
same set.

By Section 6.15 the second route evaluates the original tree
against the pullback of the lifted filter. For each source
condition, the recovery theorem of Chapter 5 identifies this
pulled-back test with membership in A. Propositional and
functional extensionality turn these pointwise equivalences
into equality of the two predicates. Substitute to finish.

Compare the loss of the odd test in Section 5.13. Here the
tree begins on the source side. We only have to recover the
answers at labels that came from that side.
-/

theorem lift_evaluation {j : Q → P} (h : DenseMap j)
    {A : Q → Prop} (ha : ForcingFilter A) (t : NameTree Q) :
    value (LiftFamily j A) (relabelName j t) = value A t := by
  have hr := ZFSet.sound (read_relabel j (LiftFamily j A) t)
  apply hr.trans
  have e : LiftFamily j A ∘ j = A := by
    funext c
    exact propext (recover_source h ha c)
  rw [e]
  rfl

/-!
### 6.27  A member disappears

Generalize Section 6.20 to arbitrary guards and set values. Consider a leaf behind an inner gate q, itself behind
an outer gate p. Under A let p pass and q fail. The inner value
is empty, so the empty set belongs to the outer value.

Now let B accept q. If the empty set belonged to the new outer
value, Section 6.24 would force the inner value to be empty.
Yet this inner value is the singleton of the empty set by
Section 6.25. Its member would then belong to the empty set, a
contradiction. The argument works whatever B does at p.

The difference occurs because the same slot can now contribute
a different set. In Section 6.28 we make the change using two
genuine filters ordered by inclusion.
-/

def nestedGate (p q : X) : NameTree X :=
  gate p (gate q (leaf X))

theorem lost_member {A B : X → Prop} {p q : X}
    (hp : A p) (hq : ¬ A q) (bq : B q) :
    (∅ : ZFSet.{0}) ∈ value A (nestedGate p q) ∧
    (∅ : ZFSet.{0}) ∉ value B (nestedGate p q) := by
  unfold nestedGate
  constructor
  · exact (gate_mem A p _ _).mpr ⟨hp, gate_off hq _⟩
  · intro hz
    have e := ((gate_mem B p _ _).mp hz).2
    rw [gate_on bq, blank_value] at e
    have hm : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) :=
      ZFSet.mem_singleton.mpr rfl
    rw [e] at hm
    exact ZFSet.notMem_empty _ hm

/-!
### 6.28  Exercise. Enlarging the filter

**Problem.** On the reversed natural order exhibit two filters,
one properly included in the other, and a name for which
inclusion fails after evaluation.

**Difficulty.** ★★★★

**Conceptual hint.** Which label can be newly accepted without
losing the outer gate of Section 6.27?

**Strategy.** Start at zero and pass to all natural numbers.
Check directedness in the reversed order.

**Solution.** The zero filter from Chapter 4 is contained in the
whole family and misses one. The whole family contains zero and
is closed under weakening. The sum of two numbers is at least
each in the ordinary order, hence refines both here. Use zero
outside and one inside the nested name. Section 6.27 gives a
member of the first value missing from the second. This refutes
the proposed inclusion.
-/

theorem increasing_filters :
    ForcingFilter atZero ∧ ForcingFilter (fun _ : OrderDual Nat => True) ∧
    (∀ p, atZero p → (fun _ : OrderDual Nat => True) p) ∧
    ¬ atZero (OrderDual.toDual 1) ∧
    ∃ t : NameTree (OrderDual Nat),
      ¬ value atZero t ⊆ value (fun _ => True) t := by
  refine ⟨zero_generic.1, ⟨⟨OrderDual.toDual 0, trivial⟩, ?_, ?_⟩,
    fun _ _ => trivial, Nat.succ_ne_zero 0, ?_⟩
  · exact fun _ _ _ _ => trivial
  · intro p q _ _
    let a := OrderDual.ofDual p
    let b := OrderDual.ofDual q
    exact ⟨OrderDual.toDual (a + b), trivial,
      Nat.le_add_right a b, Nat.le_add_left b a⟩
  · let p := OrderDual.toDual (0 : Nat)
    let q := OrderDual.toDual (1 : Nat)
    have h := lost_member (A := atZero) (B := fun _ => True)
      (p := p) (q := q) rfl (Nat.succ_ne_zero 0) trivial
    exact ⟨nestedGate p q, fun sub => h.2 (sub h.1)⟩

/-!
## 7. Check names and the generic object

### 7.1  Seeing the members of an old set

Can a name return an already specified set? To build one we
must see that set as a family of potential members. Mathlib
uses *pre-sets*. A pre-set consists of an index type and one
pre-set per index. Equivalent presentations represent the same
set in the quotient ZFSet. The constructor mk passes to this
quotient. The operation out chooses a representative.

For a family f indexed by J, the members of its quotient set
are exactly the sets represented by the entries of f. Choose a
representative w for the candidate z and rewrite z as its class.
Membership of the class of w amounts to pre-set membership.
By definition this gives an index and an equivalence between w
and that entry. Reverse the equivalence and pass to equality of
classes. Conversely, equality of classes gives equivalence of
representatives. Reverse it to witness membership.

The orientation matters because our valuation rule places the
family entry on the left side of the final equality.
-/

theorem family_mem (J : Type) (f : J → PSet.{0})
    (z : ZFSet.{0}) :
    z ∈ ZFSet.mk ⟨J, f⟩ ↔ ∃ i, ZFSet.mk (f i) = z := by
  obtain ⟨w, rfl⟩ : ∃ w : PSet.{0}, ZFSet.mk w = z :=
    ⟨z.out, ZFSet.mk_out z⟩
  rw [ZFSet.mk_mem_iff, PSet.mem_def]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, ZFSet.sound h.symm⟩
  · rintro ⟨i, h⟩
    exact ⟨i, (ZFSet.exact h).symm⟩

/-!
### 7.2  One label throughout the tree

Fix a label p. Keep the index type of each pre-set, turn every
entry into a child recursively and give every slot label p.
Call the resulting name the *constant tree* of the presentation.

Suppose A accepts p. We prove by induction on the pre-set that
the value of this tree is its quotient set. Compare members.
A witness on the tree side gives an index and an equality of
the child value to z. By the induction hypothesis the child value
is the class of the corresponding entry. Use that equality in
reverse to obtain the witness required by Section 7.1.

Conversely, an index witnessing membership in the quotient is
active because p passes. Compose the induction equality with
the given equality to z. This supplies every part of the tree
membership test. Extensionality completes the induction.
-/

def constantTree (p : X) : PSet.{0} → NameTree X
  | ⟨J, f⟩ =>
    guarded (fun _ : J => p) (fun i => constantTree p (f i))

theorem constant_value {A : X → Prop} {p : X} (hp : A p)
    (x : PSet.{0}) :
    value A (constantTree p x) = ZFSet.mk x := by
  induction x with
  | mk J f ih =>
    apply ZFSet.ext
    intro z
    rw [constantTree, value_mem, family_mem]
    constructor
    · rintro ⟨i, _, e⟩
      exact ⟨i, (ih i).symm.trans e⟩
    · rintro ⟨i, e⟩
      exact ⟨i, hp, (ih i).trans e⟩

/-!
### 7.3  The check name

The *check name* of x with guard p is the constant tree of the
chosen representative of x. Under any predicate accepting p,
Section 7.2 evaluates the tree to the class of the representative.
That class is x. The calculation works for any representative
whose class is x, even if the trees differ in shape.

The check operation with a fixed guard is injective as a map
to names. Given equal names, evaluate both with the predicate
that accepts every label. Substituting the evaluation formula
on both sides recovers equality of the original sets. We did
not need to find a directed family accepting every label.

Finally, under any single predicate accepting p, membership
between two evaluated check names agrees with membership
between the original sets. Replace the two values separately
by the sets they represent.
-/

noncomputable def checkName (p : X) (x : ZFSet.{0}) :
    NameTree X := constantTree p x.out

theorem check_eval {A : X → Prop} {p : X} (hp : A p)
    (x : ZFSet.{0}) : value A (checkName p x) = x := by
  rw [checkName, constant_value hp, ZFSet.mk_out]

theorem check_injective (p : X) :
    Function.Injective (checkName p) := by
  intro x y e
  have h := congrArg (value (fun _ => True)) e
  rwa [check_eval trivial, check_eval trivial] at h

theorem check_mem {A : X → Prop} {p : X} (hp : A p)
    (x y : ZFSet.{0}) :
    value A (checkName p x) ∈ value A (checkName p y) ↔ x ∈ y := by
  rw [check_eval hp, check_eval hp]

/-!
### 7.4  Exercise. A missing guard

**Problem.** Suppose p is rejected. Evaluate the check name of
an arbitrary x. Give a specific set for which the equation of
Section 7.3 fails.

**Difficulty.** ★★

**Conceptual hint.** Look first at the labels of the root. How
far down the tree must a membership witness travel?

**Strategy.** Expose the chosen representative as an indexed
family. For a counterexample use a set with a known member.

**Solution.** Each slot at the root has label p. A member of
the value would provide a proof of activity there, contradicting
rejection of p. Thus the value is empty for every x. Take x to
be the singleton of the empty set. Equality to the computed
value would put the empty set in itself, since it is a member
of that singleton. This is impossible.
-/

theorem check_inactive {A : X → Prop} {p : X} (hp : ¬ A p)
    (x : ZFSet.{0}) : value A (checkName p x) = ∅ := by
  unfold checkName
  cases x.out with
  | mk J f =>
    rw [constantTree]
    apply (ZFSet.eq_empty _).mpr
    intro z h
    obtain ⟨i, hi, _⟩ := (value_mem A _ z).mp h
    exact hp hi

theorem check_failure {A : X → Prop} {p : X} (hp : ¬ A p) :
    value A (checkName p {∅}) ≠ ({∅} : ZFSet.{0}) := by
  rw [check_inactive hp]
  intro e
  have h : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) :=
    ZFSet.mem_singleton.mpr rfl
  rw [← e] at h
  exact ZFSet.notMem_empty _ h

/-!
### 7.5  An alternative without a greatest condition

If a preorder has a greatest element p, every filter accepts it.
Indeed, choose a member q by nonemptiness and weaken along the
inequality from q to p. This explains the usual choice of guard
in the check name.

There is another construction. For each original slot make a
copy for every possible label, using the same recursively
transformed child for all these copies. Assume only that A
accepts some label p. We claim the value again represents the
original pre-set.

Induct on that pre-set. A witness has an original index and a
label. Forget the label and use the child equality in reverse
to obtain membership in the quotient. Conversely take an
original index and pair it with the fixed accepted p. This
copy is active. The induction hypothesis and the equation at
the original index identify its value with the requested
member. Apply extensionality.
-/

theorem greatest_active {A : P → Prop} (ha : ForcingFilter A)
    {p : P} (top : ∀ q, q ≤ p) : A p := by
  obtain ⟨q, hq⟩ := ha.1
  exact ha.2.1 p q hq (top q)

def everywhere (X : Type) : PSet.{0} → NameTree X
  | ⟨J, f⟩ =>
    guarded (S := J × X) Prod.snd
      (fun i => everywhere X (f i.1))

theorem everywhere_value {A : X → Prop} (h : ∃ p, A p)
    (x : PSet.{0}) :
    value A (everywhere X x) = ZFSet.mk x := by
  obtain ⟨p, hp⟩ := h
  induction x with
  | mk J f ih =>
    apply ZFSet.ext
    intro z
    rw [everywhere, value_mem, family_mem]
    constructor
    · rintro ⟨⟨i, _⟩, _, e⟩
      exact ⟨i, (ih i).symm.trans e⟩
    · rintro ⟨i, e⟩
      exact ⟨(i, p), hp, (ih i).trans e⟩

/-!
### 7.6  A set selected by conditions

Suppose each index i carries a proposed set, its *tag*, and a
label deciding whether this index contributes. We want a name
whose value consists of the tags of the active indices. Use
one slot per index. Give it the deciding label and use the
check name of its tag as child. All checks share a guard p.

Assume that p passes. A member z comes from an active slot.
By Section 7.3 its child evaluates to the tag. Reading this
equality backwards and composing with the witness equation
shows that the tag equals z. Conversely, an active index whose
tag equals z gives the same slot. First evaluate its check
name and then substitute the tag equality.

The guard protecting the representation of the tag is separate
from the label selecting the slot. The distinction will let
us represent the filter itself.
-/

noncomputable def namedSelection (p : X) (u : I → X)
    (tag : I → ZFSet.{0}) : NameTree X :=
  guarded u (fun i => checkName p (tag i))

theorem selection_mem {A : X → Prop} {p : X} (hp : A p)
    (u : I → X) (tag : I → ZFSet.{0}) (z : ZFSet.{0}) :
    z ∈ value A (namedSelection p u tag) ↔
      ∃ i, A (u i) ∧ tag i = z := by
  rw [value_mem]
  constructor
  · rintro ⟨i, hi, e⟩
    exact ⟨i, hi, (check_eval hp (tag i)).symm.trans e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨i, hi, (check_eval hp (tag i)).trans e⟩

/-!
### 7.7  The canonical name for a family

Use the label type itself as index type and label each slot
by its own index. With a fixed map assigning set tags to labels,
the resulting selection is the *generic name*. We want the
value to answer membership questions about the interpreting
family.

Suppose the common guard passes and the tag map is injective.
For any q, membership of its tag gives an accepted index a
with the same tag by Section 7.6. Injectivity forces a to be
q. Transferring acceptance along this equality proves that q
passes. If q passes, simply choose q and use reflexivity of
its tag equality.

This rule works for arbitrary predicates. The word generic
describes the intended application. Meeting dense sets will
require a further argument in Section 7.9.
-/

noncomputable def genericName (p : X) (tag : X → ZFSet.{0}) :=
  namedSelection p id tag

theorem read_generic {A : X → Prop} {p : X} (hp : A p)
    {tag : X → ZFSet.{0}} (inj : Function.Injective tag)
    (q : X) : tag q ∈ value A (genericName p tag) ↔ A q := by
  rw [genericName, selection_mem hp]
  constructor
  · rintro ⟨a, ha, e⟩
    exact inj e ▸ (show A a from ha)
  · exact fun h => ⟨q, h, rfl⟩

/-!
### 7.8  Exercise. Losing the identity of a condition

**Problem.** Show how tag collisions can produce a false positive
even for the zero filter. Then prove that with injective tags,
two families accepting the common guard and yielding equal
values agree everywhere.

**Difficulty.** ★★★

**Conceptual hint.** Equality of tags and equality of indices
play different roles in Section 7.7.

**Strategy.** Give every index the empty tag. For the second
part test the two values at the tag of an arbitrary q.

**Solution.** Use zero as guard. The tag of one occurs because
the accepted index zero has that very tag. But one fails the
zero test. For injective tags rewrite acceptance in the first
family as tag membership. Substitute the equality of the values
and apply the reading rule for the second family. The resulting
equivalence at each q gives equality of predicates by
extensionality.
-/

theorem tag_collision :
    ∃ t : OrderDual Nat → ZFSet.{0},
      t (OrderDual.toDual 1) ∈ value atZero
        (genericName (OrderDual.toDual 0) t) ∧
      ¬ atZero (OrderDual.toDual 1) := by
  refine ⟨fun _ => ∅, ?_, Nat.succ_ne_zero 0⟩
  have h : atZero (OrderDual.toDual 0) := rfl
  rw [genericName, selection_mem h]
  exact ⟨OrderDual.toDual 0, h, rfl⟩

theorem distinguish_filters {A B : X → Prop} {p : X}
    (ha : A p) (hb : B p)
    {tag : X → ZFSet.{0}} (inj : Function.Injective tag)
    (e : value A (genericName p tag) =
      value B (genericName p tag)) : A = B := by
  funext q
  apply propext
  rw [← read_generic ha inj q, e, read_generic hb inj q]

/-!
### 7.9  Realizing the generic name

Given a set z, its *decoded family* accepts q just when the
tag of q belongs to z. Suppose the preorder has a greatest
condition p and the tags are injective. For any externally
encodable list of tests and starting condition r, we can
simultaneously obtain a filter through r meeting every dense
entry and recover that very filter by decoding its generic
name evaluated with guard p.

Use the coded existence result of Chapter 4 with the given
list and r. Keep the resulting filter, its membership witness
and all of its hits. Only the decoding equation remains.
Evaluate the two predicates at an arbitrary q. Section 7.5
gives acceptance of p. Section 7.7 now identifies tag
membership with acceptance of q. Apply extensionality.

The filter is constructed externally. There is still a separate
question of which names belong to a particular ground model.
-/

def decodedFamily (tag : X → ZFSet.{0}) (z : ZFSet.{0}) :
    X → Prop := fun q => tag q ∈ z

theorem generic_realization [Encodable I] (p : P)
    (top : ∀ q, q ≤ p) {tag : P → ZFSet.{0}}
    (inj : Function.Injective tag) (V : I → Set P) (r : P) :
    ∃ A, ForcingFilter A ∧ A r ∧
      decodedFamily tag (value A (genericName p tag)) = A ∧
      ∀ i, DenseBelow (V i) → Meets A (V i) := by
  obtain ⟨A, ha, hr, hits⟩ := generic_for_codes V r
  refine ⟨A, ha, hr, ?_, hits⟩
  funext q
  exact propext (read_generic (greatest_active ha top) inj q)

/-!
### 7.10  Building a supply of distinct tags

Use the empty set for zero and the singleton of the preceding
tag for each successor. These are nested singleton codes.
We will use only their equality test.

A successor tag has the preceding tag as a member by the
singleton rule. Equality to the empty set would make that
member an element of the empty set. Hence no successor tag
is the zero tag.

To show injectivity, induct on the first number and keep the
second arbitrary. At zero, a second zero gives the goal and a
successor contradicts the preceding observation after reversing
the equality. At a successor, a second zero gives the same
contradiction directly. For two successors, remove one singleton
on each side using injectivity of the singleton operation. The
induction hypothesis identifies the predecessors. Applying the
successor operation to their equality finishes the argument.
-/

noncomputable def numeral : Nat → ZFSet.{0}
  | 0 => ∅
  | n + 1 => {numeral n}

theorem numeral_nonzero (n : Nat) : numeral (n+1) ≠ ∅ := by
  intro e
  have h : numeral n ∈ numeral (n+1) := by
    rw [numeral]
    exact ZFSet.mem_singleton.mpr rfl
  rw [e] at h
  exact ZFSet.notMem_empty _ h

theorem numeral_injective : Function.Injective numeral := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b => exact False.elim (numeral_nonzero b h.symm)
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact False.elim (numeral_nonzero a h)
    | succ b =>
      rw [numeral, numeral, ZFSet.singleton_inj] at h
      exact congrArg Nat.succ (ih h)

/-!
### 7.11  From encodings to sets

Suppose the conditions have an encoding by natural numbers
with a decoder that returns each condition when applied to
its code. Compose the encoding with the nested singletons of
Section 7.10. This supplies a particular set tag for every
condition.

Equality of the resulting sets first gives equality of the
natural numbers by injectivity of the numeral construction.
The encoding is injective by its decoding law, as recorded
in Mathlib. Applying this second injectivity gives equality
of the conditions.

Consequently, in a filter on an encodable preorder with a
greatest condition, one may take this specific tag function
in the generic name. Use the greatest condition as guard.
Section 7.5 verifies the guard and Section 7.7 then reads
acceptance from membership with no tag hypothesis left to
discharge.
-/

noncomputable def codeTag [Encodable X] (q : X) :=
  numeral (Encodable.encode q)

theorem codeTag_injective [Encodable X] :
    Function.Injective (codeTag (X := X)) := by
  intro a b h
  exact Encodable.encode_injective (numeral_injective h)

theorem read_encoded [Encodable P] {A : P → Prop}
    (ha : ForcingFilter A) {p : P} (top : ∀ q, q ≤ p) (q : P) :
    codeTag q ∈ value A (genericName p codeTag) ↔ A q :=
  read_generic (greatest_active ha top) codeTag_injective q

/-!
### 7.12  A name for the positions that are on

We return to the binary strings of Chapter 1. We want the
positions of the on switches as a set of numerals. A *bit slot*
is a pair consisting of a position and a finite record, with
evidence that the record forces true at that position. Use
the record as its label, the numeral of the position as its
tag and the empty record as the common guard.

Suppose A accepts the empty record. A member equal to numeral n
comes from some pair at position k with an accepted record.
Section 7.6 gives equality of the two numerals. Injectivity
gives equality of the positions, so the record forces true at
n. Conversely, package any accepted record forcing true at n
with n and the forcing proof. This gives an active index whose
tag is exactly the required numeral.
-/

abbrev BitSlot := {s : Nat × Condition // ForcesBit s.2 s.1 true}

noncomputable def onesName : NameTree Condition :=
  namedSelection [] (fun s : BitSlot => s.val.2)
    (fun s => numeral s.val.1)

theorem ones_test {A : Condition → Prop} (h : A []) (n : Nat) :
    numeral n ∈ value A onesName ↔
      ∃ p, A p ∧ ForcesBit p n true := by
  rw [onesName, selection_mem h]
  constructor
  · rintro ⟨⟨⟨k, p⟩, d⟩, hp, e⟩
    have hk : k = n := numeral_injective e
    subst k
    exact ⟨p, hp, d⟩
  · rintro ⟨p, hp, d⟩
    exact ⟨⟨(n, p), d⟩, hp, rfl⟩

/-!
### 7.13  Reading a single bit

Fix a branch x. Its observation through n is the list formed
from its first n plus one coordinates. Looking up position i
within that list returns the defining value at i. The list
therefore fits x. Its length is n plus one, so it displays n.

Evaluate the name from Section 7.12 using all records fitting
x. The empty record fits, so the selection rule applies. A
witness to membership of numeral n is a fitting record
forcing true there. Apply the forcing assertion to x itself.

Conversely, assume x is on there. Take the observation through
n. By Section 1.9 some bit is forced at n since the observation
is long enough. Its fit with x identifies this bit with the
actual bit of x, which is true. Substituting gives the required
record and forcing proof.
-/

def observe (x : Branch) (n : Nat) : Condition :=
  List.ofFn (fun i : Fin (n+1) => x i.val)

theorem observe_spec (x : Branch) (n : Nat) :
    Fits x (observe x n) ∧ n < (observe x n).length := by
  constructor
  · intro i hi
    simp only [observe, List.getElem_ofFn]
  · simp [observe]

theorem bit_read (x : Branch) (n : Nat) :
    numeral n ∈ value (Fits x) onesName ↔ x n = true := by
  rw [ones_test (fits_empty x)]
  constructor
  · rintro ⟨p, hp, h⟩
    exact h x hp
  · intro e
    obtain ⟨hp, hl⟩ := observe_spec x n
    obtain ⟨b, hb⟩ := (some_decision _ n).mpr hl
    have h : b = true := (hb x hp).symm.trans e
    exact ⟨observe x n, hp, h ▸ hb⟩

/-!
### 7.14  Exercise. A left inverse

**Problem.** Recover a branch from its evaluated set of on
positions. Deduce that equal values of the name on two branches
force the branches to coincide.

**Difficulty.** ★★★

**Conceptual hint.** Define the decoder even on sets that you
do not know how to obtain from a branch.

**Strategy.** At position n, decide membership of its numeral
using classical logic. Compare the resulting bit with each of
the two possible original bits.

**Solution.** Assign true when the numeral belongs and false
otherwise. By Section 7.13 a false bit gives a failed membership
test and a true bit gives a successful one. In either case
decoding returns the bit we began with. Function extensionality
recovers the branch. To compare two branches, write the first
as the decoding of its value, replace this value by the second
one, then cancel decoding against evaluation again.
-/

noncomputable def decodeBits (z : ZFSet.{0}) : Branch := by
  classical
  exact fun n => decide (numeral n ∈ z)

theorem read_back (x : Branch) :
    decodeBits (value (Fits x) onesName) = x := by
  funext n
  cases h : x n <;> simp [decodeBits, bit_read, h]

theorem different_sets {x y : Branch}
    (h : value (Fits x) onesName = value (Fits y) onesName) :
    x = y := by
  rw [← read_back x, h, read_back y]

/-!
### 7.15  Exercise. Avoiding an arbitrary list of sets

**Problem.** Through a prescribed finite record find a branch
whose evaluated name differs from every set on a given sequence.
Also identify the decoding for an unbounded filter of records.

**Difficulty.** ★★★★

**Conceptual hint.** The listed sets may contain objects other
than our tags. We need only an implication from equality.

**Strategy.** Apply the escape theorem to the decoded list.
For the filter use Section 3.4.

**Solution.** Decode every listed set and choose a branch through
the record missing all these branches. If its value equalled
entry n, decoding would identify it with decoded entry n by
Section 7.14, a contradiction. For the filter, Section 3.4 gives
pointwise equivalence with fitting the recovered branch. Turn
this into predicate equality, substitute in the evaluated name
and apply the left inverse. Both arguments concern external
families. Neither asserts that the list exhausts a universe of
sets.
-/

theorem escape_sets (Z : Nat → ZFSet.{0}) (p : Condition) :
    ∃ x, Fits x p ∧ ∀ n, value (Fits x) onesName ≠ Z n := by
  obtain ⟨x, hp, fresh⟩ := escape (fun n => decodeBits (Z n)) p
  refine ⟨x, hp, ?_⟩
  intro n e
  apply fresh n
  rw [← e, read_back]

theorem recover_ones (hg : IsFilter G) (h : UnboundedLength G) :
    decodeBits (value G onesName) = recover h := by
  have eq : G = Fits (recover h) := by
    funext p
    exact propext (recover_exact hg h p)
  exact (congrArg (fun A => decodeBits (value A onesName)) eq).trans
    (read_back _)

/-!
## 8. Atomic forcing

### 8.1  What does a condition guarantee?

So far we have evaluated a name only after choosing a family.
We now ask what a condition can guarantee before that choice.
There are two atomic questions. Does one name denote a member
of another? Do two names denote the same set? The answer to
each will call on the other at a simpler pair of names.

A *pair* is ordered. Say that a pair descends from a given pair
when we replace one coordinate by a direct child and optionally
exchange the two resulting coordinates. These two choices give
the four alternatives in the definition.

Exchanging the output preserves descent. A left replacement
without exchange becomes an exchanged left replacement.
A right replacement behaves the same way. An exchange that
was already present is cancelled, leaving the corresponding
ordinary replacement. This observation will explain the last
recursive call in Section 8.6.
-/

abbrev NamePair (X : Type) := NameTree X × NameTree X

def Descends (v w : NamePair X) : Prop :=
  (Subname v.1 w.1 ∧ v.2 = w.2) ∨
  (v.1 = w.1 ∧ Subname v.2 w.2) ∨
  (Subname v.1 w.2 ∧ v.2 = w.1) ∨
  (v.1 = w.2 ∧ Subname v.2 w.1)

theorem descends_swap {v w : NamePair X} (h : Descends v w) :
    Descends v.swap w := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
  · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
  · exact Or.inl ⟨h.2, h.1⟩

/-!
### 8.2  The induction hypothesis must face both ways

To establish termination, call two names *ready* if their
pair is accessible for descent in both orientations. This
strengthening lets us use an induction hypothesis even after
the arguments of the next problem change places.

Assume that every direct child of s is ready with t and that
s is ready with each direct child of t. We first prove
accessibility of the pair in the displayed order. Fix any
predecessor. In the first two alternatives it has a new left
or right child, so take the forward component of the respective
hypothesis. In the third alternative the child of t is now on
the left. Use the reverse component of readiness for s and
that child. In the last alternative use the reverse component
for a child of s and t.

These are precisely the predecessor proofs required to construct
an accessibility proof at the parent.
-/

def ReadyPair (s t : NameTree X) : Prop :=
  Acc Descends (s, t) ∧ Acc Descends (t, s)

theorem acc_pair (s t : NameTree X)
    (left : ∀ a, Subname a s → ReadyPair a t)
    (right : ∀ b, Subname b t → ReadyPair s b) :
    Acc Descends (s, t) := by
  constructor
  rintro ⟨a, b⟩ h
  change (Subname a s ∧ b = t) ∨
    (a = s ∧ Subname b t) ∨
    (Subname a t ∧ b = s) ∨
    (a = t ∧ Subname b s) at h
  rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩
  · exact (left a h).1
  · exact (right b h).1
  · exact (right a h).2
  · exact (left b h).2

/-!
### 8.3  Two nested inductions

With the hypotheses of Section 8.2, we also obtain accessibility
in reverse order. Apply the same result with the roles of the
two names exchanged. A child of t now needs readiness with s.
Exchange the two components of the old right hypothesis. Use
the old left hypothesis in reverse for a child of s. Together
the two conclusions give readiness.

Now induct on s while keeping t arbitrary. The outer induction
hypothesis gives readiness of every child of s with every
second argument. Fix t and induct on it. The inner hypothesis
gives readiness of s with every child of t. Apply the preceding
step, specializing the outer hypothesis to this t.

Every pair is therefore ready, and its first component of
readiness supplies accessibility. This proves well-foundedness
without assigning a finite height to the trees.
-/

theorem ready_step (s t : NameTree X)
    (left : ∀ a, Subname a s → ReadyPair a t)
    (right : ∀ b, Subname b t → ReadyPair s b) :
    ReadyPair s t := by
  refine ⟨acc_pair s t left right, acc_pair t s ?_ ?_⟩
  · intro b h
    exact And.symm (right b h)
  · intro a h
    exact And.symm (left a h)

theorem pair_wf (X : Type) :
    WellFounded (Descends (X := X)) := by
  have aux : ∀ s t : NameTree X, ReadyPair s t := by
    intro s
    induction s using (subname_wf X).induction with
    | h s left =>
      intro t
      induction t using (subname_wf X).induction with
      | h t right =>
        exact ready_step s t (fun a h => left a h t) right
  constructor
  rintro ⟨s, t⟩
  exact (aux s t).1

/-!
### 8.4  Exercise. What must decrease?

**Problem.** Show that allowing exchange alone as a recursive
step destroys well-foundedness. Then justify the two ordinary
child steps of Section 8.1.

**Difficulty.** ★★★

**Conceptual hint.** Try exchanging the entries of a pair
on the diagonal.

**Strategy.** Use a leaf twice, even if the label type is
empty. For the positive claims, supply the slot as witness of
direct descent.

**Solution.** The pair of two leaves equals its own exchange.
Induct along the supposed well-founded relation. Any pair
fixed by exchange is its own predecessor. Applying the induction
hypothesis to that same pair and equality gives a contradiction.
Use the leaf pair to finish. For an ordinary
left step, the chosen slot witnesses that the new first entry
is a child and the second entry stays equal to itself. This
is the first alternative of descent. For an ordinary right
step place reflexivity first and supply the slot in the second
alternative.
-/

theorem exchange_only_fails (X : Type) :
    ¬ WellFounded (fun v w : NamePair X => v = w.swap) := by
  intro h
  let a := leaf X
  have loop : (a, a) = (a, a).swap := rfl
  have bad : ∀ t : NamePair X, t = t.swap → False := by
    intro t
    induction t using h.induction with
    | h u ih => exact fun e => ih u e e
  exact bad (a, a) loop

theorem child_left (s t : NameTree X) (i : slots s) :
    Descends (childAt s i, t) (s, t) :=
  Or.inl ⟨⟨i, rfl⟩, rfl⟩

theorem child_right (s t : NameTree X) (i : slots t) :
    Descends (s, childAt t i) (s, t) :=
  Or.inr (Or.inl ⟨rfl, ⟨i, rfl⟩⟩)

/-!
### 8.5  Membership needs a dense supply of witnesses

We will compute two predicates of a condition at each pair.
In order, the answers concern membership and equality. Imagine
that we already know these two predicates for every descending
pair. The parameter called prev supplies those earlier answers.
A use of prev must include a descent proof.

Here is the proposed membership test at p for the pair s and t.
Take any q stronger than or equal to p. We must be able to
strengthen q to some r and find a slot i of t such that r
is below its label and the equality answer at r identifies s
with this child of t.

The slot may depend on q. Only the comparison of s with the
chosen child needs a recursive answer. Section 8.4 justifies
this step on the right, and we take the second predicate at
that pair. Section 8.16 will show why the strengthening to r
matters even for a single slot.
-/

abbrev Answers (P : Type) := (P → Prop) × (P → Prop)

def memberStep (w : NamePair P)
    (prev : ∀ v, Descends v w → Answers P) (p : P) : Prop :=
  ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i : slots w.2,
    r ≤ labelAt w.2 i ∧
    (prev (w.1, childAt w.2 i) (child_right w.1 w.2 i)).2 r

/-!
### 8.6  Equality compares potential members

To compare s with t at p, test each slot of s at every q
below both p and the slot label. Require the child to be
forced into t there. Impose the corresponding requirement from
t to s as well. If the two bounds have no common refinement,
that particular slot imposes no demand.

For the first test use the membership answer at the pair
consisting of a child of s and t. For the other direction
take a right step and then exchange its result. Section 8.1
licenses the exchange because we already descended.

The two step functions now form one recursive operation. Use
well-founded recursion on pairs from Section 8.3, returning
the membership test first and the equality test second.
This defines the two predicates simultaneously. Their
relationship with evaluation will require a hypothesis on
which dense tests the interpreting filter meets.
-/

def equalStep (w : NamePair P)
    (prev : ∀ v, Descends v w → Answers P) (p : P) : Prop :=
  (∀ i : slots w.1, ∀ q, q ≤ p → q ≤ labelAt w.1 i →
    (prev (childAt w.1 i, w.2) (child_left w.1 w.2 i)).1 q) ∧
  (∀ i : slots w.2, ∀ q, q ≤ p → q ≤ labelAt w.2 i →
    (prev (childAt w.2 i, w.1)
      (descends_swap (child_right w.1 w.2 i))).1 q)

noncomputable def atomic (w : NamePair P) : Answers P :=
  (pair_wf P).fix (C := fun _ => Answers P)
    (fun u prev => (memberStep u prev, equalStep u prev)) w

/-!
### 8.7  Recovering the membership equation

Write ForcedMem for the first answer evaluated at p and
ForcedEq for the second. Throughout this chapter they refer
to the recursive operation just defined. Equality of tree
expressions and equality after evaluation at a particular
family are separate questions.

The membership equation states that every q below p admits
an r below q together with a slot of the right tree whose
label is weakened from r and whose child is forced equal
to the left tree at r.

To prove this equivalence unfold the first projection and
the recursive operation. The defining equation of a
well-founded fixed point replaces each call on a smaller
pair by the fixed point at that pair. The first projection
is now the step from Section 8.5. Its use of the second
projection is exactly ForcedEq. Both sides therefore agree
by definition after this one unfolding.
-/

noncomputable def ForcedMem (p : P) (s t : NameTree P) : Prop :=
  (atomic (s, t)).1 p

noncomputable def ForcedEq (p : P) (s t : NameTree P) : Prop :=
  (atomic (s, t)).2 p

theorem mem_clause (p : P) (s t : NameTree P) :
    ForcedMem p s t ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ i : slots t,
        r ≤ labelAt t i ∧ ForcedEq r s (childAt t i) := by
  unfold ForcedMem atomic
  rw [WellFounded.fix_eq]
  rfl

/-!
### 8.8  Exercise. Symmetry before reflexivity

**Problem.** Derive the equation for ForcedEq. Prove that
forced equality is symmetric without first proving reflexivity.

**Difficulty.** ★★

**Conceptual hint.** The two directions of comparison are
stored side by side.

**Strategy.** Unfold the fixed point on the second projection
only once. Compare the result after interchanging s and t.

**Solution.** The fixed point equation turns its second
projection into the test of Section 8.6. Each recursive first
projection is forced membership of a child in the opposite
tree. Thus the equation is a conjunction of two universal
statements. After exchanging s and t the first statement
becomes the second and the second becomes the first.
Interchange the two proofs and fold the equation back up.
There is no recursive appeal to symmetry.
-/

theorem eq_clause (p : P) (s t : NameTree P) :
    ForcedEq p s t ↔
      (∀ i : slots s, ∀ q, q ≤ p → q ≤ labelAt s i →
        ForcedMem q (childAt s i) t) ∧
      (∀ i : slots t, ∀ q, q ≤ p → q ≤ labelAt t i →
        ForcedMem q (childAt t i) s) := by
  unfold ForcedEq atomic
  rw [WellFounded.fix_eq]
  rfl

theorem forced_symm {p : P} {s t : NameTree P}
    (h : ForcedEq p s t) : ForcedEq p t s := by
  rw [eq_clause] at h ⊢
  exact h.symm

/-!
### 8.9  Information persists

A stronger condition inherits both atomic assertions. Suppose
first that p forces membership and q is below p. For any r
below q, transitivity puts r below p. Ask the original
membership clause for its answer at r. Its refinement, slot
and equality proof are already the required witnesses at q.

For forced equality, fix a slot on the left and a condition
r below both q and its label. Compose its inequality to q
with the bound of q by p. Keep the inequality to the slot
label unchanged. The first half of the original equality
clause now gives the required membership assertion. For a
slot on the right repeat the same composition and use the
second half.

The proofs restrict the range of a universal quantifier.
No induction on the pair is needed again here.
-/

theorem mem_persistent {p q : P} {s t : NameTree P}
    (h : ForcedMem p s t) (e : q ≤ p) : ForcedMem q s t := by
  rw [mem_clause] at h ⊢
  exact fun r hr => h r (le_trans hr e)

theorem eq_persistent {p q : P} {s t : NameTree P}
    (h : ForcedEq p s t) (e : q ≤ p) : ForcedEq q s t := by
  rw [eq_clause] at h ⊢
  exact ⟨fun i r hr => h.1 i r (le_trans hr e),
    fun i r hr => h.2 i r (le_trans hr e)⟩

/-!
### 8.10  Exercise. Is dense membership enough?

**Problem.** Show that p forces membership exactly when the
conditions forcing that membership are dense below p.

**Difficulty.** ★★★

**Conceptual hint.** Density supplies an intermediate condition.
The defining clause still asks for an actual slot.

**Strategy.** Apply the membership clause at the intermediate
condition to that very condition.

**Solution.** Given q below p, find r below q forcing the
membership by local density. Test the membership clause at
r using reflexivity. It gives u below r and the required
slot, label bound and forced equality. Transitivity places
u below q. These witnesses prove the original assertion at p.
Conversely, if p forces membership then every q below p does
as well by Section 8.9. For density at q use q itself and
reflexivity.
-/

theorem mem_closure {p : P} {s t : NameTree P}
    (h : LocalDense p {q | ForcedMem q s t}) :
    ForcedMem p s t := by
  apply (mem_clause p s t).mpr
  intro q hq
  obtain ⟨r, hr, er⟩ := h q hq
  obtain ⟨u, hu, i, hi, he⟩ :=
    (mem_clause r s t).mp hr r le_rfl
  exact ⟨u, le_trans hu er, i, hi, he⟩

theorem mem_dense_iff (p : P) (s t : NameTree P) :
    LocalDense p {q | ForcedMem q s t} ↔ ForcedMem p s t := by
  refine ⟨mem_closure, ?_⟩
  intro h q hq
  exact ⟨q, mem_persistent h hq, le_rfl⟩

/-!
### 8.11  Dense equality suffices too

Suppose conditions forcing equality of s and t are dense
below p. Take a slot of s and q below p and its label.
We need forced membership at q. Section 8.10 reduces this
to finding such membership densely below q.

Given r below q, first compose the inequalities to see that
r lies below p. Choose u below r forcing equality. It is
still below the original slot label by two applications of
transitivity. Use the first half of the equality clause at
u, testing it at u itself. This proves the required membership
at a condition below r.

For a slot of t perform the same refinement through r to u.
This time use the second half of the equality clause with
the inherited bound on the label of t. Membership closure
again finishes the argument. Both halves give equality at p.
-/

theorem eq_closure {p : P} {s t : NameTree P}
    (h : LocalDense p {q | ForcedEq q s t}) :
    ForcedEq p s t := by
  apply (eq_clause p s t).mpr
  constructor
  · intro i q hq hi
    apply mem_closure
    intro r hr
    obtain ⟨u, hu, eu⟩ := h r (le_trans hr hq)
    have hslot := (eq_clause u s t).mp hu
    exact ⟨u, hslot.1 i u le_rfl
      (le_trans eu (le_trans hr hi)), eu⟩
  · intro i q hq hi
    apply mem_closure
    intro r hr
    obtain ⟨u, hu, eu⟩ := h r (le_trans hr hq)
    have hslot := (eq_clause u s t).mp hu
    exact ⟨u, hslot.2 i u le_rfl
      (le_trans eu (le_trans hr hi)), eu⟩

/-!
### 8.12  Reflexivity and the child rule

Suppose p lies below the label of a slot of t and forces s
equal to the child there. Then p forces s into t. For any
q below p use q as its own refinement and retain the same
slot. The label bound follows by transitivity and equality
persists by Section 8.9.

We can now prove forced reflexivity by induction on a single
tree. Keep the condition arbitrary. For either half of the
equality clause choose an index and a condition q below p
and the slot label. By induction the child is forced equal
to itself at q. The preceding argument puts it into the
parent at q, discharging that half. Both halves use exactly
the same witnesses.

Finally take s to be the indicated child in the first
argument and apply reflexivity at p. The label bound alone
now gives forced membership of that child.
-/

theorem slot_witness {p : P} {s t : NameTree P}
    (i : slots t) (active : p ≤ labelAt t i)
    (he : ForcedEq p s (childAt t i)) : ForcedMem p s t := by
  apply (mem_clause p s t).mpr
  intro q hq
  exact ⟨q, le_rfl, i, le_trans hq active,
    eq_persistent he hq⟩

theorem forced_refl (s : NameTree P) (p : P) :
    ForcedEq p s s := by
  induction s using name_induction generalizing p with
  | step J u f ih =>
    apply (eq_clause _ _ _).mpr
    constructor
    · exact fun i q _ h => slot_witness i h (ih i q)
    · exact fun i q _ h => slot_witness i h (ih i q)

theorem forced_child (t : NameTree P) (i : slots t)
    {p : P} (h : p ≤ labelAt t i) : ForcedMem p (childAt t i) t :=
  slot_witness i h (forced_refl _ _)

/-!
### 8.13  Exercise. When is a name forced empty?

**Problem.** Rule out forced membership in the leaf. Then
characterize forced equality to the leaf by incompatibility
of labels with p.

**Difficulty.** ★★★

**Conceptual hint.** To activate a slot in the equality clause,
one condition must satisfy two bounds.

**Strategy.** Apply membership at p to p itself. For the
converse equality proof consider each direction separately.

**Solution.** A membership witness would supply a slot of the
leaf, an element of the empty type. If equality with the leaf
were forced and some label had a common refinement q with p,
the first half of the equality clause would force a member of
the leaf at q. This is impossible. Conversely, if every label
is incompatible with p then any proposed two bounds in the
first half contradict that hypothesis. The other half has no
slots to test. Hence the equality is forced.
-/

theorem empty_target (p : P) (s : NameTree P) :
    ¬ ForcedMem p s (leaf P) := by
  intro h
  obtain ⟨_, _, i, _, _⟩ :=
    (mem_clause _ _ _).mp h p le_rfl
  exact Empty.elim i

theorem forced_empty_iff (p : P) (t : NameTree P) :
    ForcedEq p t (leaf P) ↔
      ∀ i : slots t, ¬ Joint p (labelAt t i) := by
  rw [eq_clause]
  constructor
  · rintro ⟨h, _⟩ i ⟨q, hq, hi⟩
    exact empty_target q _ (h i q hq hi)
  · intro h
    constructor
    · exact fun i q hq hi => False.elim (h i ⟨q, hq, hi⟩)
    · exact fun i => Empty.elim i

/-!
### 8.14  A gate under an active label

A gate is forced empty at p precisely when p and the guard
are incompatible. Section 8.13 quantifies over one slot in
this case. To pass from the universal statement to the
guard test, use that slot. In reverse ignore the slot number.

Now assume p lies below the guard a. Forced membership of s
in the gate on t is equivalent to forced equality of s and
t at p. In the forward direction choose any q below p. The
membership clause gives a refinement r forcing equality with
the only child, namely t. These equalities are dense below
p, so Section 8.11 brings equality back to p.

In reverse, the guard bound and the forced equality are
exactly what the slot witness argument of Section 8.12
requires.
-/

theorem gate_empty_iff (p a : P) (s : NameTree P) :
    ForcedEq p (gate a s) (leaf P) ↔ ¬ Joint p a := by
  rw [forced_empty_iff]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem gate_mem_iff (p a : P) (s t : NameTree P)
    (ha : p ≤ a) : ForcedMem p s (gate a t) ↔ ForcedEq p s t := by
  constructor
  · intro h
    apply eq_closure
    intro q hq
    obtain ⟨r, hr, _, _, he⟩ := (mem_clause _ _ _).mp h q hq
    exact ⟨r, he, hr⟩
  · exact fun h => slot_witness (t := gate a t) () ha h

/-!
### 8.15  Exercise. Cancel two active gates

**Problem.** Suppose p is below both guards. Prove that
forced equality of the gates at p is equivalent to forced
equality of their children there.

**Difficulty.** ★★★★

**Conceptual hint.** Use membership in the opposite gate to
compare two children.

**Strategy.** For necessity test a slot already at p. For
sufficiency work at the arbitrary q supplied by the equality
clause.

**Solution.** Test the left slot at p. Its child is forced
into the right gate. The active right guard and Section 8.14
give equality of the children. Conversely, at q below p the
right guard is still active and equality persists. Apply the
gate membership rule to put the left child into the right
gate. For the reverse comparison use the inherited left
guard bound and persist the symmetric equality. These are
the two halves of the gate equality clause.
-/

theorem active_gates_iff (p a b : P) (s t : NameTree P)
    (ha : p ≤ a) (hb : p ≤ b) :
    ForcedEq p (gate a s) (gate b t) ↔ ForcedEq p s t := by
  rw [eq_clause]
  constructor
  · intro h
    exact (gate_mem_iff p b s t hb).mp (h.1 () p le_rfl ha)
  · intro he
    constructor
    · intro _ q hq _
      exact (gate_mem_iff q b s t (le_trans hq hb)).mpr
        (eq_persistent he hq)
    · intro _ q hq _
      exact (gate_mem_iff q a t s (le_trans hq ha)).mpr
        (eq_persistent (forced_symm he) hq)

/-!
### 8.16  A reachable guard

What if we want to put t into its own gate when p does not
yet lie below the guard? Say the guard is *reachable below*
p if every q below p has a common refinement with the guard.
Then p forces t into the gate exactly when the guard is
reachable below p.

In the forward direction, test membership at q. A refinement
r must be below q and the label of the unique slot. Those
two inequalities alone supply the joint refinement.

Conversely, choose a joint refinement r of the given q and
the guard. The sole slot has child t. The last part of the
membership witness consequently asks for forced equality of
t with itself at r. Section 8.12 supplies it. We never
needed the guard bound to hold at p itself.
-/

def ReachableBelow (p a : P) : Prop :=
  ∀ q, q ≤ p → Joint q a

theorem gate_self_iff (p a : P) (t : NameTree P) :
    ForcedMem p t (gate a t) ↔ ReachableBelow p a := by
  rw [mem_clause]
  constructor
  · intro h q hq
    obtain ⟨r, hr, _, e, _⟩ := h q hq
    exact ⟨r, hr, e⟩
  · intro h q hq
    obtain ⟨r, hr, e⟩ := h q hq
    exact ⟨r, hr, (), e, forced_refl t r⟩

/-!
### 8.17  Exercise. A filter that reads the wrong answer

**Problem.** Find a condition forcing a membership assertion
and a filter containing that condition whose evaluation
violates the assertion.

**Difficulty.** ★★★★

**Conceptual hint.** Consider the filter that stops at zero
in the reversed natural order.

**Strategy.** Use one as guard. Compare reachability below
zero with actual acceptance of the guard.

**Solution.** Any n in the reversed order can be strengthened
to its successor, which also lies below one. Thus one is
reachable below zero, even though zero itself is not below
one. By Section 8.16 zero forces the leaf into its gate
guarded by one. The zero filter contains zero but rejects
one. Membership after evaluation of the gate would require
acceptance of one, a contradiction. This identifies a
missing requirement on the interpreting family.
-/

theorem delayed_guard :
    ReachableBelow (OrderDual.toDual (0 : Nat))
      (OrderDual.toDual 1) ∧
    ¬ OrderDual.toDual (0 : Nat) ≤ OrderDual.toDual 1 := by
  constructor
  · intro q _
    let n := OrderDual.ofDual q
    exact ⟨OrderDual.toDual (n + 1), Nat.le_succ n,
      Nat.succ_pos n⟩
  · exact Nat.not_succ_le_zero 0

theorem insufficient_filter :
    ∃ (s t : NameTree (OrderDual Nat)) (p : OrderDual Nat),
      ForcingFilter atZero ∧ atZero p ∧ ForcedMem p s t ∧
      value atZero s ∉ value atZero t := by
  let a := OrderDual.toDual (1 : Nat)
  let s := leaf (OrderDual Nat)
  refine ⟨s, gate a s, OrderDual.toDual 0, zero_generic.1,
    rfl, (gate_self_iff _ _ _).mpr delayed_guard.1, ?_⟩
  intro h
  have ha := ((gate_mem atZero a s _).mp h).1
  exact Nat.succ_ne_zero 0 ha

/-!
### 8.18  The test a filter needs

For names s and t let their *match set* consist of r below
some label of t and forcing equality of s to the child there.
The membership clause at p is equivalent to local density
of this set below p. Indeed, given q below p, group the slot,
bound and equality for the witness r into a proof of set
membership. Keep the bound of r by q separately. In reverse
unpack this membership to recover the same data in clause
order.

The match set is open in the order sense that all stronger
conditions stay in it. Suppose r is in the set and q is
below r. Retain the witnessing index, use transitivity for
the label inequality and persistence for the forced equality.
The same slot therefore witnesses membership at q.
-/

def MatchSet (s t : NameTree P) : Set P :=
  {r | ∃ i : slots t, r ≤ labelAt t i ∧ ForcedEq r s (childAt t i)}

theorem match_dense (p : P) (s t : NameTree P) :
    ForcedMem p s t ↔ LocalDense p (MatchSet s t) := by
  rw [mem_clause]
  constructor
  · intro h q hq
    obtain ⟨r, hr, w⟩ := h q hq
    exact ⟨r, w, hr⟩
  · intro h q hq
    obtain ⟨r, w, hr⟩ := h q hq
    exact ⟨r, hr, w⟩

theorem match_open {s t : NameTree P} {r q : P}
    (h : r ∈ MatchSet s t) (e : q ≤ r) : q ∈ MatchSet s t := by
  obtain ⟨i, hi, he⟩ := h
  exact ⟨i, le_trans e hi, eq_persistent he e⟩

/-!
### 8.19  Recovering a slot inside the filter

Suppose p belongs to a filter A and forces s into t. Require
A to meet the escape test for p and the match set whenever
that test is dense. This is a single explicit condition on A.

By Section 8.18 the match set is dense below p, so Section 5.2
makes its escape test dense everywhere. The hypothesis gives
a hit. Since A contains p, Section 5.3 rules out an incompatible
hit and leaves a member r in the match set itself. Unpack
its slot, the inequality to its label and the forced equality.
Weaken r in the filter to obtain acceptance of the label.
Keep r as a witness inside A to the equality assertion.

This is the precise point at which a request to the filter
enters the calculation. Turning that forced equality into
equality of values requires an induction on smaller pairs.
-/

theorem realize_match {A : P → Prop} (ha : ForcingFilter A)
    {p : P} (hp : A p) {s t : NameTree P} (h : ForcedMem p s t)
    (hit : DenseBelow (EscapeSet p (MatchSet s t)) →
      Meets A (EscapeSet p (MatchSet s t))) :
    ∃ i : slots t, A (labelAt t i) ∧
      ∃ r, A r ∧ ForcedEq r s (childAt t i) := by
  have d := (match_dense p s t).mp h
  obtain ⟨r, hr, i, hi, he⟩ :=
    (no_escape ha hp _).mp (hit ((escape_test _ _).mpr d))
  exact ⟨i, ha.2.1 _ r hr hi, r, hr, he⟩

/-!
### 8.20  Two directions of truth

Which names will we compare? Fix a collection T *closed under
children*. For every name in T, all its children must also be
in T. This allows us to specify a family of tests for the names
we actually need.

For an interpreting predicate A and two names s and t, call the
following equivalence *membership truth*. Some condition in A
forces s into t exactly when the value of s belongs to the
value of t. Define *equality truth* with the corresponding two
equalities. Our goal is to prove both equivalences together.

Each equivalence has a soundness direction, from a condition in
the filter to the assertion about values, and a converse, which
finds a condition in the filter. Keep track of which direction
is available on each smaller pair. A witness for the converse
need not be a condition specified in advance.
-/

def ClosedNames (T : Set (NameTree P)) : Prop :=
  ∀ s ∈ T, ∀ i : slots s, childAt s i ∈ T

def MemTruth (A : P → Prop) (s t : NameTree P) : Prop :=
  (∃ p, A p ∧ ForcedMem p s t) ↔ value A s ∈ value A t

def EqTruth (A : P → Prop) (s t : NameTree P) : Prop :=
  (∃ p, A p ∧ ForcedEq p s t) ↔ value A s = value A t

def BothTruth (A : P → Prop) (s t : NameTree P) : Prop :=
  MemTruth A s t ∧ EqTruth A s t

/-!
### 8.21  Turning failure into persistent failure

If membership is not forced at p, a stronger condition r
exists below which no condition forces it. This is more
information than the initial failure at p.

Argue by contradiction. Suppose no such r exists. We claim
that conditions forcing membership are dense below p. Given
r below p, suppose there were no witness u below r forcing
membership. Then every u below r would fail to force it,
making r exactly the condition whose existence we denied.
Thus there is a forcing condition below r.

We have obtained local density. Membership closure from
Section 8.10 now forces membership at p, the final
contradiction. The two contradictions play distinct roles.
The inner one produces a local witness. The outer one turns
the impossibility of density into a region free of witnesses.
-/

theorem persistent_failure {p : P} {s t : NameTree P}
    (h : ¬ ForcedMem p s t) :
    ∃ r, r ≤ p ∧ ∀ u, u ≤ r → ¬ ForcedMem u s t := by
  by_contra no
  apply h
  apply mem_closure
  intro r hr
  by_contra miss
  apply no
  refine ⟨r, hr, ?_⟩
  intro u hu yes
  exact miss ⟨u, yes, hu⟩

/-!
### 8.22  Exercise. An obstruction to equality

**Problem.** Call a slot of s a *counterexample slot* at p
against t if p is below its label and no strengthening of p
forces the child into t. Prove that no strengthening of p
can force equality of s and t.

**Difficulty.** ★★★

**Conceptual hint.** Compare the quantifier over strengthenings
with the first half of the equality equation.

**Strategy.** Fix the alleged equality condition q. In its
equality equation choose the indicated slot and q itself.

**Solution.** Suppose q below p forces equality. The slot is
available at q since q lies below p and p lies below its label.
Use reflexivity for the other bound required at q. The first
half of Section 8.8 forces membership of the child in t at q.
The counterexample slot excludes membership throughout this
region, in particular at q. This is the desired contradiction.
-/

def CounterSlot (p : P) (s t : NameTree P) : Prop :=
  ∃ i : slots s, p ≤ labelAt s i ∧
    ∀ q, q ≤ p → ¬ ForcedMem q (childAt s i) t

theorem counter_excludes {p : P} {s t : NameTree P}
    (bad : CounterSlot p s t) (q : P) (hq : q ≤ p) :
    ¬ ForcedEq q s t := by
  obtain ⟨i, hi, refuse⟩ := bad
  intro he
  have h := (eq_clause q s t).mp he
  exact refuse q hq (h.1 i q le_rfl (le_trans hq hi))

/-!
### 8.23  A dense test for equality

The *equality test* contains conditions forcing equality,
conditions with a counterexample slot on the left and those
with one on the right. It is dense for every pair of names.

First suppose no strengthening of p has a counterexample
slot on the left. Choose a left slot and q below p and its
label. If q failed to force membership of that child in the
right tree, Section 8.21 would give a strengthening r with
persistent failure. Since r retains both bounds, this would
be a counterexample slot at r. Thus the left half of the
equality equation holds.

Now suppose the entire test has no witness below p. The
argument just given supplies the left half, and applying it
with the names exchanged supplies the right half. So p forces
equality. This places p itself in the test, contradicting
the supposed absence of a witness below p.
-/

def EqualityTest (s t : NameTree P) : Set P :=
  {p | ForcedEq p s t ∨ CounterSlot p s t ∨ CounterSlot p t s}

theorem absence_of_counter {s t : NameTree P} {p : P}
    (no : ∀ r, r ≤ p → ¬ CounterSlot r s t)
    (i : slots s) (q : P) (hq : q ≤ p) (hi : q ≤ labelAt s i) :
    ForcedMem q (childAt s i) t := by
  by_contra h
  obtain ⟨r, hr, bad⟩ := persistent_failure h
  exact no r (le_trans hr hq) ⟨i, le_trans hr hi, bad⟩

theorem equality_test_dense (s t : NameTree P) :
    DenseBelow (EqualityTest s t) := by
  intro p
  by_contra miss
  have he : ForcedEq p s t := by
    refine (eq_clause p s t).mpr ⟨absence_of_counter ?_,
      absence_of_counter ?_⟩
    · exact fun r hr h => miss ⟨r, Or.inr (Or.inl h), hr⟩
    · exact fun r hr h => miss ⟨r, Or.inr (Or.inr h), hr⟩
  exact miss ⟨p, Or.inl he, le_rfl⟩

/-!
### 8.24  Exactly which requests are used

For every ordered pair from T place its equality test in a
family of *atomic tests*. Also include, for every base p,
the escape test for p and the match set of that pair. The
family can contain entries that fail to be dense. Relative
genericity only asks a filter to meet the dense entries.

Suppose A is generic for this family, s and t lie in T, and
a condition p in A forces s into t. Section 8.19 already
gives the argument up to one input. We must show that A
meets the escape test if that test is dense. Supply the two
names and p as witnesses that it belongs to our family.
The defining property of relative genericity provides the hit.

The result is an accepted slot label of t and a condition
in A forcing equality of s with the child in that slot.
-/

def AtomicTests (T : Set (NameTree P)) : Set (Set P) :=
  {U | ∃ s ∈ T, ∃ t ∈ T,
    U = EqualityTest s t ∨
    ∃ p, U = EscapeSet p (MatchSet s t)}

variable {T : Set (NameTree P)} {A : P → Prop}
variable {s t : NameTree P}

theorem selected_match (gen : RelativeGeneric A (AtomicTests T))
    (hs : s ∈ T) (ht : t ∈ T) {p : P} (hp : A p)
    (h : ForcedMem p s t) :
    ∃ i : slots t, A (labelAt t i) ∧
      ∃ r, A r ∧ ForcedEq r s (childAt t i) := by
  apply realize_match gen.1 hp h
  exact gen.2 _ ⟨s, hs, t, ht, Or.inr ⟨p, rfl⟩⟩

/-!
### 8.25  Membership from a forcing witness

Assume equality truth for s compared with every child of t.
Take a forcing witness p in the filter for membership of s
in t. The hypotheses on the collection and the filter are
those of Section 8.24.

Apply that section to obtain an active slot i of t and an
equality witness in the filter for s and its child. Use the
soundness direction of equality truth for this smaller pair.
We obtain equality from the value of s to the value of the
child. The membership rule in Section 6.22 expects the
opposite orientation. Reverse the equality and pair it with
the accepted label at i. This places the value of s in the
value of t.

All uses of genericity in this step occur when obtaining the
active slot. The induction hypothesis is used only after we
know which child to compare.
-/

theorem membership_sound (gen : RelativeGeneric A (AtomicTests T))
    (hs : s ∈ T) (ht : t ∈ T)
    (smaller : ∀ i : slots t, EqTruth A s (childAt t i))
    (forced : ∃ p, A p ∧ ForcedMem p s t) :
    value A s ∈ value A t := by
  obtain ⟨p, hp, h⟩ := forced
  obtain ⟨i, hi, he⟩ := selected_match gen hs ht hp h
  have e := (smaller i).mp he
  exact (value_mem A t _).mpr ⟨i, hi, e.symm⟩

/-!
### 8.26  Exercise. Recover a membership witness

**Problem.** Assume equality truth for s and each child of t.
Suppose the value of s belongs to the value of t. Find a
condition in the filter forcing membership. Use only the filter
laws in addition to the stated induction hypothesis.

**Difficulty.** ★★★★

**Conceptual hint.** The active label and the equality witness
need not be the same condition.

**Strategy.** Unpack value membership, use the reverse direction
of equality truth and take a common strengthening in the filter.

**Solution.** Choose the slot from Section 6.22. Reverse its
child value equality and use equality truth to obtain a condition
q in A forcing s equal to the child. Directedness gives a member
r of A below both the slot label and q. Persist forced equality
from q to r. This equality and the bound on the label give
forced membership at r by Section 8.12. Return r with its
filter membership as the requested witness.
-/

theorem membership_truth (ha : ForcingFilter A)
    (smaller : ∀ i : slots t, EqTruth A s (childAt t i))
    (h : value A s ∈ value A t) :
    ∃ p, A p ∧ ForcedMem p s t := by
  obtain ⟨i, hi, e⟩ := (value_mem A t _).mp h
  obtain ⟨q, hq, he⟩ := (smaller i).mpr e.symm
  obtain ⟨r, hr, ri, rq⟩ := ha.2.2 _ _ hi hq
  exact ⟨r, hr, slot_witness i ri (eq_persistent he rq)⟩

/-!
### 8.27  Equality from a forcing witness

Suppose p in the filter forces equality of s and t. Assume
membership truth for every child of s compared with t, and
for every child of t compared with s. We first prove that
every member of the value of s belongs to the value of t.

Let z belong to the value of s. It is the value of a child
at an accepted slot. Refine p and the slot label together
inside the filter to q. The first half of the equality
equation forces membership of that child in t at q. Use
membership soundness for this smaller pair with witness q.
The resulting membership is exactly what we require for z.

Repeat the inclusion argument after exchanging the two trees.
Forced symmetry gives the necessary equality at the same p.
Extensionality of sets combines the two inclusions.
-/

theorem inclusion_sound (ha : ForcingFilter A)
    (smaller : ∀ i : slots s, MemTruth A (childAt s i) t)
    {p : P} (hp : A p) (e : ForcedEq p s t) :
    value A s ⊆ value A t := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := (value_mem A s z).mp hz
  obtain ⟨q, hq, qp, qi⟩ := ha.2.2 _ _ hp hi
  have h := ((eq_clause p s t).mp e).1 i q qp qi
  exact (smaller i).mp ⟨q, hq, h⟩

theorem equality_sound (ha : ForcingFilter A)
    (left : ∀ i : slots s, MemTruth A (childAt s i) t)
    (right : ∀ i : slots t, MemTruth A (childAt t i) s)
    (forced : ∃ p, A p ∧ ForcedEq p s t) :
    value A s = value A t := by
  obtain ⟨p, hp, he⟩ := forced
  have h := inclusion_sound ha left hp he
  have k := inclusion_sound ha right hp (forced_symm he)
  exact ZFSet.ext (fun _ => ⟨fun hz => h hz, fun hz => k hz⟩)

/-!
### 8.28  Why a counterexample slot cannot occur

Assume the values of s and t agree. Suppose p in the filter
has a counterexample slot i on the left. The filter accepts
the slot label by weakening. With this active slot and the
reflexive equality of the child value, Section 6.22 puts that
value into the value of s. Substitute the assumed equality
to obtain membership in the value of t.

By the converse of membership truth for this child and t,
some q in the filter forces the corresponding membership.
Take a common strengthening r of p and q inside the filter.
The membership forced at q persists to r. But r is also
below p, where the counterexample slot forbids any such
forcing witness. This contradiction excludes the slot.

The persistent failure in Section 8.22 is essential here.
The argument gives a contradiction at r, which was chosen
only after obtaining q.
-/

theorem exclude_counter (ha : ForcingFilter A)
    (smaller : ∀ i : slots s, MemTruth A (childAt s i) t)
    (e : value A s = value A t)
    {p : P} (hp : A p) : ¬ CounterSlot p s t := by
  rintro ⟨i, hi, refuse⟩
  have active := ha.2.1 _ p hp hi
  have hm : value A (childAt s i) ∈ value A s :=
    (value_mem A s _).mpr ⟨i, active, rfl⟩
  rw [e] at hm
  obtain ⟨q, hq, h⟩ := (smaller i).mpr hm
  obtain ⟨r, _, rp, rq⟩ := ha.2.2 _ _ hp hq
  exact refuse r rp (mem_persistent h rq)

/-!
### 8.29  Exercise. Find an equality witness

**Problem.** Suppose two names in T have equal values. Assume
the smaller membership equivalences for children on both sides.
In a filter generic for the atomic tests, find a condition
forcing equality of the names.

**Difficulty.** ★★★★

**Conceptual hint.** The filter may have no single lower bound
for an infinite list of pairwise comparisons.

**Strategy.** Ask for a hit on one equality test. Eliminate
two of the three possible kinds of hit.

**Solution.** The test for s and t belongs to the atomic tests
by the first alternative in Section 8.24. It is dense by
Section 8.23, so the filter meets it at some p. If p forces
equality, return p. A left counterexample slot contradicts
Section 8.28 with the given equality. A right counterexample
slot contradicts the same result with the opposite equality
and the right induction hypothesis. Only the first case
can occur.
-/

theorem equality_truth (gen : RelativeGeneric A (AtomicTests T))
    (hs : s ∈ T) (ht : t ∈ T)
    (left : ∀ i : slots s, MemTruth A (childAt s i) t)
    (right : ∀ i : slots t, MemTruth A (childAt t i) s)
    (e : value A s = value A t) :
    ∃ p, A p ∧ ForcedEq p s t := by
  obtain ⟨p, hp, he⟩ := gen.2 (EqualityTest s t)
    ⟨s, hs, t, ht, Or.inl rfl⟩ (equality_test_dense s t)
  rcases he with yes | bad | bad
  · exact ⟨p, hp, yes⟩
  · exact False.elim (exclude_counter gen.1 left e hp bad)
  · exact False.elim (exclude_counter gen.1 right e.symm hp bad)

/-!
### 8.30  The induction step

We can now assemble both equivalences for a pair. It helps
to list precisely the smaller assertions consumed by this
step. For each child of t we need equality truth between s
and that child. For each child of s we need membership truth
from that child to t. For each child of t we also need
membership truth from that child to s.

Use the first group in Section 8.25 for soundness of
membership and in Section 8.26 to recover a membership
witness. Use the last two groups to prove soundness of
equality by Section 8.27 and to recover a forcing witness
by Section 8.29. The two pairs of implications give precisely
the assertion called BothTruth.

The step has no hypothesis about the current pair. The next
proof will supply all three groups by well-founded induction.
-/

theorem truth_step (gen : RelativeGeneric A (AtomicTests T))
    (hs : s ∈ T) (ht : t ∈ T)
    (eqs : ∀ i : slots t, EqTruth A s (childAt t i))
    (left : ∀ i : slots s, MemTruth A (childAt s i) t)
    (right : ∀ i : slots t, MemTruth A (childAt t i) s) :
    BothTruth A s t := by
  constructor
  · exact ⟨membership_sound gen hs ht eqs,
      membership_truth gen.1 eqs⟩
  · exact ⟨equality_sound gen.1 left right,
      equality_truth gen hs ht left right⟩

/-!
### 8.31  The atomic truth lemma

**Theorem.** For a collection closed under children and a
filter generic for its atomic tests, membership truth and
equality truth hold for every pair of names in the collection.

**Proof.** Induct on the ordered pair using Section 8.3.
Keep membership of each coordinate in T as a premise of the
induction statement. At the current pair a and b apply
Section 8.30. A right step gives the pair consisting of a
and a child of b. Closure puts that child in T. Take the
equality component of the induction hypothesis there.

A left step gives a child of a compared with b. Use closure
on a and take the membership component. Finally exchange the
result of a right step. This compares a child of b with a,
so apply closure on b and take the membership component again.
All requests of the induction step are discharged. Apply the
result to the given pair.
-/

theorem atomic_truth (closed : ClosedNames T)
    (gen : RelativeGeneric A (AtomicTests T))
    (hs : s ∈ T) (ht : t ∈ T) : BothTruth A s t := by
  have aux : ∀ w : NamePair P, w.1 ∈ T → w.2 ∈ T →
      BothTruth A w.1 w.2 := by
    intro w
    induction w using (pair_wf P).induction with
    | h w ih =>
      obtain ⟨a, b⟩ := w
      intro ha hb
      apply truth_step gen ha hb
      · intro i
        exact (ih _ (child_right a b i) ha (closed b hb i)).2
      · intro i
        exact (ih _ (child_left a b i) (closed a ha i) hb).1
      · intro i
        have h := descends_swap (child_right a b i)
        exact (ih _ h (closed b hb i) ha).1
  exact aux (s, t) hs ht

/-!
### 8.32  Listing the tests without listing subsets

Suppose the collection of names is the range of a map L
from an index type I. Use two indices and an optional base
condition to specify a request. With no base take the
equality test. With a base take the corresponding escape
test for the match set.

This roster describes exactly the required family. In one
direction take an entry, give the two displayed names with
their range witnesses and inspect the optional base. Its
two cases supply the respective alternatives in the family
definition.

Conversely, an atomic test comes with names in the range.
Choose their two indices. An equality test is the entry at
these indices with no base. For an escape test take the
supplied base as the third coordinate. Both constructions
recover the requested set exactly.
-/

def atomicRoster (L : I → NameTree P) :
    I × I × Option P → Set P
  | (i, j, none) => EqualityTest (L i) (L j)
  | (i, j, some p) => EscapeSet p (MatchSet (L i) (L j))

theorem roster_tests (L : I → NameTree P) :
    holdings (atomicRoster L) = AtomicTests (Set.range L) := by
  apply Set.ext
  intro U
  constructor
  · rintro ⟨⟨i, j, o⟩, rfl⟩
    refine ⟨L i, ⟨i, rfl⟩, L j, ⟨j, rfl⟩, ?_⟩
    cases o with
    | none => exact Or.inl rfl
    | some p => exact Or.inr ⟨p, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩
    rcases h with rfl | ⟨p, rfl⟩
    · exact ⟨(i, j, none), rfl⟩
    · exact ⟨(i, j, some p), rfl⟩

/-!
### 8.33  Filters through every condition

Call a collection of names *sufficiently supplied with filters*
if through every condition there is a filter generic for its
atomic tests. Write EnoughFilters for this hypothesis. We
will use it to test what one fixed condition forces.

Suppose L indexes the names and both the index type and the
condition type have external encodings by natural numbers.
Then the range of L has enough filters. The product and
optional entries of Section 8.32 inherit encodings. Given p,
apply the screened construction of Chapter 4 to that roster
through p. Keep the resulting filter and its witness at p.

For any dense atomic test, the roster identity gives an
index for the test. Apply the dense-entry guarantee at this
index. This establishes genericity. The construction itself
does not require closure of the range under children.
-/

def EnoughFilters (T : Set (NameTree P)) : Prop :=
  ∀ p : P, ∃ A, RelativeGeneric A (AtomicTests T) ∧ A p

theorem encoded_filters [Encodable I] [Encodable P]
    (L : I → NameTree P) : EnoughFilters (Set.range L) := by
  intro p
  obtain ⟨A, ha, hp, hits⟩ := generic_for_codes (atomicRoster L) p
  refine ⟨A, ⟨ha, ?_⟩, hp⟩
  intro U hU d
  rw [← roster_tests] at hU
  obtain ⟨i, rfl⟩ := hU
  exact hits i d

/-!
### 8.34  Exercise. From many filters to local density

**Problem.** Assume enough filters for T. Let a predicate F
persist under strengthening. Suppose every filter generic for
the atomic tests through p contains some condition satisfying
F. Show that F holds densely below p.

**Difficulty.** ★★★★

**Conceptual hint.** A filter through p may have no connection
to a particular q below p.

**Strategy.** Start by fixing q. Choose the filter through q.
Inside this filter combine q with the witness to F.

**Solution.** Choose q below p and obtain a generic filter B
containing q by the assumption of enough filters. By weakening
it contains p. The stated hypothesis supplies r in B satisfying
F. By directedness there is u in B below both q and r.
Persistence gives F at u using the bound by r. The bound by
q makes u the requested witness to local density.
-/

theorem semantic_density (enough : EnoughFilters T) (p : P)
    (F : P → Prop)
    (stable : ∀ a b, F a → b ≤ a → F b)
    (witness : ∀ B, RelativeGeneric B (AtomicTests T) →
      B p → ∃ r, B r ∧ F r) : LocalDense p {q | F q} := by
  intro q hq
  obtain ⟨B, gen, bq⟩ := enough q
  have bp := gen.1.2.1 p q bq hq
  obtain ⟨r, br, fr⟩ := witness B gen bp
  obtain ⟨u, _, uq, ur⟩ := gen.1.2.2 q r bq br
  exact ⟨u, stable r u fr ur, uq⟩

/-!
### 8.35  What a fixed condition forces

Assume closure of T under children, enough filters for T
and two names s and t in T. A condition p forces membership
of s in t exactly when the value membership holds in every
filter through p generic for these tests.

For the forward implication take such a filter. The condition
p itself witnesses the existential side of membership truth
in Section 8.31. Thus the values satisfy membership.

Conversely, suppose the assertion about values holds in
each such filter. By the reverse direction of Section 8.31
each filter contains some condition forcing membership.
The condition can vary with the filter. Apply Section 8.34
with the persistent predicate of forcing this membership.
We obtain a locally dense set below p. Section 8.10 converts
that density into forced membership at p itself.
-/

theorem mem_semantics (closed : ClosedNames T)
    (enough : EnoughFilters T) (hs : s ∈ T) (ht : t ∈ T)
    (p : P) :
    ForcedMem p s t ↔
      ∀ B, RelativeGeneric B (AtomicTests T) → B p →
        value B s ∈ value B t := by
  constructor
  · intro h B gen hp
    exact (atomic_truth closed gen hs ht).1.mp ⟨p, hp, h⟩
  · intro h
    apply mem_closure
    apply semantic_density enough p (fun q => ForcedMem q s t)
    · exact fun _ _ f e => mem_persistent f e
    · intro B gen hp
      exact (atomic_truth closed gen hs ht).1.mpr (h B gen hp)

/-!
### 8.36  Exercise. Equality at the base

**Problem.** Under the same hypotheses as Section 8.35,
prove the corresponding criterion for forced equality of
the two names at p.

**Difficulty.** ★★★★

**Conceptual hint.** Section 8.31 gives an existential witness
in a filter. The goal concerns a particular condition.

**Strategy.** Use equality persistence and then equality
closure. Check where each is needed.

**Solution.** If p forces equality, use p as the witness
in each generic filter through p. Equality truth identifies
the two values. In reverse, equality of values in every
such filter supplies a forcing witness in each by Section 8.31.
Apply Section 8.34 with equality forcing as the predicate.
It persists by Section 8.9, giving local density. Equality
closure in Section 8.11 now gives equality forced at p.
-/

theorem eq_semantics (closed : ClosedNames T)
    (enough : EnoughFilters T) (hs : s ∈ T) (ht : t ∈ T)
    (p : P) :
    ForcedEq p s t ↔
      ∀ B, RelativeGeneric B (AtomicTests T) → B p →
        value B s = value B t := by
  constructor
  · intro h B gen hp
    exact (atomic_truth closed gen hs ht).2.mp ⟨p, hp, h⟩
  · intro h
    apply eq_closure
    apply semantic_density enough p (fun q => ForcedEq q s t)
    · exact fun _ _ f e => eq_persistent f e
    · intro B gen hp
      exact (atomic_truth closed gen hs ht).2.mpr (h B gen hp)

/-!
### 8.37  Transitivity with a common family

Fix a closed collection T with enough filters. Suppose s, t
and u all belong to T. If p forces s equal to t and t equal
to u, then p forces s equal to u.

Use Section 8.36 for the outer pair. This leaves an arbitrary
generic filter B for the atomic tests of T with p in B. Apply
the forward implication of the same criterion to the first
equality and then to the second, always with this one B.
We obtain two equalities of ordinary sets. Their middle term
is exactly the value of t under B. Transitivity composes the
equalities, as required.

The shared collection in the statement is doing real work
in this proof. It makes both applications use the same test
family. The theorem here states the result under that
sufficient hypothesis.
-/

variable {u : NameTree P} {p : P}

theorem forced_trans (closed : ClosedNames T)
    (enough : EnoughFilters T)
    (hs : s ∈ T) (ht : t ∈ T) (hu : u ∈ T)
    (e : ForcedEq p s t) (f : ForcedEq p t u) : ForcedEq p s u := by
  apply (eq_semantics closed enough hs hu p).mpr
  intro B gen hp
  have a := (eq_semantics closed enough hs ht p).mp e B gen hp
  have b := (eq_semantics closed enough ht hu p).mp f B gen hp
  exact a.trans b

/-!
### 8.38  Substitution in either place

Keep the hypotheses on T from Section 8.37. First assume
that p forces equality of s with t and membership of s in u.
To force membership of t in u, test an arbitrary generic
filter through p. Use the value equality from Section 8.36
backwards to replace the proposed member by the value of s.
Section 8.35 gives the original membership. The reverse
implication of that criterion finishes.

Next suppose p forces equality of t with u and membership
of s in t. Again use the criterion for the proposed result
and fix the interpreting filter. This time rewrite the
container, replacing the value of u by that of t. The
known membership supplies the goal.

The two calculations differ in which side of the membership
symbol changes. Both keep the condition fixed throughout.
-/

theorem replace_member (closed : ClosedNames T)
    (enough : EnoughFilters T)
    (hs : s ∈ T) (ht : t ∈ T) (hu : u ∈ T)
    (e : ForcedEq p s t) (m : ForcedMem p s u) :
    ForcedMem p t u := by
  apply (mem_semantics closed enough ht hu p).mpr
  intro B gen hp
  rw [← (eq_semantics closed enough hs ht p).mp e B gen hp]
  exact (mem_semantics closed enough hs hu p).mp m B gen hp

theorem replace_container (closed : ClosedNames T)
    (enough : EnoughFilters T)
    (hs : s ∈ T) (ht : t ∈ T) (hu : u ∈ T)
    (e : ForcedEq p t u) (m : ForcedMem p s t) :
    ForcedMem p s u := by
  apply (mem_semantics closed enough hs hu p).mpr
  intro B gen hp
  rw [← (eq_semantics closed enough ht hu p).mp e B gen hp]
  exact (mem_semantics closed enough hs ht p).mp m B gen hp

/-!
### 8.39  Exercise. Rule out short membership cycles

**Problem.** Suppose T is closed under children and has enough
filters. Rule out forced self-membership of a name in T. Then
exclude forced membership in both directions between two
names in T at the same condition.

**Difficulty.** ★★★

**Conceptual hint.** To get a contradiction it is sufficient
to find one filter through the proposed condition.

**Strategy.** Use membership soundness and the corresponding
two facts about ZFSet membership.

**Solution.** If p forces s into itself, choose a generic filter
through p. By Section 8.31 the value of s belongs to itself,
contradicting irreflexivity. For the second claim put the two
alleged witnesses into the same calculation. Choose one filter
containing p and apply membership soundness in both directions.
Each of the two values belongs to the other, contradicting
asymmetry of membership.
-/

theorem no_self_forcing (closed : ClosedNames T)
    (enough : EnoughFilters T) (hs : s ∈ T) (p : P) :
    ¬ ForcedMem p s s := by
  intro f
  obtain ⟨B, gen, hp⟩ := enough p
  have h := (atomic_truth closed gen hs hs).1.mp ⟨p, hp, f⟩
  exact ZFSet.mem_irrefl _ h

theorem no_cycle (closed : ClosedNames T)
    (enough : EnoughFilters T) (hs : s ∈ T) (ht : t ∈ T)
    (m : ForcedMem p s t) : ¬ ForcedMem p t s := by
  intro n
  obtain ⟨B, gen, hp⟩ := enough p
  have h := (atomic_truth closed gen hs ht).1.mp ⟨p, hp, m⟩
  have k := (atomic_truth closed gen ht hs).1.mp ⟨p, hp, n⟩
  exact ZFSet.mem_asymm h k

/-!
### 8.40  A closed collection of two names

Let a be a guard. Use the two Boolean indices to list the
leaf and the gate with label a and child the leaf. The range
of this list is closed under children. Indeed, take any entry
in the range, expose its Boolean index, and ask for an
arbitrary child.

At false we have the leaf. A child would supply an index
in the empty type, so this case disappears. At true we have
the gate. Its unique child is the leaf, which is the entry at
false. Return that index as a witness to membership of the
child in the range.

This small collection lets us read the abstract semantic
criterion in terms of just a base condition and a guard.
It will also let us locate the failed request for the
filter in Section 8.17.
-/

def twoNames (a : X) : Bool → NameTree X
  | false => leaf X
  | true => gate a (leaf X)

theorem two_closed (a : X) :
    ClosedNames (Set.range (twoNames a)) := by
  rintro _ ⟨b, rfl⟩ i
  cases b with
  | false => exact Empty.elim i
  | true => exact ⟨false, rfl⟩

/-!
### 8.41  Reading reachability from filters

Suppose the condition type is externally encodable. The guard
a is reachable below p precisely when every filter through p
generic for the atomic tests of Section 8.40 accepts a.

Use the leaf as the name t in Section 8.16. Reachability is
equivalent to forcing t into its gate. Both names belong to
our collection by their Boolean indices. Closure follows from
Section 8.40 and enough filters from Section 8.33, since the
Boolean indices themselves have an encoding. We may therefore
apply Section 8.35.

We are left to compare membership of the evaluated leaf in
the evaluated gate with acceptance of a. A membership witness
supplies acceptance by Section 6.24. Conversely, combine
acceptance with reflexivity of the leaf value to obtain that
membership. Apply the two conversions inside each filter
to conclude.
-/

theorem reach_semantics [Encodable P] (p a : P) :
    ReachableBelow p a ↔
      ∀ B, RelativeGeneric B (AtomicTests (Set.range (twoNames a))) →
        B p → B a := by
  have left : leaf P ∈ Set.range (twoNames a) := ⟨false, rfl⟩
  have right : gate a (leaf P) ∈ Set.range (twoNames a) :=
    ⟨true, rfl⟩
  rw [← gate_self_iff p a (leaf P)]
  rw [mem_semantics (two_closed a) (encoded_filters _) left right]
  constructor
  · intro h B gen hp
    exact ((gate_mem B a _ _).mp (h B gen hp)).1
  · intro h B gen hp
    exact (gate_mem B a _ _).mpr ⟨h B gen hp, rfl⟩

/-!
### 8.42  Exercise. Exhibit the missing request

**Problem.** In Section 8.17 take the leaf and its gate with
label one. Exhibit a dense member of the atomic tests for
these two names that the zero filter misses.

**Difficulty.** ★★★★★

**Conceptual hint.** Locate the use of genericity in the
soundness direction for membership.

**Strategy.** Take the escape test for the match set at zero.
Verify that it belongs to the family and is dense before
proving the failure of a hit.

**Solution.** The two names are indexed by false and true.
Take the second alternative of Section 8.24 with base zero.
The guard is reachable there by Section 8.17. Hence the
membership assertion is forced by Section 8.16, so its
match set is locally dense. Section 5.2 makes the escape
test dense. If the zero filter met it, Section 8.19 would
give an accepted gate label. That label is one, which the
zero filter rejects.
-/

theorem missed_request :
    let a := OrderDual.toDual (1 : Nat)
    let p := OrderDual.toDual (0 : Nat)
    let s := leaf (OrderDual Nat)
    let t := gate a s
    let U := EscapeSet p (MatchSet s t)
    U ∈ AtomicTests (Set.range (twoNames a)) ∧
      DenseBelow U ∧ ¬ Meets atZero U := by
  intro a p s t U
  have f : ForcedMem p s t :=
    (gate_self_iff p a s).mpr delayed_guard.1
  have d := (escape_test p (MatchSet s t)).mpr
    ((match_dense p s t).mp f)
  refine ⟨⟨s, ⟨false, rfl⟩, t, ⟨true, rfl⟩,
    Or.inr ⟨p, rfl⟩⟩, d, ?_⟩
  intro hit
  have hp : atZero p := rfl
  obtain ⟨i, hi, _⟩ :=
    realize_match zero_generic.1 hp f (fun _ => hit)
  exact Nat.succ_ne_zero 0 hi

/-!
## 9. Formulas and the forcing theorem

### 9.1  A language for asking questions

Consider the assertion that one set has a member different
from a specified set. Two atomic comparisons must refer to
the same proposed witness. We need a way to keep its identity
while asking both questions.

A *formula* here is a finite expression in the language of
membership and equality. Variables are numbered by natural
numbers. An atomic formula compares two variables. The
constructor both joins two formulas by conjunction. The
constructor neg denies a formula. Finally someAt binds a
specified variable in its body and asks for a witness.

In our example, variable one denotes the container and variable
two denotes the forbidden member. Bind variable zero and ask
that zero belong to one and that zero differ from two.
Section 9.3 will verify the exact reading of this expression.
This chapter uses assignments to interpret variables, so
binding will act on the assignment rather than rewrite the
syntax.
-/

inductive Formula where
  | member (i j : Nat)
  | equal (i j : Nat)
  | both (f g : Formula)
  | neg (f : Formula)
  | someAt (i : Nat) (f : Formula)

def exampleFormula : Formula :=
  .someAt 0 (.both (.member 0 1) (.neg (.equal 0 2)))

/-!
### 9.2  Reassigning one variable

An *assignment* sends each variable number to an object.
Reassign variable i to x by returning x at i and retaining
the old assignment at every other index. At i the equality
test succeeds by reflexivity. At another index the inequality
selects the old value.

If the same variable is reassigned twice, the second value
shadows the first. Prove equality of the resulting assignments
pointwise. At i both sides read the last value. At a distinct
j, the left side passes through two updates, each preserving
the entry at j. On the right the single update also preserves
it. Both sides return the original entry.

The argument applies equally to names and sets. It uses
decidable equality of the variable numbers and no comparison
of the assigned objects.
-/

universe uF
variable {Y : Type uF}

def assign (v : Nat → Y) (i : Nat) (x : Y) (j : Nat) : Y :=
  if j = i then x else v j

theorem assigned (v : Nat → Y) (i : Nat) (x : Y) :
    assign v i x i = x := by simp [assign]

theorem unassigned (v : Nat → Y) (x : Y) {i j : Nat}
    (h : j ≠ i) : assign v i x j = v j := by simp [assign, h]

theorem shadow (v : Nat → Y) (i : Nat) (x y : Y) :
    assign (assign v i x) i y = assign v i y := by
  funext j
  by_cases h : j = i
  · subst j
    rw [assigned, assigned]
  · rw [unassigned _ _ h, unassigned _ _ h, unassigned _ _ h]

/-!
### 9.3  Exercise. Read the bound variable

**Problem.** Evaluate the example of Section 9.1 over a domain
D of sets under an assignment v. Prove that the result says
that some x in D belongs to the entry at one and differs from
the entry at two.

**Difficulty.** ★★

**Conceptual hint.** Membership and equality look up their
arguments in the current assignment. Conjunction and denial
have their usual logical meanings.

**Strategy.** For a binder at i range over x in D and evaluate
the body after reassigning i to x. Apply Section 9.2 to each
of the four variable occurrences.

**Solution.** The outer binder chooses x in D. The two
occurrences of zero now both read x. Since one and two
differ from zero, the other two lookups retain their values.
The first comparison is the requested membership. The
second is equality to the entry at two, under negation.
These reductions work in either direction with the same x.
-/

def evaluateFormula (D : Set ZFSet.{0}) :
    Formula → (Nat → ZFSet.{0}) → Prop
  | .member i j, v => v i ∈ v j
  | .equal i j, v => v i = v j
  | .both f g, v => evaluateFormula D f v ∧ evaluateFormula D g v
  | .neg f, v => ¬ evaluateFormula D f v
  | .someAt i f, v =>
    ∃ x ∈ D, evaluateFormula D f (assign v i x)

theorem example_read (D : Set ZFSet.{0}) (v : Nat → ZFSet.{0}) :
    evaluateFormula D exampleFormula v ↔
      ∃ x ∈ D, x ∈ v 1 ∧ x ≠ v 2 := by
  simp [exampleFormula, evaluateFormula, assign]

/-!
### 9.4  From name assignments to set assignments

Fix a collection T of names and a predicate A on conditions.
The *value domain* consists of exactly the sets obtained by
evaluating names in T. Call a name assignment admissible if
each entry belongs to T. Replacing one entry with another
name in T preserves admissibility. Indeed, the new entry has
the required membership by hypothesis and every other entry
retains its old membership.

Evaluation commutes with reassignment. To compare the two
assignments, take an index j. If j equals the updated index,
both paths return the value of the inserted name. Otherwise
both return the evaluation of the old entry at j. Function
extensionality gives equality.

This identity reconciles two operations. The interpretation
of the binder updates an assignment of sets, while forcing
will have to act on an assignment of names.
-/

def valueDomain (A : P → Prop) (T : Set (NameTree P)) :
    Set ZFSet.{0} := {z | ∃ t ∈ T, value A t = z}

def OnDomain (T : Set (NameTree P)) (v : Nat → NameTree P) :=
  ∀ i, v i ∈ T

omit [Preorder P] in
theorem assign_domain {v : Nat → NameTree P}
    (hv : OnDomain T v) (i : Nat) (hs : s ∈ T) :
    OnDomain T (assign v i s) := by
  intro j
  by_cases h : j = i
  · subst j
    rw [assigned]
    exact hs
  · rw [unassigned _ _ h]
    exact hv j

omit [Preorder P] in
theorem value_assign (A : P → Prop) (v : Nat → NameTree P)
    (i : Nat) (s : NameTree P) :
    value A ∘ assign v i s = assign (value A ∘ v) i (value A s) := by
  funext j
  simp only [Function.comp_apply, assign]
  split <;> rfl

/-!
### 9.5  Exercise. Pull a witness back to a name

**Problem.** Define truth at A using the value domain and
the evaluated assignment. Show that truth of an existential
formula is equivalent to truth of its body after inserting
some name in T.

**Difficulty.** ★★★

**Conceptual hint.** Membership in the value domain includes
evidence of a representing name.

**Strategy.** Unpack that evidence in one direction. For the
reverse implication exhibit the value of the supplied name
as witness. Use Section 9.4 in both calculations.

**Solution.** If the existential assertion is true, choose
its set witness and a name x in T whose value is that set.
Substitute the equality. Commutation of reassignment and
evaluation identifies the given body assertion with truth
after inserting x. Conversely, if the body holds for an
inserted x, commute the two operations and use its value
as set witness. Its membership in the domain is witnessed
by x itself. No uniqueness of the representing name is needed.
-/

def TrueAt (T : Set (NameTree P)) (A : P → Prop) (f : Formula)
    (v : Nat → NameTree P) :=
  evaluateFormula (valueDomain A T) f (value A ∘ v)

omit [Preorder P] in
theorem exists_read (T : Set (NameTree P)) (B : P → Prop)
    (v : Nat → NameTree P) (i : Nat) (f : Formula) :
    TrueAt T B (.someAt i f) v ↔
      ∃ x ∈ T, TrueAt T B f (assign v i x) := by
  unfold TrueAt
  rw [evaluateFormula]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, by rw [value_assign]; exact h⟩
  · rintro ⟨x, hx, h⟩
    rw [value_assign] at h
    exact ⟨value B x, ⟨x, hx, rfl⟩, h⟩

/-!
### 9.6  The recursive forcing clauses

Keep T fixed. The two atomic clauses use Chapter 8 on the
names assigned to the two variables. A condition forces a
conjunction when it forces both parts. To force a negation,
it must *refute* the inner assertion, meaning that no stronger
condition, including the current one, forces it.

For an existential formula form the set of conditions at
which the body is forced after inserting some name from T
at the bound variable. Require this witness set to be dense
below the current condition. Both the stronger condition and
the name can depend on the refinement we are asked to meet.

The recursion is on the formula. Although the existential
clause changes the assignment, its recursive call uses the
body, which is an immediate subexpression. The collection T
is unchanged. Later we must say which dense sets a filter
must meet for this definition to describe truth.
-/

def Refutes (p : P) (F : P → Prop) : Prop :=
  ∀ q, q ≤ p → ¬ F q

def forcesFormula (T : Set (NameTree P)) :
    Formula → (Nat → NameTree P) → P → Prop
  | .member i j, v, p => ForcedMem p (v i) (v j)
  | .equal i j, v, p => ForcedEq p (v i) (v j)
  | .both f g, v, p =>
    forcesFormula T f v p ∧ forcesFormula T g v p
  | .neg f, v, p => Refutes p (forcesFormula T f v)
  | .someAt i f, v, p =>
    LocalDense p {q | ∃ t ∈ T, forcesFormula T f (assign v i t) q}

/-!
### 9.7  Persistence by induction on formulas

Suppose p forces a formula and q is below p. For either
atomic case use Section 8.9. For a conjunction, apply the
two induction hypotheses to the two assertions forced at
p. Both now hold at q.

For a negation, any r below q is below p by transitivity,
so the original refusal already forbids the inner assertion
there. For an existential formula, any such r is a legitimate
input to the original density hypothesis. Return its witness
unchanged.

Only conjunction required the induction hypotheses on
subformulas. The last two cases follow from restricting a
universal quantifier. In particular we did not have to keep
one existential witness fixed across unrelated refinements.
-/

theorem formula_persistent (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) {p q : P}
    (h : forcesFormula T f v p) (e : q ≤ p) :
    forcesFormula T f v q := by
  induction f with
  | member i j =>
    rw [forcesFormula] at h ⊢
    exact mem_persistent h e
  | equal i j =>
    rw [forcesFormula] at h ⊢
    exact eq_persistent h e
  | both f g ih ik =>
    rw [forcesFormula] at h ⊢
    exact ⟨ih h.1, ik h.2⟩
  | neg f ih =>
    rw [forcesFormula] at h ⊢
    exact fun r hr => h r (le_trans hr e)
  | someAt i f ih =>
    rw [forcesFormula] at h ⊢
    exact fun r hr => h r (le_trans hr e)

/-!
### 9.8  Exercise. A dense decision

**Problem.** For a predicate F on conditions, put in the
decision test every condition satisfying F and every condition
refuting F in the sense of Section 9.6. Prove density without
assuming persistence of F.

**Difficulty.** ★★★

**Conceptual hint.** Start with p and ask whether F holds
anywhere below p.

**Strategy.** In the negative case test p itself for the
second alternative.

**Solution.** If some q below p satisfies F then q is the
required refinement by the first alternative. Otherwise,
given any q below p, evidence of F there would provide the
excluded witness. Thus p refutes F. Take p as its own
refinement and use the second alternative. This establishes
density even for predicates unrelated to formulas.
-/

def decideTest (F : P → Prop) : Set P :=
  {p | F p ∨ Refutes p F}

theorem decide_dense (F : P → Prop) : DenseBelow (decideTest F) := by
  intro p
  by_cases h : ∃ q, q ≤ p ∧ F q
  · obtain ⟨q, hq, f⟩ := h
    exact ⟨q, Or.inl f, hq⟩
  · have no : Refutes p F := fun q hq f => h ⟨q, hq, f⟩
    exact ⟨p, Or.inr no, le_rfl⟩

/-!
### 9.9  Which extra tests are needed?

For a bound variable and a body, the *witness set* consists
of conditions forcing the body for some inserted name in T.
It is the set used by the existential clause. We now specify
the additional hits required for a formula at an assignment.

Call the filter *prepared* for atomic formulas without any
extra requests. Atomic genericity will be imposed separately.
A conjunction needs preparation for both parts. A negation
needs preparation for the inner assertion and a hit on its
decision test from Section 9.8.

For an existential formula require preparation for the body
at every assignment obtained by inserting a name in T. Also
require hits on the escape tests for the witness set at each
base whenever those tests are dense. This recursive condition
records exactly the hypotheses we will supply to the
induction steps below.
-/

def WitnessSet (T : Set (NameTree P)) (i : Nat) (f : Formula)
    (v : Nat → NameTree P) : Set P :=
  {q | ∃ t ∈ T, forcesFormula T f (assign v i t) q}

def Prepared (T : Set (NameTree P)) (B : P → Prop) :
    Formula → (Nat → NameTree P) → Prop
  | .member _ _, _ => True
  | .equal _ _, _ => True
  | .both f g, v => Prepared T B f v ∧ Prepared T B g v
  | .neg f, v =>
    Prepared T B f v ∧ Meets B (decideTest (forcesFormula T f v))
  | .someAt i f, v =>
    (∀ x ∈ T, Prepared T B f (assign v i x)) ∧
    ∀ p, DenseBelow (EscapeSet p (WitnessSet T i f v)) →
      Meets B (EscapeSet p (WitnessSet T i f v))

/-!
### 9.10  One condition for a conjunction

For a fixed filter, *formula truth* means that some condition
in it forces the formula precisely when the formula holds
under evaluation. Suppose we know this equivalence for each
part of a conjunction.

If p in the filter forces both parts then the two known
equivalences apply with the same witness p. We obtain both
assertions under evaluation and hence the conjunction.

Conversely, truth of the conjunction supplies two evaluated
assertions. Obtain forcing witnesses p and q separately using
the two equivalences. The filter has a common strengthening r
of p and q. Section 9.7 transfers both forcing assertions to r.
Thus r witnesses the forced conjunction. Directedness enters
exactly when combining the two potentially different witnesses.
-/

def FormulaTruth (T : Set (NameTree P)) (A : P → Prop)
    (f : Formula) (v : Nat → NameTree P) : Prop :=
  (∃ p, A p ∧ forcesFormula T f v p) ↔ TrueAt T A f v

variable {v : Nat → NameTree P} {f g : Formula}

theorem both_truth (ha : ForcingFilter A)
    (hf : FormulaTruth T A f v) (hg : FormulaTruth T A g v) :
    FormulaTruth T A (.both f g) v := by
  constructor
  · rintro ⟨p, hp, yes⟩
    rw [forcesFormula] at yes
    exact And.intro (hf.mp ⟨p, hp, yes.1⟩) (hg.mp ⟨p, hp, yes.2⟩)
  · intro yes
    change TrueAt T A f v ∧ TrueAt T A g v at yes
    obtain ⟨p, hp, h⟩ := hf.mpr yes.1
    obtain ⟨q, hq, k⟩ := hg.mpr yes.2
    obtain ⟨r, hr, rp, rq⟩ := ha.2.2 _ _ hp hq
    refine ⟨r, hr, ?_⟩
    rw [forcesFormula]
    exact ⟨formula_persistent T f v h rp,
      formula_persistent T g v k rq⟩

/-!
### 9.11  Exercise. Where negation uses a hit

**Problem.** Given formula truth for f, prove it for the
negation of f assuming a hit on the decision test for forcing
f. Identify the direction using that hit.

**Difficulty.** ★★★★

**Conceptual hint.** A condition refuting f excludes a witness
below it. Compare two conditions of the filter by directedness.

**Strategy.** For the converse split the decision hit according
to its two alternatives.

**Solution.** Let p in the filter force the negation. Truth
of f would supply a condition q in the filter forcing f.
Persist this assertion to a common strengthening of p and q.
It contradicts refusal at p. Conversely, assume f is false
under evaluation. A decision hit forcing f would imply its
truth by the hypothesis for f. Therefore the hit refutes f,
which means that it forces the negation. Only this direction
uses the hit.
-/

theorem neg_truth (ha : ForcingFilter A)
    (hf : FormulaTruth T A f v)
    (hit : Meets A (decideTest (forcesFormula T f v))) :
    FormulaTruth T A (.neg f) v := by
  constructor
  · rintro ⟨p, hp, no⟩
    rw [forcesFormula] at no
    change ¬ TrueAt T A f v
    intro yes
    obtain ⟨q, hq, h⟩ := hf.mpr yes
    obtain ⟨r, _, rp, rq⟩ := ha.2.2 _ _ hp hq
    exact no r rp (formula_persistent T f v h rq)
  · intro no
    change ¬ TrueAt T A f v at no
    obtain ⟨p, hp, side⟩ := hit
    rcases side with yes | refuse
    · exact False.elim (no (hf.mp ⟨p, hp, yes⟩))
    · exact ⟨p, hp, by rw [forcesFormula]; exact refuse⟩

/-!
### 9.12  Existential soundness

Suppose a condition p in the filter forces the existential
formula. Assume preparation and formula truth for the body
at every relevant updated assignment. By definition the witness
set is dense below p. Its escape test is dense everywhere by
Section 5.2. Preparation supplies a hit on this test.

Since p belongs to the filter, Section 5.3 turns that hit
into a hit on the witness set. Take the resulting condition q,
the name x in T and the assertion that q forces the body
under reassignment to x. By soundness for this updated body,
the body is true under evaluation. Section 9.5 turns the
name witness into an existential assertion over the value
domain.

The proof chooses a name only after the filter has met the
witness set. The forcing condition p itself need not have
provided a specific witness in its definition.
-/

theorem existential_sound (ha : ForcingFilter A)
    {i : Nat}
    (ready : Prepared T A (.someAt i f) v)
    (smaller : ∀ x ∈ T, FormulaTruth T A f (assign v i x))
    (h : ∃ p, A p ∧ forcesFormula T (.someAt i f) v p) :
    TrueAt T A (.someAt i f) v := by
  obtain ⟨p, hp, dense⟩ := h
  rw [forcesFormula] at dense
  rw [Prepared] at ready
  have d := (escape_test p (WitnessSet T i f v)).mpr dense
  have hit := (no_escape ha hp _).mp (ready.2 p d)
  obtain ⟨q, hq, x, hx, yes⟩ := hit
  apply (exists_read T A v i f).mpr
  exact ⟨x, hx, (smaller x hx).mp ⟨q, hq, yes⟩⟩

/-!
### 9.13  Recovering an existential witness

For the converse assume truth of the existential assertion
over the value domain. By Section 9.5 some name x in T gives
a true body under reassignment. Use the converse of formula
truth for this updated body. We obtain a condition p in the
filter forcing that body for x.

We claim that p already forces the existential assertion.
Given any q below p, the body for x persists to q by
Section 9.7. Hence q belongs to the witness set using x
itself. The reflexive bound makes q an adequate refinement
of q. This proves local density at p.

The argument did not require a separate hit on the witness
set. The evaluated assertion gave a single name at the start
of the proof and we retained that name throughout.
-/

theorem existential_truth {i : Nat}
    (smaller : ∀ x ∈ T, FormulaTruth T A f (assign v i x))
    (yes : TrueAt T A (.someAt i f) v) :
    ∃ p, A p ∧ forcesFormula T (.someAt i f) v p := by
  obtain ⟨x, hx, y⟩ := (exists_read T A v i f).mp yes
  obtain ⟨p, hp, h⟩ := (smaller x hx).mpr y
  refine ⟨p, hp, ?_⟩
  rw [forcesFormula]
  intro q hq
  have k := formula_persistent T f (assign v i x) h hq
  exact ⟨q, ⟨x, hx, k⟩, le_rfl⟩

/-!
### 9.14  Truth for a prepared formula

**Theorem.** Suppose T is closed under children, A is generic
for its atomic tests and the assignment takes values in T.
For each formula for which A is prepared at that assignment,
truth under evaluation is equivalent to having a forcing
witness in A.

**Proof.** Induct on the formula keeping the assignment
arbitrary. Use Section 8.31 at its two assigned names for
each atomic case. A conjunction gives preparation for both
parts. Apply the two induction hypotheses and Section 9.10.
For a negation pass preparation down to the body and use the
decision hit in Section 9.11.

For a binder update the assignment with any x in T.
Section 9.4 gives admissibility and preparation gives the
body hypothesis there. Apply the induction hypothesis at
each of these assignments. Section 9.12 gives soundness and
Section 9.13 recovers a forcing witness.
-/

theorem formula_truth (closed : ClosedNames T)
    (gen : RelativeGeneric A (AtomicTests T))
    (hv : OnDomain T v) (ready : Prepared T A f v) :
    FormulaTruth T A f v := by
  induction f generalizing v with
  | member i j =>
    exact (atomic_truth closed gen (hv i) (hv j)).1
  | equal i j =>
    exact (atomic_truth closed gen (hv i) (hv j)).2
  | both f g ih ik =>
    rw [Prepared] at ready
    exact both_truth gen.1 (ih hv ready.1) (ik hv ready.2)
  | neg f ih =>
    rw [Prepared] at ready
    exact neg_truth gen.1 (ih hv ready.1) ready.2
  | someAt i f ih =>
    have step : ∀ x ∈ T, FormulaTruth T A f (assign v i x) := by
      intro x hx
      rw [Prepared] at ready
      exact ih (assign_domain hv i hx) (ready.1 x hx)
    exact ⟨existential_sound gen.1 ready step,
      existential_truth step⟩

/-!
### 9.15  How to schedule additional requests

There is a practical gap in Section 9.14. Where can we find
a prepared filter? We will build a schedule for one formula
and one assignment at a time. This avoids any assumption that
all assignments can be enumerated together.

Say a family B *visits* a list of tests K if it meets every
dense entry of K. If the index type is encodable, number the
tests by decoding a natural number. At an unused code place
the whole preorder. At a successful code take the corresponding
test.

Visiting this numbered schedule suffices for visiting K.
Fix an index i and use the scheduled implication at the
encoding of i. The decoding law returns i. After substituting
that identity both the density premise and the required hit
refer to the original entry K at i.
-/

def Visits (B : P → Prop) (K : I → Set P) : Prop :=
  ∀ i, DenseBelow (K i) → Meets B (K i)

def numbered [Encodable I] (K : I → Set P) (n : Nat) : Set P :=
  match Encodable.decode n with
  | none => Set.univ
  | some i => K i

theorem visits_numbered [Encodable I] {K : I → Set P}
    (h : Visits A (numbered K)) : Visits A K := by
  intro i
  have t := h (Encodable.encode i)
  simpa only [numbered, Encodable.encodek] using t

/-!
### 9.16  One schedule per formula

Suppose L indexes the chosen names and both the index type
and the preorder are encodable. Use a binder schedule with
two kinds of entries. A base condition selects the escape
test for the witness set. A name index and a natural number
select a request of the body at the assignment updated with
that name. The parameter sub denotes the schedule for the
body at any assignment.

Now construct a sequence recursively. Atomic formulas ask
only for the whole preorder here, since we will schedule
the atomic tests separately. For conjunction, number the
disjoint union of the two sequences. For negation put the
decision test first, then the sequence for its body.
For a binder number the two kinds of entries just described.

A disjoint union keeps track of which component supplied an
index. It places no requirement on whether two requests
happen to describe identical sets of conditions.
-/

def binderRequests (L : I → NameTree P) (i : Nat)
    (f : Formula) (v : Nat → NameTree P)
    (sub : (Nat → NameTree P) → Nat → Set P) :
    P ⊕ (I × Nat) → Set P
  | .inl p => EscapeSet p (WitnessSet (Set.range L) i f v)
  | .inr (j, n) => sub (assign v i (L j)) n

def formulaRoster [Encodable I] [Encodable P]
    (L : I → NameTree P) :
    Formula → (Nat → NameTree P) → Nat → Set P
  | .member _ _, _ => fun _ => Set.univ
  | .equal _ _, _ => fun _ => Set.univ
  | .both f g, v =>
    numbered (Sum.elim (formulaRoster L f v) (formulaRoster L g v))
  | .neg f, v => fun n =>
    match n with
    | 0 => decideTest (forcesFormula (Set.range L) f v)
    | k + 1 => formulaRoster L f v k
  | .someAt i f, v =>
    numbered (binderRequests L i f v (formulaRoster L f))

/-!
### 9.17  Exercise. Unpack a binder schedule

**Problem.** Prove that visiting a disjoint union of two
lists gives visits to both. Then show that visits to the
binder requests give preparation if the schedule for the
body works at every assignment.

**Difficulty.** ★★★★

**Conceptual hint.** One direction of the binder schedule
chooses a base. The other chooses both a name and a body
request number.

**Strategy.** Use the two canonical injections of the sum
type. For each requested name in the range of L expose an
index for it before invoking the body hypothesis.

**Solution.** Test the left injection on each index of the
first list and the right injection on each index of the
second. For the binder, write the requested name as L at j.
Apply the body hypothesis at the updated assignment. Each
number n is covered by the right injection of the pair j
and n. For the remaining escape tests use the left injection
of each base condition. This gives both preparation clauses.
-/

theorem visits_split {J : Type} {K : I → Set P} {H : J → Set P}
    (h : Visits A (Sum.elim K H)) : Visits A K ∧ Visits A H :=
  ⟨fun i => h (.inl i), fun j => h (.inr j)⟩

theorem binder_prepared (L : I → NameTree P) (i : Nat)
    (f : Formula) (v : Nat → NameTree P)
    (sub : (Nat → NameTree P) → Nat → Set P)
    (ih : ∀ w, Visits A (sub w) → Prepared (Set.range L) A f w)
    (h : Visits A (binderRequests L i f v sub)) :
    Prepared (Set.range L) A (.someAt i f) v := by
  rw [Prepared]
  constructor
  · rintro _ ⟨j, rfl⟩
    apply ih
    exact fun n => h (.inr (j, n))
  · exact fun p => h (.inl p)

/-!
### 9.18  Visits give preparation

Induct on the formula, keeping the assignment arbitrary.
The two atomic cases ask for no additional hits. For a
conjunction, recover visits to the combined unnumbered list
using Section 9.15. Split those visits by Section 9.17
and apply the two induction hypotheses to the two lists.

For a negation, every request of the body at n occurs at
the successor of n. The induction hypothesis gives preparation
for the body. The entry at zero is the decision test, which
is dense by Section 9.8. The implication for that entry
therefore supplies the required hit.

For a binder, remove the numbering with Section 9.15 and
apply the binder argument of Section 9.17. Its body premise
is exactly the induction hypothesis with the assignment
still arbitrary.
-/

theorem visits_prepare [Encodable I] [Encodable P]
    (L : I → NameTree P) (f : Formula) (v : Nat → NameTree P)
    (h : Visits A (formulaRoster L f v)) :
    Prepared (Set.range L) A f v := by
  induction f generalizing v with
  | member i j => trivial
  | equal i j => trivial
  | both f g ih ik =>
    rw [formulaRoster] at h
    obtain ⟨hf, hg⟩ := visits_split (visits_numbered h)
    rw [Prepared]
    exact ⟨ih _ hf, ik _ hg⟩
  | neg f ih =>
    rw [formulaRoster] at h
    rw [Prepared]
    exact ⟨ih _ (fun n => h (n+1)), h 0 (decide_dense _)⟩
  | someAt i f ih =>
    rw [formulaRoster] at h
    exact binder_prepared L i f v _ ih (visits_numbered h)

/-!
### 9.19  Existence through every base

For a specified domain, formula and assignment, write
ReadyThrough for the assertion that through every condition
there is an atomic generic filter also prepared for this
formula at this assignment. Suppose L lists the names and
the two encodings of Section 9.16 are available.

Given the base p, form the disjoint union of the atomic
roster and the sequence just constructed. The sum of their
encodable index types is encodable. Apply the screened
existence theorem from Chapter 4. We obtain a filter through
p visiting that combined list.

Split the visits. On the formula side Section 9.18 gives
preparation. On the atomic side Section 8.32 writes each
required test as a roster entry. Its visit implication gives
a hit whenever it is dense. These are all the promises
in ReadyThrough.
-/

def ReadyThrough (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) : Prop :=
  ∀ p : P, ∃ B, RelativeGeneric B (AtomicTests T) ∧
    Prepared T B f v ∧ B p

theorem supply_prepared [Encodable I] [Encodable P]
    (L : I → NameTree P) (f : Formula) (v : Nat → NameTree P) :
    ReadyThrough (Set.range L) f v := by
  intro p
  let K := Sum.elim (atomicRoster L) (formulaRoster L f v)
  obtain ⟨B, hb, hp, hits⟩ := generic_for_codes K p
  obtain ⟨atms, forms⟩ := visits_split (show Visits B K from hits)
  refine ⟨B, ⟨hb, ?_⟩, visits_prepare L f v forms, hp⟩
  intro U hu
  rw [← roster_tests] at hu
  obtain ⟨j, rfl⟩ := hu
  exact atms j

/-!
### 9.20  Exercise. Two calculations with local density

**Problem.** Show that density of U below p and density of V
below each member of U imply density of V below p. Then show
that a persistent predicate refuted densely below p is
refuted at p.

**Difficulty.** ★★★

**Conceptual hint.** The first problem moves through an
intermediate condition. The second asks how an alleged
positive witness would behave along a refinement.

**Strategy.** For the first, apply the second density statement
to the intermediate condition itself. For the second, transfer
the alleged positive assertion to a refuting condition.

**Solution.** From r below p pass to q in U below r and then
to w in V below q. Transitivity places w below r. For
refutation, suppose F holds at r below p. Choose q below r
refuting F by density. Persistence gives F at q. Refutation
at q contradicts this using reflexivity.
-/

theorem local_compose {U V : Set P}
    (d : LocalDense p U) (h : ∀ q ∈ U, LocalDense q V) :
    LocalDense p V := by
  intro r hr
  obtain ⟨q, hq, qr⟩ := d r hr
  obtain ⟨w, hw, wq⟩ := h q hq q le_rfl
  exact ⟨w, hw, le_trans wq qr⟩

theorem refutation_closed {F : P → Prop}
    (stable : ∀ q r, F q → r ≤ q → F r)
    (d : LocalDense p {q | Refutes q F}) : Refutes p F := by
  intro r hr yes
  obtain ⟨q, no, qr⟩ := d r hr
  exact no q le_rfl (stable r q yes qr)

/-!
### 9.21  Closure under dense forcing

If conditions forcing a formula are dense below p, then p
forces the formula. Induct on the formula. Sections 8.10
and 8.11 supply the two atomic cases.

For a conjunction, every requested refinement can be met
by a condition forcing both parts. Project its first proof
to obtain density for the first part. Project its second
proof to obtain density for the second. The two induction
hypotheses give both parts at p.

For negation the hypothesis supplies densely many refutations
of the inner forcing predicate. That predicate persists by
Section 9.7. Apply the second calculation of Section 9.20.
For a binder the hypothesis supplies densely many conditions
below which the witness set is locally dense. Apply the
first calculation of Section 9.20. The resulting density
of the witness set below p is exactly the existential
forcing clause.
-/

theorem formula_closure (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) (p : P)
    (d : LocalDense p {q | forcesFormula T f v q}) :
    forcesFormula T f v p := by
  induction f with
  | member i j => exact mem_closure d
  | equal i j => exact eq_closure d
  | both f g ih ik =>
    rw [forcesFormula]
    constructor
    · apply ih
      intro r hr
      obtain ⟨q, h, hq⟩ := d r hr
      exact ⟨q, h.1, hq⟩
    · apply ik
      intro r hr
      obtain ⟨q, h, hq⟩ := d r hr
      exact ⟨q, h.2, hq⟩
  | neg f ih =>
    rw [forcesFormula]
    exact refutation_closed
      (fun _ _ h e => formula_persistent T f v h e) d
  | someAt i f ih =>
    rw [forcesFormula]
    exact local_compose d (fun _ h => h)

/-!
### 9.22  A semantic criterion for formulas

**Theorem.** Suppose the collection is closed under children,
the assignment is admissible and ReadyThrough holds for
this formula and assignment. Then p forces the formula
exactly when it is true in every atomic generic filter
through p prepared for that formula and assignment.

**Proof.** In the forward direction use p as the witness
in Section 9.14. For the converse use Section 9.21. Fix
q below p and choose a prepared generic filter through q.
It contains p by weakening. The hypothesis gives truth
there, so Section 9.14 supplies a condition r in that
filter forcing the formula.

Choose a common strengthening u of q and r in the filter.
By Section 9.7 it inherits the assertion at r. Its bound
by q supplies the required local density witness. The domain
throughout this proof is the set of values of the specified
collection of names. A model-theoretic application must
justify its own domain and closure assumptions.
-/

theorem formula_semantics (closed : ClosedNames T)
    (hv : OnDomain T v) (supply : ReadyThrough T f v) (p : P) :
    forcesFormula T f v p ↔
      ∀ B, RelativeGeneric B (AtomicTests T) →
        Prepared T B f v → B p → TrueAt T B f v := by
  constructor
  · intro h B gen ready hp
    exact (formula_truth closed gen hv ready).mp ⟨p, hp, h⟩
  · intro h
    apply formula_closure
    intro q hq
    obtain ⟨B, gen, ready, bq⟩ := supply q
    have bp := gen.1.2.1 p q bq hq
    have truth := h B gen ready bp
    obtain ⟨r, br, fr⟩ :=
      (formula_truth closed gen hv ready).mpr truth
    obtain ⟨u, _, uq, ur⟩ := gen.1.2.2 q r bq br
    exact ⟨u, formula_persistent T f v fr ur, uq⟩

/-!
### 9.23  Which variables can be read?

The order of choices in Section 9.19 matters. We supplied a
filter after choosing a particular formula and assignment.
To use the same filter throughout an argument we now put
these choices after the choice of filter. The obstacle is
the assignment, an entire sequence of names. The formula
reads only part of it.

An occurrence of k is *free* if no binder for k encloses
it. At an atom either displayed position counts. Take the
union at a conjunction, leave the test unchanged at negation
and remove i at a binder for i. Assignments *agree for a
formula* if they coincide at every free index.

Return to the question in Section 9.1. Its two atoms
mention zero, but the outer binder removes both occurrences.
The remaining indices are one and two. Indeed the free test
requires an index different from zero that is either zero
or one in the first atom, or zero or two in the second.
Eliminating the two zero cases gives the claimed list.
Conversely one and two pass the test by the respective atom.
-/

def Free (k : Nat) : Formula → Prop
  | .member i j => k = i ∨ k = j
  | .equal i j => k = i ∨ k = j
  | .both f g => Free k f ∨ Free k g
  | .neg f => Free k f
  | .someAt i f => k ≠ i ∧ Free k f

def Agrees (f : Formula) (a b : Nat → Y) : Prop :=
  ∀ k, Free k f → a k = b k

theorem example_free (k : Nat) :
    Free k exampleFormula ↔ k = 1 ∨ k = 2 := by
  simp only [exampleFormula, Free]
  constructor
  · rintro ⟨hne, (h | h) | (h | h)⟩
    · exact False.elim (hne h)
    · exact Or.inl h
    · exact False.elim (hne h)
    · exact Or.inr h
  · rintro (rfl | rfl) <;> simp

/-!
### 9.24  Exercise. Agreement below a binder

**Problem.** Suppose two assignments agree for an existential
formula binding i. Prove agreement for the body when the
same object replaces both entries at i. Also project
agreement for a conjunction to each conjunct.

**Difficulty.** ★★

**Conceptual hint.** Before insertion the assignments can
differ at the new variable even if it occurs in the body.

**Strategy.** Split a free index of the body according to
whether it equals i. For the conjunction, insert each free
index into the appropriate side of the union.

**Solution.** At i both entries now return the inserted
object. At any other free index k of the body, the inequality
with i makes k free in the entire existential formula. Use
the original agreement there, since insertion left both
entries unchanged. For the first conjunct a free occurrence
gives the left alternative in the free test for the whole
formula. Use the right alternative for the second. Each
application of the original agreement now has its required
hypothesis.
-/

theorem agree_under {a b : Nat → Y} {i : Nat}
    (h : Agrees (.someAt i f) a b) (x : Y) :
    Agrees f (assign a i x) (assign b i x) := by
  intro k hk
  by_cases e : k = i
  · subst k
    rw [assigned, assigned]
  · rw [unassigned _ _ e, unassigned _ _ e]
    exact h k ⟨e, hk⟩

theorem agree_parts {a b : Nat → Y}
    (h : Agrees (.both f g) a b) :
    Agrees f a b ∧ Agrees g a b :=
  ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩

/-!
### 9.25  Locality of evaluation

**Theorem.** Two assignments agreeing for a formula give
equivalent evaluations over the same domain D of sets. The
entries outside the domain need no special treatment. The
domain constrains which witnesses a binder may introduce.

**Proof.** Induct on the formula, keeping both assignments
arbitrary. For an atom its two indices are free. Rewrite
both arguments of membership or equality using agreement.
The resulting comparisons are identical.

For a conjunction, Section 9.24 gives the two agreements.
Apply induction to both. The resulting equivalences
transport the two components of a proof in either direction.
Negation preserves the equivalence because a refutation on
one side can be applied after transporting a proof from the
other.

At a binder compare the two searches using the very same
candidate x in D. By Section 9.24 the reassigned functions
agree for the body, so induction gives equivalent tests for
x. In either direction keep the witness and its domain
membership, and transport the body proof. This reasoning
also covers an empty search domain.
-/

theorem evaluation_agrees (D : Set ZFSet.{0})
    {a b : Nat → ZFSet.{0}} (h : Agrees f a b) :
    evaluateFormula D f a ↔ evaluateFormula D f b := by
  induction f generalizing a b with
  | member i j =>
    rw [evaluateFormula, evaluateFormula, h i (Or.inl rfl),
      h j (Or.inr rfl)]
  | equal i j =>
    rw [evaluateFormula, evaluateFormula, h i (Or.inl rfl),
      h j (Or.inr rfl)]
  | both f g ih ik =>
    obtain ⟨u, w⟩ := agree_parts h
    exact and_congr (ih u) (ik w)
  | neg f ih =>
    exact not_congr (ih h)
  | someAt i f ih =>
    rw [evaluateFormula, evaluateFormula]
    exact exists_congr fun x => and_congr_right fun _ =>
      ih (agree_under h x)

/-!
### 9.26  Locality of forcing

**Theorem.** Fix the collection of names. Agreement on the
free indices preserves forcing at every condition.

**Proof.** Induct with the condition and assignments
arbitrary. The atomic cases again rewrite the two names.
For conjunction project agreement and transport each
forced conjunct. At negation inspect every stronger q. By
induction the two inner forcing assertions at q are
equivalent. Each refusal therefore gives the other.

The binder needs equality of two witness sets. To check a
condition q for membership in either set, keep the same
name x in the collection and compare the two forced bodies
at q. Section 9.24 gives agreement after insertion. Induction
identifies the tests. Extensionality gives equality of the
sets, so their local density at the original condition is
the same. This argument uses neither genericity nor closure
under children.
-/

theorem forcing_agrees (T : Set (NameTree P))
    {w : Nat → NameTree P} (h : Agrees f v w) (p : P) :
    forcesFormula T f v p ↔ forcesFormula T f w p := by
  induction f generalizing v w p with
  | member i j =>
    rw [forcesFormula, forcesFormula, h i (Or.inl rfl),
      h j (Or.inr rfl)]
  | equal i j =>
    rw [forcesFormula, forcesFormula, h i (Or.inl rfl),
      h j (Or.inr rfl)]
  | both f g ih ik =>
    obtain ⟨u, z⟩ := agree_parts h
    exact and_congr (ih u p) (ik z p)
  | neg f ih =>
    rw [forcesFormula, forcesFormula, Refutes, Refutes]
    exact forall_congr' fun q =>
      imp_congr_right fun _ => not_congr (ih h q)
  | someAt i f ih =>
    rw [forcesFormula, forcesFormula]
    have eq : WitnessSet T i f v = WitnessSet T i f w := by
      ext q
      exact exists_congr fun x => and_congr_right fun _ =>
        ih (agree_under h x) q
    exact iff_of_eq (congrArg (LocalDense p) eq)

/-!
### 9.27  Transporting a truth equivalence

Suppose a single filter A already satisfies the equivalence
in Section 9.10 at assignment w. Let v agree with w for the
formula. Then the same filter satisfies the equivalence
at v.

Start with the assertion that some p in A forces the formula
at v. By Section 9.26 we may keep p and its membership in A
while passing between the two forcing assertions. Apply
the known equivalence at w. We have reached evaluation at
the assignment sending k to the value of w at k under A.

On every free index, equal names have equal values by
application of the valuation function. Thus the two
assignments of values agree for the formula. Section 9.25
transports the evaluation back to v over the unchanged
domain. Each step is reversible.

The argument transfers a conclusion. It never has to
identify the two lists of requests that would be used to
build a prepared filter from scratch.
-/

theorem truth_agrees {w : Nat → NameTree P}
    (h : Agrees f v w) (known : FormulaTruth T A f w) :
    FormulaTruth T A f v := by
  have he : Agrees f (value A ∘ v) (value A ∘ w) :=
    fun k hk => congrArg (value A) (h k hk)
  have cond : (∃ p, A p ∧ forcesFormula T f v p) ↔
      ∃ p, A p ∧ forcesFormula T f w p :=
    exists_congr fun p => and_congr_right fun _ =>
      forcing_agrees T h p
  exact cond.trans (known.trans (evaluation_agrees _ he).symm)

/-!
### 9.28  Exercise. An invisible and a visible change

**Problem.** Change the old entry at a variable bound by an
outer existential quantifier. Show that forcing is unchanged.
Then exhibit a free entry whose change reverses a membership
test at a given condition p.

**Difficulty.** ★★★

**Conceptual hint.** A bound occurrence reads an inserted
value. An atomic occurrence can read an old one.

**Strategy.** Start the atomic test with leaves at all
indices and replace just the target by an active gate.

**Solution.** Each index free in the existential formula
differs from the changed index. The assignments agree
there by Section 9.2. Apply Section 9.26. For the test of
membership of zero in one, the initial target is a leaf.
Section 8.13 excludes forced membership. Put a gate labelled
p over a leaf at index one. Index zero still gives the leaf.
The gate is active at p by reflexivity. Section 8.14 reduces
the new comparison to forced equality of a leaf with itself,
which holds by Section 8.12. The atomic calculation makes
sense for any T because no quantifier searches T here.
-/

theorem shadow_forcing (T : Set (NameTree P))
    (v : Nat → NameTree P) (i : Nat) (t : NameTree P)
    (f : Formula) (p : P) :
    forcesFormula T (.someAt i f) (assign v i t) p ↔
      forcesFormula T (.someAt i f) v p :=
  forcing_agrees T (f := .someAt i f)
    (fun _ hk => unassigned v t hk.1) p

theorem free_matters (p : P) (T : Set (NameTree P)) :
    let a := fun _ : Nat => leaf P
    let b := assign a 1 (gate p (leaf P))
    ¬ forcesFormula T (.member 0 1) a p ∧
      forcesFormula T (.member 0 1) b p := by
  dsimp only
  rw [forcesFormula, forcesFormula, assigned,
    unassigned _ _ (by decide : 0 ≠ 1)]
  exact ⟨empty_target p _, (gate_mem_iff p p _ _ le_rfl).mpr
    (forced_refl _ p)⟩

/-!
### 9.29  A finite bound on the indices

Define the *width* of an atom to be one plus the larger of
its two indices. Take the maximum at conjunction. Pass the
width through both negation and binding unchanged. The bound
can keep indices that were removed by binding. We want an
upper bound, without any requirement of minimality.

**Lemma.** Each free index is strictly below the width.

**Proof.** For either kind of atom the index equals one of
the displayed indices, so it is at most their maximum and
strictly below its successor. At conjunction a free occurrence
belongs to one of the two parts. Apply induction there and
use the corresponding inequality with the maximum. At
negation use exactly the same bound. At a binder discard
the inequality with the bound variable and apply induction
to the remaining fact that the index is free in the body.
-/

def width : Formula → Nat
  | .member i j => max i j + 1
  | .equal i j => max i j + 1
  | .both f g => max (width f) (width g)
  | .neg f => width f
  | .someAt _ f => width f

theorem free_lt {k : Nat} (h : Free k f) : k < width f := by
  induction f with
  | member i j | equal i j =>
    rw [Free] at h
    rw [width]
    rcases h with rfl | rfl
    · exact Nat.lt_succ_of_le (le_max_left _ _)
    · exact Nat.lt_succ_of_le (le_max_right _ _)
  | both f g ih ik =>
    rw [Free] at h
    rw [width]
    rcases h with u | z
    · exact lt_of_lt_of_le (ih u) (le_max_left _ _)
    · exact lt_of_lt_of_le (ik z) (le_max_right _ _)
  | neg f ih => exact ih h
  | someAt i f ih => exact ih h.2

/-!
### 9.30  Recording a finite part of an assignment

Take an indexed family L and a default index d. A list of
indices determines an infinite assignment. Read its first
index at zero and the tail at successive positions. Upon
exhausting the list return d forever. Apply L to the result.

**Lemma.** For any prescribed length n, the first n entries
of an assignment in the range of L can be reproduced this
way.

**Proof.** Induct on n with the assignment arbitrary. An
empty list suffices for length zero, since there is no
natural number strictly below zero. For length n plus one,
choose an index i representing the zeroth entry. Apply
induction to the shifted assignment whose entry k is the
original entry at k plus one. It still takes values in the
range. Prepend i to the resulting list.

The new list gives the required entry at zero by the choice
of i. At a successor position below the new bound, the
predecessor lies below n and lookup uses the tail. The
induction hypothesis therefore supplies exactly the
required equality.
-/

def pad (d : I) : List I → Nat → I
  | [], _ => d
  | i :: _, 0 => i
  | _ :: is, n + 1 => pad d is n

theorem cover_prefix (L : I → Y) (d : I) (n : Nat)
    (v : Nat → Y) (h : ∀ i, v i ∈ Set.range L) :
    ∃ xs : List I, ∀ k < n, v k = L (pad d xs k) := by
  induction n generalizing v with
  | zero =>
    exact ⟨[], fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := h 0
    obtain ⟨xs, hx⟩ := ih (fun k => v (k+1)) (fun k => h (k+1))
    refine ⟨i :: xs, ?_⟩
    intro k hk
    cases k with
    | zero => exact hi.symm
    | succ k => exact hx k (Nat.lt_of_succ_lt_succ hk)

/-!
### 9.31  Exercise. A finite representative

**Problem.** Given a formula and an admissible assignment
in the range of L, produce a list representing the assignment
on all free indices. Check the effect of the default on a
two-entry list and compute the width of the opening formula.

**Difficulty.** ★★★

**Conceptual hint.** A bound larger than necessary causes
no problem if every free occurrence lies below it.

**Strategy.** Apply Section 9.30 with the width in place
of n. For the calculation take indices eight and three.

**Solution.** Obtain a list matching the assignment below
the width. A free index lies there by Section 9.29. The
matching equality proves agreement, as required. For the
list beginning with eight and ending with three, index one
discards the first entry and reads three. Index two discards
both and returns the default. In the opening formula the
two widths are two and three. Their maximum is three and
the binder leaves it unchanged. Consequently the second
free parameter at index two really does reach the default
in this short representation. To match arbitrary parameters
use the length-three bound in the construction.
-/

omit [Preorder P] in
theorem represent_assignment (L : I → NameTree P) (d : I)
    (f : Formula) (h : OnDomain (Set.range L) v) :
    ∃ xs : List I, Agrees f v (L ∘ pad d xs) := by
  obtain ⟨xs, hx⟩ := cover_prefix L d (width f) v h
  exact ⟨xs, fun k hk => hx k (free_lt hk)⟩

theorem pad_example (d : Nat) :
    pad d [8, 3] 1 = 3 ∧ pad d [8, 3] 2 = d ∧
      width exampleFormula = 3 :=
  ⟨rfl, rfl, rfl⟩

/-!
### 9.32  A list of instructions for a formula

We now need an external indexing of the formulas themselves.
A *token* is a triple of natural numbers. The first number
selects an operation. Read a script from right to left,
maintaining a list of formulas with its top at the front.

Zero pushes a membership atom, one an equality atom, using
the remaining two numbers as indices. Two takes the top two
entries in order and replaces them by their conjunction.
Three negates the top entry. Four binds the index in the
second field of the token in the top entry. Ignore unknown
operations and instructions missing operands.

To write a script for a compound formula, place its operation
first, followed by the script for its body or by the two
scripts in left to right order. The right script of a
conjunction runs first. This order will leave the left
operand above the right when the operation is executed.
Unused fields in our own scripts are zero.
-/

abbrev Token := Nat × Nat × Nat

def assemble : Token → List Formula → List Formula
  | (0, i, j), s => .member i j :: s
  | (1, i, j), s => .equal i j :: s
  | (2, _, _), f :: g :: s => .both f g :: s
  | (3, _, _), f :: s => .neg f :: s
  | (4, i, _), f :: s => .someAt i f :: s
  | _, s => s

def script : Formula → List Token
  | .member i j => [(0, i, j)]
  | .equal i j => [(1, i, j)]
  | .both f g => (2, 0, 0) :: (script f ++ script g)
  | .neg f => (3, 0, 0) :: script f
  | .someAt i f => (4, i, 0) :: script f

/-!
### 9.33  Why the decoder works

**Theorem.** Running the script of f on any initial stack
leaves f on top of that very stack.

**Proof.** Induct on f. An atom pushes itself. For a
conjunction the right fold over a concatenation first
processes the second script and then the first. Induction
for the second script puts the right operand on the stack.
Use induction for the first script with this enlarged
stack. The conjunction instruction now consumes the two
new entries in order and pushes the required expression.
For negation and binding the body script leaves exactly
one new entry, which the first token transforms as required.

A decoder can therefore start on the empty stack and read
the first result, using equality of variable zero with
itself if the result list is empty. On a script we wrote,
the stack theorem gives a singleton with the original
formula on top. The default is never used in this case.
The stronger statement about arbitrary stacks was needed
even though the final decoder always starts with none.
-/

theorem script_stack (f : Formula) (s : List Formula) :
    (script f).foldr assemble s = f :: s := by
  induction f generalizing s with
  | member i j | equal i j => rfl
  | both f g ih ik =>
    rw [script, List.foldr_cons, List.foldr_append, ik, ih]
    rfl
  | neg f ih =>
    rw [script, List.foldr_cons, ih]
    rfl
  | someAt i f ih =>
    rw [script, List.foldr_cons, ih]
    rfl

def parseScript (ts : List Token) : Formula :=
  (ts.foldr assemble []).headD (.equal 0 0)

theorem parse_script (f : Formula) : parseScript (script f) = f := by
  rw [parseScript, script_stack]
  rfl

/-!
### 9.34  Exercise. Two ways to read the same result

**Problem.** Write out the script for the formula of
Section 9.1. Give distinct token lists with the same decoded
formula. Can two different formulas produce identical
scripts under our encoder?

**Difficulty.** ★★★

**Conceptual hint.** The decoder has a default for the empty
stack and an instruction may lack operands.

**Strategy.** Try a conjunction instruction by itself.
For the encoder question apply the decoder to an equality
of scripts.

**Solution.** Write the binder of zero, conjunction,
membership of zero in one, negation, and equality of zero
with two. The five triples are displayed below. On an empty
stack a lone conjunction instruction cannot consume any
operands and leaves the stack empty. It gives the same
default as the empty script, although a nonempty list differs
from the empty list. On the other hand, equal scripts give
equal decoded results. Section 9.33 reduces those results
to the original two formulas, proving that the encoder is
injective.
-/

theorem sample_script :
    script exampleFormula =
      [(4, 0, 0), (2, 0, 0), (0, 0, 1), (3, 0, 0), (1, 0, 2)] ∧
    parseScript [(2, 0, 0)] = parseScript [] ∧
    ([(2, 0, 0)] : List Token) ≠ [] :=
  ⟨rfl, rfl, List.cons_ne_nil _ _⟩

theorem script_injective : Function.Injective script := by
  intro f g h
  have e := congrArg parseScript h
  rw [parse_script, parse_script] at e
  exact e

/-!
### 9.35  Scheduling every finite question

Fix the family L, an index d and external encodings of the
index and condition types. One query now consists of a token
list, a list of indices and a natural number n. Decode the
first list to a formula. Use the second to construct a
padded assignment as in Section 9.30. Return entry n of the
schedule from Section 9.16 for this pair.

Suppose a filter visits these queries, meaning that it hits
every dense entry. Fix any formula f and list of indices.
For each n use the query with the script of f, the chosen
list and n. Section 9.33 reduces the decoded formula to f.
The resulting visit condition at n is precisely the one for
the desired schedule. Applying Section 9.18 gives preparation
at the padded assignment.

Repeated queries and scripts that use the default do not
interfere with this proof. Every intended entry has an
explicit index in the larger family.
-/

abbrev Query (I : Type) := List Token × List I × Nat

def allRequests [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I) (q : Query I) : Set P :=
  formulaRoster L (parseScript q.1) (L ∘ pad d q.2.1) q.2.2

theorem all_prepared [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I)
    (h : Visits A (allRequests L d)) (f : Formula) (xs : List I) :
    Prepared (Set.range L) A f (L ∘ pad d xs) := by
  apply visits_prepare
  intro n
  have hit := h (script f, xs, n)
  simp only [allRequests, parse_script] at hit
  exact hit

/-!
### 9.36  One filter, all assignments

Call the truth equivalence *uniform* for a filter if it
holds for every formula at every admissible assignment.
Assume closure of the range of L under children, atomic
genericity for the filter and visits to the requests of
Section 9.35. We keep the external encodings and default
index used there. Then truth is uniform for this filter.

Fix an arbitrary formula and admissible assignment. By
Section 9.31 choose a list whose padded assignment agrees
for the formula. Each of its entries is admissible, with
the padded index itself as witness. Section 9.35 gives
preparation for this particular representative. Together
with closure, atomic genericity and admissibility this
allows us to apply Section 9.14.

We have obtained the equivalence at the representative.
Section 9.27 transports it to the original assignment. The
representative may depend on the chosen formula. The filter
has stayed fixed throughout the argument.
-/

def UniformTruth (T : Set (NameTree P)) (B : P → Prop) : Prop :=
  ∀ (f : Formula) (v : Nat → NameTree P), OnDomain T v →
    FormulaTruth T B f v

theorem uniform_of_visits [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I)
    (closed : ClosedNames (Set.range L))
    (gen : RelativeGeneric A (AtomicTests (Set.range L)))
    (h : Visits A (allRequests L d)) :
    UniformTruth (Set.range L) A := by
  intro f v hv
  obtain ⟨xs, eq⟩ := represent_assignment L d f hv
  have adm : OnDomain (Set.range L) (L ∘ pad d xs) :=
    fun k => ⟨pad d xs k, rfl⟩
  apply truth_agrees eq
  exact formula_truth closed gen adm (all_prepared L d h f xs)

/-!
### 9.37  A simultaneous existence theorem

**Theorem.** Suppose L lists a collection closed under
children, with a specified default index. Assume external
encodings of its index type and the preorder of conditions.
Through every condition there is an atomic generic filter
for this collection with uniform truth.

**Proof.** Combine the atomic requests from Section 8.32
and the family of Section 9.35 using a disjoint sum of
indices. The second index type uses only finite lists,
triples and natural numbers. Mathlib supplies encodings of
lists and products from encodings of their entries. The
sum is therefore eligible for Section 4.7.

Start at the prescribed condition. Section 4.7 gives a
filter containing it and visiting the combined family.
Project the visits by Section 9.17. Each atomic test is
represented in the first list by Section 8.32, giving
atomic genericity. The second projection gives uniform
truth by Section 9.36. The quantifiers now put the choice
of filter before the formula and the assignment.
-/

def UniformSupply (T : Set (NameTree P)) : Prop :=
  ∀ p : P, ∃ B, RelativeGeneric B (AtomicTests T) ∧
    UniformTruth T B ∧ B p

theorem uniform_supply [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I)
    (closed : ClosedNames (Set.range L)) :
    UniformSupply (Set.range L) := by
  intro p
  let K := Sum.elim (atomicRoster L) (allRequests L d)
  obtain ⟨B, hb, hp, hits⟩ := generic_for_codes K p
  obtain ⟨atms, forms⟩ := visits_split (show Visits B K from hits)
  have gen : RelativeGeneric B (AtomicTests (Set.range L)) := by
    refine ⟨hb, ?_⟩
    intro U hu
    rw [← roster_tests] at hu
    obtain ⟨j, rfl⟩ := hu
    exact atms j
  exact ⟨B, gen, uniform_of_visits L d closed gen forms, hp⟩

/-!
### 9.38  Exercise. Keeping the class of filters fixed

**Problem.** This section asks for a criterion independent
of a changing list of formulas. Given uniform supply as
in Section 9.37 and an admissible assignment, prove that p
forces f exactly when f holds in every uniformly truthful
atomic generic filter through p.

**Difficulty.** ★★★★★

**Conceptual hint.** The filter chosen for a stronger
condition still contains p.

**Strategy.** Use density closure for the reverse direction
and combine two members of the same filter.

**Solution.** If p forces f, take p as the witness in the
uniform equivalence for any of the stated filters. Conversely
fix q below p. Choose such a filter through q. It contains
p by weakening, so evaluation gives truth there. Uniform
truth produces r in this filter forcing f. Directedness
gives a common strengthening u of q and r in the filter.
By Section 9.7 it inherits forcing from r. This supplies
density below p, and Section 9.21 finishes the proof.
-/

theorem uniform_semantics (supply : UniformSupply T)
    (hv : OnDomain T v) (f : Formula) (p : P) :
    forcesFormula T f v p ↔
      ∀ B, RelativeGeneric B (AtomicTests T) →
        UniformTruth T B → B p → TrueAt T B f v := by
  constructor
  · intro h B _ truth hp
    exact (truth f v hv).mp ⟨p, hp, h⟩
  · intro h
    apply formula_closure
    intro q hq
    obtain ⟨B, gen, truth, bq⟩ := supply q
    have result := h B gen truth (gen.1.2.1 p q bq hq)
    obtain ⟨r, br, fr⟩ := (truth f v hv).mpr result
    obtain ⟨u, _, uq, ur⟩ := gen.1.2.2 q r bq br
    exact ⟨u, formula_persistent T f v fr ur, uq⟩

/-!
### 9.39  Disjunction as an abbreviation

We often want to reason about alternatives, implications
and universal statements without adding primitive clauses
to every induction. Write the disjunction of f and g as
the negation of the conjunction of their negations. Express
implication by denying that f holds while g fails. Finally write a universal assertion
as the denial of an existential counterexample.

First check the reading of disjunction under evaluation.
Suppose the two negations cannot both hold. If f holds we
are done. Otherwise a denial of g would supply the forbidden
pair. By classical contradiction g holds. Conversely a
proof of either f or g contradicts its corresponding denial
in that pair.

This is a calculation with truth in a fixed structure.
Section 9.44 will ask the corresponding question about a
condition. Keep track of which step here used a case split
on truth at that structure.
-/

def eitherF (f g : Formula) : Formula :=
  .neg (.both (.neg f) (.neg g))

def arrowF (f g : Formula) : Formula :=
  .neg (.both f (.neg g))

def everyF (i : Nat) (f : Formula) : Formula :=
  .neg (.someAt i (.neg f))

theorem either_read (D : Set ZFSet.{0}) (a : Nat → ZFSet.{0}) :
    evaluateFormula D (eitherF f g) a ↔
      evaluateFormula D f a ∨ evaluateFormula D g a := by
  change (¬ (¬ evaluateFormula D f a ∧ ¬ evaluateFormula D g a)) ↔ _
  constructor
  · intro h
    by_cases u : evaluateFormula D f a
    · exact Or.inl u
    · exact Or.inr (Classical.byContradiction fun z => h ⟨u, z⟩)
  · rintro (u | z) h
    · exact h.1 u
    · exact h.2 z

/-!
### 9.40  Exercise. Reading implication and universality

**Problem.** Prove the intended evaluation clauses for
the last two abbreviations of Section 9.39, including the
domain restriction on universal quantification.

**Difficulty.** ★★★

**Conceptual hint.** Determine what would make a proposed
conclusion false.

**Strategy.** For implication fix a proof of the antecedent.
For universality fix a candidate and its membership in D.

**Solution.** Given the denial of a true antecedent paired
with a false consequent, suppose the antecedent holds.
Denying the consequent supplies the forbidden pair, so the
consequent follows classically. Conversely a function taking
the antecedent to the consequent contradicts the negative
component of any such pair.

For the universal assertion, fix x in D. Failure of the body
at the assignment updated with x would make x a witness to
the excluded existential statement. Classical contradiction
gives the body. Conversely an existential counterexample
comes with a member of D. Apply the universal hypothesis to
that very member to obtain a contradiction.
-/

theorem arrow_read (D : Set ZFSet.{0}) (a : Nat → ZFSet.{0}) :
    evaluateFormula D (arrowF f g) a ↔
      (evaluateFormula D f a → evaluateFormula D g a) := by
  change (¬ (evaluateFormula D f a ∧ ¬ evaluateFormula D g a)) ↔ _
  constructor
  · intro no y
    exact Classical.byContradiction fun n => no ⟨y, n⟩
  · exact fun h k => k.2 (h k.1)

theorem every_read (D : Set ZFSet.{0}) (a : Nat → ZFSet.{0})
    (i : Nat) :
    evaluateFormula D (everyF i f) a ↔
      ∀ x ∈ D, evaluateFormula D f (assign a i x) := by
  rw [everyF, evaluateFormula, evaluateFormula]
  constructor
  · intro no x hx
    exact Classical.byContradiction fun n => no ⟨x, hx, n⟩
  · rintro h ⟨x, hx, n⟩
    exact n (h x hx)

/-!
### 9.41  Double negation at a condition

**Lemma.** For every assignment and every collection of
names, forcing a double negation is equivalent to forcing
the original formula.

**Proof.** Suppose p forces the double negation. For each
q below p ask whether some r below q forces the formula.
If one does, use r. If none does, q forces the negation
of the formula. This contradicts the hypothesis at p
applied to q. We have established local density below p.
Section 9.21 converts it to forcing at p.

For the converse suppose p forces the formula. Take any q
below p. By persistence q forces the formula too. A forced
negation at q would forbid exactly this instance, since
q strengthens itself. Thus p forces the double negation.

The first direction passes through density closure. Merely
finding one refinement that forces the formula would not
justify a conclusion at p.
-/

theorem force_double_neg (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T (.neg (.neg f)) v p ↔
      forcesFormula T f v p := by
  constructor
  · intro h
    apply formula_closure
    intro q hq
    by_cases yes : ∃ r, r ≤ q ∧ forcesFormula T f v r
    · obtain ⟨r, hr, u⟩ := yes
      exact ⟨r, u, hr⟩
    · have refuse : Refutes q (forcesFormula T f v) :=
        fun r hr u => yes ⟨r, hr, u⟩
      exact False.elim (h q hq refuse)
  · intro h q hq no
    exact no q le_rfl (formula_persistent T f v h hq)

/-!
### 9.42  The scope of implication

At p the implication from f to g is forced exactly when
every q below p that forces f also forces g. We need the
universal quantifier over stronger conditions because the
antecedent may become available only later.

Suppose p forces the implication and q below p forces f.
To obtain g at q, use Section 9.41. Given r below q that
forces the negation of g, persistence carries f to r.
Together these two assertions violate the implication at
p since r also strengthens p. This proves the required
double negation at q.

Conversely, suppose the stated transfer holds below p.
A strengthening q violating the defining refusal would
force f and the negation of g. Apply the transfer to
obtain g at q. The forced negation excludes that proof
by reflexivity. Hence p forces the implication.
-/

theorem force_arrow (T : Set (NameTree P)) (f g : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T (arrowF f g) v p ↔
      ∀ q, q ≤ p → forcesFormula T f v q →
        forcesFormula T g v q := by
  constructor
  · intro h q hq y
    apply (force_double_neg T g v q).mp
    intro r hr n
    exact h r (le_trans hr hq)
      ⟨formula_persistent T f v y hr, n⟩
  · intro h q hq bad
    exact bad.2 q le_rfl (h q hq bad.1)

/-!
### 9.43  Universal forcing and individual names

Forcing a universal statement at p is equivalent to forcing
each instance at p, with the inserted name ranging over T.

Suppose p forces the universal statement. Fix x in T. To
force its instance, apply Section 9.41. If q below p forced
the negation of this instance, every r below q would inherit
the negation. Use r itself and x at each such step. This
gives local density of counterexample witnesses below q.
Consequently q forces an existential counterexample,
contrary to the universal assertion at p.

Conversely let p force every instance. If q below p forces
an existential counterexample, apply its density clause
to q itself. We obtain r below q and a name x in T whose
instance is negated at r. The instance forced at p for
this x persists to r, contradicting the negation there.
The argument does not require that T have a member before
the existential hypothesis supplies one.
-/

theorem force_every (T : Set (NameTree P)) (i : Nat) (f : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T (everyF i f) v p ↔
      ∀ x ∈ T, forcesFormula T f (assign v i x) p := by
  constructor
  · intro h x hx
    apply (force_double_neg _ _ _ _).mp
    intro q hq n
    apply h q hq
    intro r hr
    have no := formula_persistent T (.neg f) (assign v i x) n hr
    exact ⟨r, ⟨x, hx, no⟩, le_rfl⟩
  · intro all q hq bad
    obtain ⟨r, ⟨x, hx, no⟩, hr⟩ := bad q le_rfl
    have yes := formula_persistent T f (assign v i x)
      (all x hx) (le_trans hr hq)
    exact no r le_rfl yes

/-!
### 9.44  Exercise. What a forced alternative supplies

**Problem.** Characterize forcing the disjunction of f and
g at p by local density below p of conditions forcing at
least one of the two formulas.

**Difficulty.** ★★★★

**Conceptual hint.** A complete absence of either kind of
witness on a cone gives two refusals at its base.

**Strategy.** For the forward direction look below an
arbitrary q below p. For the reverse direction challenge
a proposed pair of refusals with a density witness.

**Solution.** Suppose the disjunction is forced. If some r
below q forces either part, take r. Otherwise any proof of
f at a refinement of q would supply the excluded alternative,
so q forces the negation of f. The same argument applies to
g. This contradicts the defining clause for the disjunction
at p. Conversely if q below p forces both negations, density
gives r below q forcing one part. The corresponding refusal
excludes this. No such q exists, as required.
-/

theorem force_either (T : Set (NameTree P)) (f g : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T (eitherF f g) v p ↔
      LocalDense p {q | forcesFormula T f v q ∨
        forcesFormula T g v q} := by
  constructor
  · intro h q hq
    by_cases e : ∃ r, r ≤ q ∧
        (forcesFormula T f v r ∨ forcesFormula T g v r)
    · obtain ⟨r, hr, side⟩ := e
      exact ⟨r, side, hr⟩
    · have nf : Refutes q (forcesFormula T f v) :=
        fun r hr y => e ⟨r, hr, Or.inl y⟩
      have ng : Refutes q (forcesFormula T g v) :=
        fun r hr y => e ⟨r, hr, Or.inr y⟩
      exact False.elim (h q hq ⟨nf, ng⟩)
  · intro d q hq no
    obtain ⟨r, side, hr⟩ := d q hq
    rcases side with y | z
    · exact no.1 r hr y
    · exact no.2 r hr z

/-!
### 9.45  A split below the base

Every condition forces the disjunction of f and its
negation. Indeed Section 9.8 gives, below every refinement,
a further condition forcing f or refuting it. That is exactly
the local density required by Section 9.44.

Now suppose a and b strengthen p but have no common
strengthening. Assign the leaf to zero and the gate with
label a over a leaf to every other index. Let f test
membership of variable zero in variable one. Neither f nor
its negation is forced at p.

If p forced f, Section 8.16 would make a reachable below p.
At the refinement b this would give a common strengthening
of b and a. If p forced the negation, its refusal would
apply at a. Yet at a the gate is active, so Section 8.14
reduces the membership test to forced equality of the leaf
with itself. Section 8.12 supplies that equality.
-/

theorem excluded_middle_forced (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T (eitherF f (.neg f)) v p := by
  apply (force_either _ _ _ _ _).mpr
  intro q _
  exact decide_dense (forcesFormula T f v) q

def gateAssignment (a : P) (i : Nat) : NameTree P :=
  if i = 0 then leaf P else gate a (leaf P)

theorem split_gate (T : Set (NameTree P)) {a b : P}
    (ha : a ≤ p) (hb : b ≤ p) (apart : ¬ Joint b a) :
    ¬ forcesFormula T (.member 0 1) (gateAssignment a) p ∧
    ¬ forcesFormula T (.neg (.member 0 1)) (gateAssignment a) p := by
  constructor
  · intro yes
    exact apart ((gate_self_iff p a (leaf P)).mp yes b hb)
  · intro no
    apply no a ha
    exact (gate_mem_iff a a _ _ le_rfl).mpr (forced_refl _ a)

/-!
### 9.46  Exercise. Three conditions suffice

**Problem.** Exhibit a forced disjunction with neither side
forced, using an admissible assignment on a closed domain.

**Difficulty.** ★★★★★

**Conceptual hint.** Smaller sets leave fewer possible
answers. Exclude the empty set.

**Strategy.** Use nonempty Boolean subsets ordered by
inclusion and the names of Section 8.40.

**Solution.** Both singletons strengthen the full set.
A common refinement contains an answer. Inclusion would
make it both true and false. Use the true singleton for a
and the false one for b in Section 9.45. Its assignment
uses only the leaf and the gate, listed at false and true
in Section 8.40. That section gives closure. Section 9.45
forces the disjunction at the full set and the incompatible
singletons exclude forcing either side there.
-/

abbrev Cell := {s : Set Bool // s.Nonempty}

def whole : Cell := ⟨Set.univ, true, Set.mem_univ _⟩

def point (x : Bool) : Cell := ⟨{x}, x, rfl⟩

theorem point_apart : ¬ Joint (point false) (point true) := by
  rintro ⟨r, hr, kr⟩
  obtain ⟨b, hb⟩ := r.property
  have hn : b = false := hr hb
  have hy : b = true := kr hb
  exact Bool.false_ne_true (hn.symm.trans hy)

theorem undecided_either :
    let T := Set.range (twoNames (point true))
    let v := gateAssignment (point true)
    let f := Formula.member 0 1
    OnDomain T v ∧ ClosedNames T ∧
    forcesFormula T (eitherF f (.neg f)) v whole ∧
    ¬ forcesFormula T f v whole ∧
    ¬ forcesFormula T (.neg f) v whole := by
  refine ⟨?_, two_closed _, excluded_middle_forced _ _ _ _, ?_⟩
  · intro i
    unfold gateAssignment
    split
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · exact split_gate _ (a := point true) (b := point false) (p := whole)
      (Set.subset_univ _) (Set.subset_univ _)
      point_apart

/-!
## 10. Preservation of axioms

### 10.1  What a value domain inherits

A relation may look different when its quantifiers are
restricted to a collection. To test extensionality, for
example, we can ask only about members that belong to that
collection. In which circumstances will we see all the
members we need?

Use the transitivity condition of Section 5.25 for actual
set membership. A *transitive domain* M contains every
member y of each x in M. Here M is a collection of sets
in our external mathematics. We make no assertion that M
is itself an element of that collection.

**Proposition.** The value domain of a collection closed
under children is transitive for every selector.

**Proof.** Write x as the value of a name t in the
collection. Section 6.22 represents y in x as the value
of a child with a selected label. Closure puts this child
in the collection. Its value therefore belongs to the
domain. Once we have the child, we may discard the
selection proof. Neither directedness nor genericity
entered the argument.
-/

abbrev Domain := Set ZFSet.{0}

def TransitiveDomain (D : Domain) : Prop :=
  ∀ x ∈ D, ∀ y, y ∈ x → y ∈ D

omit [Preorder P] in
theorem domain_transitive (closed : ClosedNames T) (A : P → Prop) :
    TransitiveDomain (valueDomain A T) := by
  rintro _ ⟨t, ht, rfl⟩ y hy
  obtain ⟨i, _, e⟩ := (value_mem A t y).mp hy
  exact ⟨childAt t i, closed t ht i, e⟩

/-!
### 10.2  Extensionality with restricted tests

Say that x and y have *the same members in M* when for
every z in M, membership of z in x is equivalent to
membership of z in y. This is the comparison an observer
limited to M can perform.

**Theorem.** For x and y in a transitive domain M, this
restricted comparison is equivalent to equality.

**Proof.** Suppose the comparison succeeds. Apply ambient
extensionality, now considering an arbitrary z. If z
belongs to x then transitivity applied to x places z in M.
We can use the forward implication of the comparison at
z to deduce membership in y. Conversely, if z belongs to
y then transitivity applied to y gives the permission to
use the reverse implication. Thus every ambient membership
test agrees and extensionality gives equality.

Conversely, replace y by x. At each z in M the comparison
is an equivalence of a proposition with itself. This
argument explains why the two domain assumptions in the
forward proof are used at different points.
-/

variable {M : Domain} {x y : ZFSet.{0}}

def SameMembers (M : Domain) (x y : ZFSet.{0}) : Prop :=
  ∀ z ∈ M, z ∈ x ↔ z ∈ y

theorem internal_ext (tr : TransitiveDomain M) (hx : x ∈ M)
    (hy : y ∈ M) : SameMembers M x y ↔ x = y := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · exact fun hz => (h z (tr x hx z hz)).mp hz
    · exact fun hz => (h z (tr y hy z hz)).mpr hz
  · rintro rfl z _
    exact Iff.rfl

/-!
### 10.3  Exercise. A missing test object

**Problem.** Exhibit distinct objects of one domain which
have the same members inside it.

**Difficulty.** ★★★

**Conceptual hint.** Try to hide the only member of a
singleton from the range of the observer.

**Strategy.** Start with the empty set a. Put b, the
singleton of the singleton of a, next to a in the domain.

**Solution.** The empty set has no members. The only possible
member of b is the singleton of a. It cannot be a, since it
contains a and a is empty. It cannot equal b either, since
it would then belong to itself. Consequently both membership
tests fail on every object of the displayed domain. Yet a
differs from b, since the singleton of a belongs to b and
cannot belong to a. This is exactly the missing test.
-/

def hiddenDomain : Domain := {∅, {{∅}}}

theorem hidden_members :
    let a : ZFSet.{0} := ∅
    let b : ZFSet.{0} := {{∅}}
    a ∈ hiddenDomain ∧ b ∈ hiddenDomain ∧
      SameMembers hiddenDomain a b ∧ a ≠ b := by
  refine ⟨Or.inl rfl, Or.inr rfl, ?_, ?_⟩
  · intro z hz
    constructor
    · exact fun h => False.elim (ZFSet.notMem_empty z h)
    · intro h
      have e : z = ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mp h
      subst z
      rcases hz with h0 | h2
      · have u : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) :=
          ZFSet.mem_singleton.mpr rfl
        rw [show ({∅} : ZFSet.{0}) = ∅ from h0] at u
        exact False.elim (ZFSet.notMem_empty _ u)
      · exact False.elim (ZFSet.mem_irrefl ({{∅}} : ZFSet.{0})
          (ZFSet.mem_singleton.mpr (Eq.symm h2)))
  · intro e
    have u : ({∅} : ZFSet.{0}) ∈ ({{∅}} : ZFSet.{0}) :=
      ZFSet.mem_singleton.mpr rfl
    rw [← e] at u
    exact ZFSet.notMem_empty _ u

/-!
### 10.4  Writing the comparison in the object language

The restricted comparison in Section 10.2 was a predicate
in the surrounding mathematics. To use the forcing theorem
we need a formula of the syntax introduced in Section 9.1.

Express a biconditional as the conjunction of the forward
and reverse implications. Section 9.40 interprets these
as functions in the corresponding directions. A pair of
such functions yields an equivalence, and projecting the
two directions of an equivalence gives the pair back.

Use variables zero and one for the candidate sets. Bind
two universally, testing the biconditional between its
membership in zero and its membership in one. By the
universal evaluation rule this tests each z in M. At the
updated assignment, variable two returns z. The other
two variables keep their former values because their
indices differ from two. The resulting comparison is
precisely the one in Section 10.2.
-/

def iffF (f g : Formula) : Formula :=
  .both (arrowF f g) (arrowF g f)

def sameF : Formula :=
  everyF 2 (iffF (.member 2 0) (.member 2 1))

theorem iff_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M (iffF f g) a ↔
      (evaluateFormula M f a ↔ evaluateFormula M g a) := by
  rw [iffF, evaluateFormula, arrow_read, arrow_read]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem same_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M sameF a ↔ SameMembers M (a 0) (a 1) := by
  rw [sameF, every_read]
  simp [iff_read, evaluateFormula, assign, SameMembers]

/-!
### 10.5  The extensionality sentence

Bind zero and one universally around the implication from
the comparison of Section 10.4 to equality of zero and one.
The three distinct indices are important. The inner binder
must not overwrite either of the objects being compared.

To evaluate the sentence, first choose x in M and then y
in M. The second update leaves x at zero, and sets one to
y. Section 9.40 interprets the arrow as implication.
Section 10.4 interprets its antecedent at these two
entries. The equality atom reads exactly x and y.
Consequently evaluation asks whether all pairs with the
same members in M are equal.

For transitive M, fix such a pair and the comparison.
The forward implication in Section 10.2 gives equality.
This proves the sentence at any initial assignment. The
calculation has made no choice of values for unused
parameters.
-/

def extensionalityF : Formula :=
  everyF 0 (everyF 1 (arrowF sameF (.equal 0 1)))

theorem extensionality_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M extensionalityF a ↔
      ∀ x ∈ M, ∀ y ∈ M, SameMembers M x y → x = y := by
  rw [extensionalityF, every_read]
  simp only [every_read, arrow_read, same_read]
  simp [evaluateFormula, assign]

theorem extensionality_holds (tr : TransitiveDomain M)
    (a : Nat → ZFSet.{0}) :
    evaluateFormula M extensionalityF a :=
  (extensionality_read M a).mpr
    (fun _ hx _ hy => (internal_ext tr hx hy).mp)

/-!
### 10.6  From evaluation back to forcing

**Theorem.** Let T be closed under children and have
uniform supply as in Section 9.37. At every admissible
assignment every condition forces the extensionality
sentence.

**Proof.** Use the reverse implication of Section 9.38.
For any of the filters B in that criterion the value domain
is transitive by Section 10.1. Apply Section 10.5 to this
domain and the assignment obtained by evaluating the names.
This proves the required interpretation in B and completes
the argument.

Notice the two roles of hypotheses. Transitivity alone
settled the evaluation. The supply of filters is used to
pass from all these evaluations back to forcing at the
base. When T is the range of an indexed family with
encodable indices and conditions and a specified default
index, Section 9.37 constructs this supply from closure.
Substitution in the first result gives the second theorem
below without assuming an internal forcing relation.
-/

theorem forced_extensionality (closed : ClosedNames T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T extensionalityF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ _ _
  exact extensionality_holds (domain_transitive closed B) _

theorem forced_ext_encoded [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I)
    (closed : ClosedNames (Set.range L))
    (hv : OnDomain (Set.range L) v) (p : P) :
    forcesFormula (Set.range L) extensionalityF v p :=
  forced_extensionality closed (uniform_supply L d closed) hv p

/-!
### 10.7  Finding the empty set without naming it

**Lemma.** A transitive domain M containing an object x
contains the empty set.

**Proof.** Use membership induction on x, proving the
conditional assertion that membership of x in M entails
membership of the empty set in M. Suppose the assertion
is available for every member of an object u in M. If u
is empty, replace the desired empty set by u. Otherwise
choose w in u. Transitivity puts w in M, so the induction
hypothesis at w gives the result.

The proof finds an empty value without postulating that a
particular syntactic name has been included. It does use
a starting object. At the opposite extreme an empty family
of names gives the empty domain for every selector. A
value in such a domain would require a name in the empty
family. Conversely an object in the empty set supplies a
contradiction from which the reverse inclusion follows.
-/

theorem empty_in_transitive (tr : TransitiveDomain M) (hx : x ∈ M) :
    (∅ : ZFSet.{0}) ∈ M := by
  revert hx
  refine ZFSet.inductionOn
    (p := fun z => z ∈ M → (∅ : ZFSet.{0}) ∈ M) x ?_
  intro u ih hu
  rcases ZFSet.eq_empty_or_nonempty u with e | ⟨w, hw⟩
  · rw [← e]
    exact hu
  · exact ih w hw (tr u hu w hw)

theorem no_names (B : X → Prop) :
    valueDomain B ∅ = ∅ := by
  ext u
  constructor
  · rintro ⟨t, ht, _⟩
    exact False.elim ht
  · intro h
    exact False.elim h

/-!
### 10.8  An existential sentence

Express the empty set sentence by asking for an object at
index zero with no member at index one. The existential
binder chooses an x in M. The universal binder then
tests every y in M. The second update leaves x in place,
so the negated atom says exactly that y is absent from x.

**Proposition.** For a transitive domain this sentence is
true precisely when the domain is nonempty.

**Proof.** Any witness to the existential assertion is
already a member of the domain. For the converse take an
object in the domain. Section 10.7 puts the ambient empty
set there. Use it as witness. For each tested object the
ambient empty set has no such member, which proves the
negated atom.

Only the reverse implication used transitivity. In
particular the sentence asks for a witness and cannot be
settled by inspecting universal assertions alone.
-/

def emptyF : Formula :=
  .someAt 0 (everyF 1 (.neg (.member 1 0)))

theorem empty_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M emptyF a ↔ ∃ x ∈ M, ∀ y ∈ M, y ∉ x := by
  rw [emptyF, evaluateFormula]
  simp only [every_read]
  simp [evaluateFormula, assign]

theorem empty_iff (tr : TransitiveDomain M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M emptyF a ↔ M.Nonempty := by
  rw [empty_read]
  constructor
  · rintro ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨∅, empty_in_transitive tr hx,
      fun y _ => ZFSet.notMem_empty y⟩

/-!
### 10.9  Exercise. Where is the starting object?

**Problem.** Under the hypotheses of Section 10.6 prove
that each condition forces the empty set sentence. Check its
evaluation on an empty domain.

**Difficulty.** ★★★★

**Conceptual hint.** A total assignment admissible for T
already selects names in T.

**Strategy.** At each filter of the semantic criterion use
the value of entry zero. Apply Section 10.8 only after
establishing transitivity.

**Solution.** Invoke Section 9.38. For any filter B under
consideration, Section 10.1 supplies transitivity. The
value of the zeroth name belongs to the value domain, with
that name and its admissibility as witnesses. Section 10.8
therefore gives evaluation. This works at every required
filter. On the other hand, evaluation in the empty domain
would produce an object in the empty collection by the
existential clause. There is no such object. An arbitrary
initial assignment of external sets cannot fix the absence
of a quantified witness.
-/

theorem forced_empty_set (closed : ClosedNames T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T emptyF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ _ _
  apply (empty_iff (domain_transitive closed B) _).mpr
  exact ⟨value B (v 0), v 0, hv 0, rfl⟩

theorem empty_not_valid (a : Nat → ZFSet.{0}) :
    ¬ evaluateFormula ∅ emptyF a := by
  intro h
  obtain ⟨_, hx, _⟩ := (empty_read ∅ a).mp h
  exact hx

/-!
### 10.10  A minimal member

For x in M call y an *internal minimal member* of x if y
lies in M and in x, and no z in M belonging to x also
belongs to y. This is the conclusion required by the
foundation sentence for a nonempty object.

**Proposition.** Let M be transitive and let x in M differ
from the empty set. Then x has an internal minimal member.

**Proof.** Apply ambient regularity to x. It provides y
in x whose intersection with x is empty. Transitivity
places y in M. Now suppose a candidate z in M belongs
to both x and y. By the membership rule for intersection
it belongs to their intersection. Replace that intersection
by the empty set, obtaining a contradiction.

We used ambient regularity to find an object. We used
transitivity only to place the object inside the domain.
The hypothesis here is expressed as ambient inequality
with the empty set. To apply this result inside a sentence
we will need to translate the premise of that sentence
as carefully as its conclusion.
-/

def MinimalIn (M : Domain) (x y : ZFSet.{0}) : Prop :=
  y ∈ M ∧ y ∈ x ∧ ∀ z ∈ M, z ∈ x → z ∉ y

theorem internal_foundation (tr : TransitiveDomain M)
    (hx : x ∈ M) (h : x ≠ ∅) : ∃ y, MinimalIn M x y := by
  obtain ⟨y, hy, dis⟩ := ZFSet.regularity x h
  refine ⟨y, tr x hx y hy, hy, ?_⟩
  intro z _ hzx hzy
  have hz : z ∈ x ∩ y := ZFSet.mem_inter.mpr ⟨hzx, hzy⟩
  rw [dis] at hz
  exact ZFSet.notMem_empty _ hz

/-!
### 10.11  The premise and witness of foundation

Use a formula saying that variable zero has a member.
Bind one existentially and test membership of one in
zero. At initial assignment a this asks for an object z
in M belonging to a at zero. Inserting the witness at
one leaves zero untouched.

The conclusion uses the same witness position but has its
own binder. Ask for a member y of the object at zero and
require that every object at two belonging to the object
at zero be absent from y. The universal binder at two
ranges over M. It leaves the object and its candidate
member at zero and one intact.

After applying the implication clause to each candidate at
two, we obtain exactly the three requirements of
Section 10.10. The existential domain restriction supplies
the first requirement. Membership in the original set
supplies the second. The universal assertion supplies the
third. Notice that the existential in the premise does
not choose the minimal member in the conclusion.
-/

def hasEntryF : Formula := .someAt 1 (.member 1 0)

def minimalF : Formula :=
  .someAt 1 (.both (.member 1 0)
    (everyF 2 (arrowF (.member 2 0) (.neg (.member 2 1)))))

theorem has_entry_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M hasEntryF a ↔ ∃ z ∈ M, z ∈ a 0 := by
  simp [hasEntryF, evaluateFormula, assign]

theorem minimal_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M minimalF a ↔
      ∃ y, MinimalIn M (a 0) y := by
  rw [minimalF, evaluateFormula]
  simp only [evaluateFormula, every_read, arrow_read]
  simp [MinimalIn, assign]

/-!
### 10.12  Exercise. Force the foundation sentence

**Problem.** Assemble the foundation sentence from
Section 10.11. Prove it in every transitive domain and
transfer it to forcing as in Section 10.6.

**Difficulty.** ★★★★

**Conceptual hint.** You need only one direction from
having a visible member to ambient nonemptiness.

**Strategy.** Bind zero universally around an implication.
Use the witness of its premise to rule out equality with
the empty set.

**Solution.** The universal clause now tests each x in M.
By Section 10.11 the implication takes a member z of x in
M to the existence of an internal minimal member of x.
If x were empty then z would belong to the empty set.
Section 10.10 applies to x and supplies the conclusion.
Finally Section 9.38 reduces the forcing assertion to these
evaluations, and Section 10.1 gives transitivity at every
filter used in that criterion.
-/

def foundationF : Formula :=
  everyF 0 (arrowF hasEntryF minimalF)

theorem foundation_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M foundationF a ↔
      ∀ x ∈ M, (∃ z ∈ M, z ∈ x) → ∃ y, MinimalIn M x y := by
  simp only [foundationF, every_read, arrow_read,
    has_entry_read, minimal_read, assigned]

theorem foundation_holds (tr : TransitiveDomain M)
    (a : Nat → ZFSet.{0}) : evaluateFormula M foundationF a := by
  apply (foundation_read M a).mpr
  rintro x hx ⟨z, _, hz⟩
  apply internal_foundation tr hx
  intro e
  rw [e] at hz
  exact ZFSet.notMem_empty z hz

theorem forced_foundation (closed : ClosedNames T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T foundationF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ _ _
  exact foundation_holds (domain_transitive closed B) _

/-!
### 10.13  Why transitivity does not give pairs

The *internal pairing property* asks that any x and y in M
have a representative z in M whose members in M are exactly
x and y. Allow x and y to coincide.

Take M containing just the empty set. Transitivity holds
because an alleged member of its only object would belong
to the empty set. But pairing the empty set with itself
would require a z in M containing the empty set. This
contradicts the fact that z itself is empty.

This example occurs among our value domains. Take only the
leaf. Closure under children holds since an index for a
child would have the empty type. Every value is empty by
Section 6.24, and conversely the leaf represents that empty
set for any selector. Thus even a closed collection can
lack a name for a required pair.
-/

def PairsInside (M : Domain) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M,
    ∀ w ∈ M, w ∈ z ↔ w = x ∨ w = y

theorem singleton_domain :
    TransitiveDomain ({∅} : Domain) ∧ ¬ PairsInside {∅} := by
  constructor
  · intro b hb a ha
    have e : b = ∅ := hb
    rw [e] at ha
    exact False.elim (ZFSet.notMem_empty a ha)
  · intro pairs
    obtain ⟨z, hz, h⟩ := pairs ∅ rfl ∅ rfl
    have mem := (h ∅ rfl).mpr (Or.inl rfl)
    rw [show z = ∅ from hz] at mem
    exact ZFSet.notMem_empty ∅ mem

omit [Preorder P] in
theorem only_leaf (A : P → Prop) :
    ClosedNames {leaf P} ∧ valueDomain A {leaf P} = {∅} := by
  constructor
  · rintro t (e : t = leaf P)
    subst t
    intro i
    exact Empty.elim i
  · ext z
    constructor
    · rintro ⟨t, (e : t = leaf P), rfl⟩
      subst t
      exact blank_value A
    · intro hz
      exact ⟨leaf P, rfl, (blank_value A).trans (Eq.symm hz)⟩

/-!
### 10.14  Building a pair under a guard

Let p be selected. To construct an unordered pair of values,
place the two names under the same label p. Use Boolean
slots, with true leading to s and false to t. The two
slots have distinct indices even when the child names
coincide.

**Lemma.** The value of this new tree is the unordered
pair of the two child values.

**Proof.** By extensionality, test an arbitrary z.
Section 6.22 says that membership in the new value is
witnessed by a selected slot with child value z. At false
we get equality with the value of t. At true we get equality
with the value of s. Either equality places z in the pair.
Conversely, if z equals the value of s use the true slot.
If it equals the value of t use false. In both cases the
selection hypothesis activates the slot. Reverse the given
equality to match the child-value convention.
-/

def pairTree (p : X) (s t : NameTree X) : NameTree X :=
  guarded (fun _ : Bool => p) (fun b => if b then s else t)

theorem pair_value {A : X → Prop} {p : X} (hp : A p)
    (s t : NameTree X) :
    value A (pairTree p s t) = {value A s, value A t} := by
  apply ZFSet.ext
  intro z
  rw [value_mem, ZFSet.mem_pair]
  constructor
  · rintro ⟨i, _, e⟩
    change Bool at i
    cases i with
    | false => exact Or.inr e.symm
    | true => exact Or.inl e.symm
  · rintro (e | e)
    · exact ⟨true, hp, e.symm⟩
    · exact ⟨false, hp, e.symm⟩

/-!
### 10.15  Exercise. How much selection is needed?

**Problem.** Assume T contains the pair tree of any two of
its names at every guard. Find a sufficient selection
hypothesis for internal pairing and compare the value of a
diagonal pair with a single gate.

**Difficulty.** ★★★

**Conceptual hint.** Both slots can use the same label.

**Strategy.** Pick one selected p before the values to be
paired. For the diagonal compare both trees with a singleton.

**Solution.** A nonempty selector suffices. Choose p in
it and let s and t represent the proposed values. Closure
places their pair tree at p in T. Its value lies in the
domain and by Section 10.14 is the ambient pair. The
ambient membership rule holds for every tested member of
the domain, as required. If both children are s, the
ambient pair reduces to the singleton of the value of s.
Section 6.25 identifies this singleton with the value of
the single gate at p. The two constructions have different
slot presentations but give the same set.
-/

def PairClosed (T : Set (NameTree P)) : Prop :=
  ∀ p : P, ∀ s ∈ T, ∀ t ∈ T, pairTree p s t ∈ T

omit [Preorder P] in
theorem domain_pairs (build : PairClosed T) (active : ∃ p, A p) :
    PairsInside (valueDomain A T) := by
  obtain ⟨p, hp⟩ := active
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  refine ⟨value A (pairTree p s t),
    ⟨pairTree p s t, build p s hs t ht, rfl⟩, ?_⟩
  intro w _
  rw [pair_value hp, ZFSet.mem_pair]

theorem diagonal_pair {A : X → Prop} {p : X} (hp : A p)
    (s : NameTree X) :
    value A (pairTree p s s) = value A (gate p s) := by
  rw [pair_value hp, ZFSet.pair_eq_singleton, gate_on hp]

/-!
### 10.16  Quantifier order for pairing

Use zero and one for the inputs. The pair witness belongs
at two. Variable three will test membership in it.
Express the test by a biconditional. Membership of three
in two must agree with equality of three to zero or one.

By Section 10.4 and Section 9.39, evaluation of this test
under the universal binder at three is exactly the required
membership equivalence for all objects of M. None of the
indices of the inputs or the witness is overwritten by
that binder.

Place the existential binder at two outside the universal
test. Finally bind zero and one universally on the outside.
The first two choices fix x and y in M, the next chooses
one z in M and the last checks that same z against every
w in M. The update rules leave the earlier choices in
place. The resulting assertion is the internal pairing
property of Section 10.13.
-/

def pairSpecF : Formula :=
  everyF 3 (iffF (.member 3 2) (eitherF (.equal 3 0) (.equal 3 1)))

def pairingF : Formula :=
  everyF 0 (everyF 1 (.someAt 2 pairSpecF))

theorem pair_spec_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M pairSpecF a ↔
      ∀ w ∈ M, w ∈ a 2 ↔ w = a 0 ∨ w = a 1 := by
  simp only [pairSpecF, every_read, iff_read, either_read]
  simp [evaluateFormula, assign]

theorem pairing_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M pairingF a ↔ PairsInside M := by
  simp only [pairingF, every_read]
  simp [evaluateFormula, pair_spec_read, assign, PairsInside]

/-!
### 10.17  Transfer of pairing

Suppose T admits uniform supply and is closed under the
pair construction. Take any admissible assignment. By
Section 9.38 it suffices to evaluate the pairing sentence
in each required filter. Such a filter is nonempty.
Section 10.15 gives the pairing property in its value
domain and Section 10.16 interprets that property as
truth of the sentence.

No appeal to transitivity was needed for this transfer.
One may still need closure under children to establish
uniform supply in an application.

As a test of the other hypothesis, take the collection
containing just the leaf. Section 10.13 gives closure under
children, identifies the value domain with the singleton
of the empty set and proves failure of pairing there.
Section 10.16 therefore gives failure of the sentence,
for every selector and every starting assignment of sets.
-/

theorem forced_pairing (build : PairClosed T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T pairingF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen _ _
  exact (pairing_read _ _).mpr (domain_pairs build gen.1.1)

omit [Preorder P] in
theorem leaf_fails_pairing (A : P → Prop) (a : Nat → ZFSet.{0}) :
    ClosedNames {leaf P} ∧
    ¬ evaluateFormula (valueDomain A {leaf P}) pairingF a := by
  obtain ⟨closed, domain⟩ := only_leaf A
  refine ⟨closed, ?_⟩
  rw [domain, pairing_read]
  exact singleton_domain.2

/-!
### 10.18  Flattening two edges

The union of a value consists of members of its members.
A route to one such object goes through two guards. Which
single guard should a flattened edge carry if the order has
no specified greatest lower bounds?

For each outer slot i and inner slot j take a separate slot
for every q strengthening both labels. Use q as the new
label and keep the grandchild reached along i and j. A
path with incompatible labels produces no new slot.

**Forward inclusion.** Suppose a filter selects a new
slot with grandchild value z. By weakening from q the
filter contains both original labels. The outer slot puts
the child value in the value of the original tree. The
inner slot puts z in that child value. This supplies the
intermediate set required by membership in the union.
This direction uses weakening at each of the two edges.
-/

abbrev PathSlot (t : NameTree P) :=
  Σ i : slots t, Σ j : slots (childAt t i),
    {q : P // q ≤ labelAt t i ∧ q ≤ labelAt (childAt t i) j}

def unionTree (t : NameTree P) : NameTree P :=
  guarded (fun u : PathSlot t => u.2.2.val)
    (fun u => childAt (childAt t u.1) u.2.1)

theorem union_forward (ha : ForcingFilter A) (t : NameTree P)
    {z : ZFSet.{0}} (hz : z ∈ value A (unionTree t)) :
    z ∈ ZFSet.sUnion (value A t) := by
  obtain ⟨u, hu, e⟩ := (value_mem A _ _).mp hz
  change PathSlot t at u
  obtain ⟨i, j, q, hq, kq⟩ := u
  have outer := ha.2.1 _ q hu hq
  have inner := ha.2.1 _ q hu kq
  exact ZFSet.mem_sUnion.mpr ⟨value A (childAt t i),
    (value_mem A _ _).mpr ⟨i, outer, rfl⟩,
    (value_mem A _ _).mpr ⟨j, inner, e⟩⟩

/-!
### 10.19  Recovering a flattened slot

**Reverse inclusion.** Let z belong to the union of the
original value. Choose y in that value with z in y.
By Section 6.22 choose an outer slot i with selected
label whose child has value y. Rewrite the membership
of z using this equality. A second application of
Section 6.22 gives an inner slot j with selected label
whose child has value z.

The labels now lie in the same filter. Directedness gives
a selected q strengthening both. The slots i and j,
together with q and its two bounds, form an index in
Section 10.18. The new label is selected and the original
grandchild equality still witnesses the desired membership.

The two inclusions prove equality by ambient extensionality.
Taking all common strengthenings in the construction let
us choose one in the given filter only after the filter
was known.
-/

theorem union_reverse (ha : ForcingFilter A) (t : NameTree P)
    {z : ZFSet.{0}} (hz : z ∈ ZFSet.sUnion (value A t)) :
    z ∈ value A (unionTree t) := by
  obtain ⟨y, hy, hzy⟩ := ZFSet.mem_sUnion.mp hz
  obtain ⟨i, hi, e⟩ := (value_mem A t y).mp hy
  rw [← e] at hzy
  obtain ⟨j, hj, k⟩ := (value_mem A _ z).mp hzy
  obtain ⟨q, hq, qi, qj⟩ := ha.2.2 _ _ hi hj
  apply (value_mem A _ z).mpr
  exact ⟨⟨i, j, q, qi, qj⟩, hq, k⟩

theorem union_value (ha : ForcingFilter A) (t : NameTree P) :
    value A (unionTree t) = ZFSet.sUnion (value A t) :=
  ZFSet.ext fun _ => ⟨union_forward ha t, union_reverse ha t⟩

/-!
### 10.20  Restricting the union witness

The *internal union property* asks for each x in M for a
single u in M such that, for every z in M, membership in u
is equivalent to membership in some y in M belonging to x.

Let the family of names be closed under children and under
the union construction. For a filter, choose t representing
x and use the value of its union tree as u. Closure under
construction places that value in the domain. Section 10.19
identifies it with the ambient union.

Given z in this union, the ambient membership rule gives
an intermediate y in x with z in y. Transitivity from
Section 10.1 puts y in the value domain. Conversely an
internal witness already supplies both memberships needed
for the ambient union, so discard the extra domain proof.
Closure under children and closure under construction have
done separate jobs.
-/

def UnionsInside (M : Domain) : Prop :=
  ∀ x ∈ M, ∃ u ∈ M, ∀ z ∈ M,
    z ∈ u ↔ ∃ y ∈ M, y ∈ x ∧ z ∈ y

theorem domain_unions (closed : ClosedNames T)
    (build : ∀ t ∈ T, unionTree t ∈ T) (ha : ForcingFilter A) :
    UnionsInside (valueDomain A T) := by
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨value A (unionTree t),
    ⟨unionTree t, build t ht, rfl⟩, ?_⟩
  intro z _
  rw [union_value ha, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    have tr := domain_transitive closed A
    exact ⟨y, tr _ ⟨t, ht, rfl⟩ y hy, hy, hz⟩
  · rintro ⟨y, _, hy, hz⟩
    exact ⟨y, hy, hz⟩

/-!
### 10.21  Exercise. Keep the two witnesses separate

**Problem.** Write and interpret the inner test for the
union sentence. The proposed union must work for all z,
but the intermediate y may depend on z.

**Difficulty.** ★★★★

**Conceptual hint.** Reserve different indices for x, u,
z and y, in that order.

**Strategy.** First express the existence of y inside the
membership comparison. Bind z only after constructing
the biconditional.

**Solution.** Put y at three and ask for membership of
three in zero and of two in three. The existential binder
at three ranges over M and leaves zero and two unchanged.
It therefore gives exactly the desired intermediate
witness. Equate that assertion with membership of two in
one by the biconditional of Section 10.4. Bind two
universally to test each z in M while retaining x and u.
The existential quantifier for y remains inside this test.
-/

def inUnionF : Formula :=
  .someAt 3 (.both (.member 3 0) (.member 2 3))

def unionSpecF : Formula :=
  everyF 2 (iffF (.member 2 1) inUnionF)

def unionF : Formula := everyF 0 (.someAt 1 unionSpecF)

theorem in_union_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M inUnionF a ↔
      ∃ y ∈ M, y ∈ a 0 ∧ a 2 ∈ y := by
  simp [inUnionF, evaluateFormula, assign]

theorem union_spec_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M unionSpecF a ↔
      ∀ z ∈ M, z ∈ a 1 ↔ ∃ y ∈ M, y ∈ a 0 ∧ z ∈ y := by
  simp only [unionSpecF, every_read, iff_read, in_union_read]
  simp [evaluateFormula, assign]

/-!
### 10.22  Forcing the union sentence

Put an existential binder at one around the test of
Section 10.21 and bind zero universally outside it. Each
x in M is first assigned to zero. A single u chosen in M
at one leaves zero intact and must pass all the tests
at two. Substituting these assignments in Section 10.21
gives exactly the property of Section 10.20.

Now let T have uniform supply and be closed under children
and the union construction. At any admissible assignment,
every condition forces the union sentence. To prove this
apply Section 9.38. Each filter considered by the criterion
has weakening and directedness. Consequently Section 10.20
applies to give the internal union property, and the reading
just established turns that property into evaluation.

The construction used a witness for each name in the
collection. We have yet to justify such closure in a
specific internal hierarchy.
-/

theorem union_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M unionF a ↔ UnionsInside M := by
  rw [unionF, every_read]
  simp [evaluateFormula, union_spec_read, assign, UnionsInside]

theorem forced_union (closed : ClosedNames T)
    (build : ∀ t ∈ T, unionTree t ∈ T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T unionF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen _ _
  exact (union_read _ _).mpr (domain_unions closed build gen.1)

/-!
### 10.23  Exercise. When the inner gate closes

**Problem.** Place a name under a gate labelled b and then
under a gate labelled a. Suppose a lies in a filter.
Evaluate the flattened union tree according as b is in
the filter or outside it.

**Difficulty.** ★★

**Conceptual hint.** A selected outer gate makes the outer
value a singleton, even if its sole member is empty.

**Strategy.** Use the union identity and compute the union
of a singleton before opening the inner gate.

**Solution.** Section 10.19 gives the union of the value of
the two gates. Section 6.25 turns the outer value into the
singleton of the inner value. The union of that singleton
is the inner value. If b is selected, Section 6.25 gives
the singleton of the original value. If b is absent the
inner value is empty, giving the empty set instead. The
outer membership alone cannot activate the second edge.
-/

theorem two_gates_union (ha : ForcingFilter A) {a b : P}
    (h : A a) (k : A b) (t : NameTree P) :
    value A (unionTree (gate a (gate b t))) = {value A t} := by
  rw [union_value ha, gate_on h, ZFSet.sUnion_singleton, gate_on k]

theorem missing_inner (ha : ForcingFilter A) {a b : P}
    (h : A a) (k : ¬ A b) (t : NameTree P) :
    value A (unionTree (gate a (gate b t))) = ∅ := by
  rw [union_value ha, gate_on h, ZFSet.sUnion_singleton, gate_off k]

/-!
### 10.23a  Exercise. Is upward closure enough?

**Problem.** Give an upward closed, nonempty selector
on the coordinatewise order of pairs of natural numbers
and two accepted labels with no accepted common
strengthening. Require the two labels to be compatible.

**Difficulty.** ★★

**Conceptual hint.** A common strengthening may exist in
the order while lying outside the selector.

**Strategy.** Consider the points with at least one
positive coordinate. Try the two coordinate unit vectors.

**Solution.** Take exactly those points. Positivity of
either coordinate persists under an increase. Both unit
vectors qualify. The origin lies below both, so they are
compatible. Any common strengthening has first coordinate
at most zero from the second vector and second coordinate
at most zero from the first vector. Neither coordinate
can be positive. Thus the selector contains no witness
to directedness for this pair. □
-/

def awayFromOrigin (r : Nat × Nat) : Prop :=
  0 < r.1 ∨ 0 < r.2

theorem no_joint_label :
    (∀ p q, awayFromOrigin q → q ≤ p → awayFromOrigin p) ∧
    awayFromOrigin (1,0) ∧ awayFromOrigin (0,1) ∧
    Joint (1,0) (0,1) ∧
    ¬ ∃ r, awayFromOrigin r ∧ r ≤ (1,0) ∧ r ≤ (0,1) := by
  refine ⟨?_, Or.inl (by decide), Or.inr (by decide),
    ⟨(0,0), by decide, by decide⟩, ?_⟩
  · intro p q h hq
    exact h.imp (fun a => lt_of_lt_of_le a hq.1)
      (fun a => lt_of_lt_of_le a hq.2)
  · rintro ⟨r, hr, h₁, h₂⟩
    exact hr.elim (fun a => a.not_ge h₂.1)
      (fun a => a.not_ge h₁.2)

/-!
### 10.23b  A two-level test of the construction

Can union detect whether a selector really is a filter?
Put the leaf behind a gate labelled q, then put this
gate behind a gate labelled p. We may choose p and q
freely.

**Lemma 10.23b.** For any selector A, the empty set belongs
to the value of the flattened name precisely when some
accepted condition strengthens both p and q.

**Proof.** Each of the two gates has a single slot. The
first two indices in a flattened slot must therefore be
the two unit indices. The remaining data are a condition
r and the two comparisons with p and q. Membership gives
acceptance of r. Conversely, put any such accepted r into
the slot together with those two unit indices. Its child
is the leaf, whose value is empty. □

Notice that we have not appealed to Section 10.18. Its
hypothesis is exactly what we want to investigate.
-/

theorem flattened_gates (A : P → Prop) (p q : P) :
    ∅ ∈ value A (unionTree (gate p (gate q (leaf P)))) ↔
      ∃ r, A r ∧ r ≤ p ∧ r ≤ q := by
  rw [value_mem]
  constructor
  · rintro ⟨⟨_, _, r, hrp, hrq⟩, hr, _⟩
    exact ⟨r, hr, hrp, hrq⟩
  · rintro ⟨r, hr, hrp, hrq⟩
    exact ⟨⟨(), (), r, hrp, hrq⟩, hr, blank_value A⟩

/-!
### 10.23c  Computing the other side

**Lemma 10.23c.** For the same two gates, the empty set
belongs to the union of the evaluated value precisely
when A accepts both p and q.

**Proof.** To witness membership in the union, choose a
member y of the outer value such that the empty set is
in y. The outer membership forces acceptance of p and
identifies y as the value of the inner gate. Its membership
test forces acceptance of q. Conversely, if p and q are
accepted, take the inner value for y. It belongs to the
outer value, and it contains the empty set because the
leaf evaluates to the empty set. □

Comparing the two tests isolates the issue. Flattening
asks for one condition. Taking the union after evaluation
asks two separate questions of the selector.
-/

theorem evaluated_gates (A : X → Prop) (p q : X) :
    ∅ ∈ ZFSet.sUnion (value A (gate p (gate q (leaf X)))) ↔
      A p ∧ A q := by
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨hp, rfl⟩ := (gate_mem A p _ y).mp hy
    exact ⟨hp, ((gate_mem A q _ _).mp hz).1⟩
  · rintro ⟨hp, hq⟩
    refine ⟨value A (gate q (leaf X)), ?_, ?_⟩
    · exact (gate_mem A p _ _).mpr ⟨hp, rfl⟩
    · exact (gate_mem A q _ _).mpr ⟨hq, blank_value A⟩

/-!
### 10.23d  Exercise. A failed union equation

**Problem.** Use the selector of Section 10.23a and the
two unit vectors as labels in the preceding construction.
Give a particular set that distinguishes the two sides
of the union equation.

**Difficulty.** ★★

**Conceptual hint.** Use a membership question that
depends only on a path of length two.

**Strategy.** Apply Lemma 10.23b to one side and Lemma
10.23c to the other. Check the order of the labels.

**Solution.** Take the empty set. It belongs to the union
of the value since both vectors are selected. If it
belonged to the value of the union name, a selected point
would lie below both vectors, contradicting Section 10.23a.
Thus the two sets have different members. □
-/

theorem flat_counterexample :
    let t := gate (1,0) (gate (0,1) (leaf (Nat × Nat)))
    ∅ ∈ ZFSet.sUnion (value awayFromOrigin t) ∧
      ∅ ∉ value awayFromOrigin (unionTree t) := by
  intro t
  obtain ⟨_, hp, hq, _, bad⟩ := no_joint_label
  exact ⟨(evaluated_gates _ _ _).mpr ⟨hp, hq⟩,
    fun h => bad ((flattened_gates _ _ _).mp h)⟩

/-!
### 10.23e  A characterization of filters

**Theorem 10.23e.** A nonempty selector A is a forcing
filter if and only if it passes the following test for
every pair of labels. Build the two gates of Section
10.23b. Test membership of the empty set on the two
sides of the union equation in Section 10.19. The
answers must agree.

**Proof.** A filter satisfies the whole set equality by
Section 10.19. For the converse use Lemmas 10.23b and
10.23c. Agreement says that an accepted common strengthening
exists exactly when both labels are accepted. Its reverse
implication is directedness. For upward closure suppose
q is accepted and q is below p. The point q itself is
an accepted common strengthening of p and q. The forward
implication therefore gives acceptance of p. Nonemptiness
was assumed. □
-/

theorem gate_filter_iff (A : P → Prop) (hne : ∃ p, A p) :
    ForcingFilter A ↔ ∀ p q : P,
      let t := gate p (gate q (leaf P))
      ∅ ∈ value A (unionTree t) ↔ ∅ ∈ ZFSet.sUnion (value A t) := by
  constructor
  · intro ha p q t
    rw [union_value ha]
  · intro test
    have both (p q : P) :
        (∃ r, A r ∧ r ≤ p ∧ r ≤ q) ↔ A p ∧ A q :=
      (flattened_gates A p q).symm.trans
        ((test p q).trans (evaluated_gates A p q))
    refine ⟨hne, ?_, ?_⟩
    · intro p q hq h
      exact ((both p q).mp ⟨q, hq, h, le_rfl⟩).1
    · intro p q hp hq
      exact (both p q).mpr ⟨hp, hq⟩

/-!
### 10.23f  What the gate test cannot detect

**Corollary 10.23f.** For a nonempty selector, the union
equation holds for every name if and only if the selector
is a forcing filter.

**Proof.** If the equation holds for all names, apply it
to the two-gate names and test membership of the empty
set. Theorem 10.23e applies. In the converse direction
Section 10.19 supplies the equation for every
name. □

**Boundary example.** Rejecting every condition passes
every two-gate test but does not define a filter. In fact
neither side of the test can have a witness. One requires
an accepted common strengthening and the other requires
two accepted labels. A filter must contain a condition.
This explains the nonemptiness hypothesis in Theorem 10.23e.
-/

theorem union_filter_iff (A : P → Prop) (hne : ∃ p, A p) :
    (∀ t, value A (unionTree t) = ZFSet.sUnion (value A t)) ↔
      ForcingFilter A := by
  constructor
  · intro h
    apply (gate_filter_iff A hne).mpr
    intro p q t
    rw [h t]
  · exact fun h => union_value h

theorem rejected_gate_test (P : Type) [Preorder P] :
    let A : P → Prop := fun _ => False
    (∀ p q : P, ∅ ∈ value A
      (unionTree (gate p (gate q (leaf P)))) ↔
      ∅ ∈ ZFSet.sUnion (value A (gate p (gate q (leaf P))))) ∧
    ¬ ForcingFilter A := by
  intro A
  constructor
  · intro p q
    rw [flattened_gates, evaluated_gates]
    simp [A]
  · intro h
    obtain ⟨_, bad⟩ := h.1
    exact bad

/-!
### 10.24  Keeping the members satisfying a formula

Separation asks for a subset of a given set. A formula
tests each candidate member, keeping its other parameters
fixed. The first challenge is to construct a name using
only forcing information, before a filter has been chosen.

Fix T, a source name t, a variable i, a formula f and an
assignment v of parameter names. A slot in the new tree
consists of an old slot j and a condition q. Require q to
strengthen the old label and to force f with entry i
replaced by the child at j. Use q as the new guard and
retain the old child.

Unlike the construction for union, we descend only one
edge. The second requirement on q is a formula test. The
name built here is defined externally for the specified T.
Showing that a particular internal collection contains
that name is a further obligation.
-/

abbrev CutSlot (T : Set (NameTree P)) (t : NameTree P)
    (i : Nat) (f : Formula) (v : Nat → NameTree P) :=
  Σ j : slots t, {q : P // q ≤ labelAt t j ∧
    forcesFormula T f (assign v i (childAt t j)) q}

def cutTree (T : Set (NameTree P)) (t : NameTree P)
    (i : Nat) (f : Formula) (v : Nat → NameTree P) : NameTree P :=
  guarded (fun u : CutSlot T t i f v => u.2.val)
    (fun u => childAt t u.1)

/-!
### 10.25  Why every retained member passes

Assume T is closed under children, contains t and admits
the parameter assignment v. Let A be a filter with uniform
truth. Suppose x belongs to the value of the new tree of
Section 10.24. Choose its selected slot, consisting of j
and q. The retained child has value x.

Weakening from q puts the old label in A, so the same j
places x in the original value. Closure under children
puts the retained child in T. Updating the assignment with
this child therefore leaves it admissible by Section 9.4.

The condition q in A forces the updated formula by the
definition of the slot. Uniform truth gives evaluation.
Use the commutation of assignment with valuation from
Section 9.4. The value inserted at i is the value of the
retained child, hence x. We have obtained both the old
membership and the formula test at x.
-/

theorem cut_forward (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) {i : Nat}
    (hx : x ∈ value A (cutTree T t i f v)) :
    x ∈ value A t ∧ evaluateFormula (valueDomain A T) f
      (assign (value A ∘ v) i x) := by
  obtain ⟨u, hu, e⟩ := (value_mem A _ x).mp hx
  change CutSlot T t i f v at u
  obtain ⟨j, q, hq, yes⟩ := u
  have hj := ha.2.1 _ q hu hq
  have on := assign_domain hv i (closed t ht j)
  have read := (good f _ on).mp ⟨q, hu, yes⟩
  unfold TrueAt at read
  rw [value_assign] at read
  change value A (childAt t j) = x at e
  rw [e] at read
  exact ⟨(value_mem A _ _).mpr ⟨j, hj, e⟩, read⟩

/-!
### 10.26  Why every passing member is retained

Keep the hypotheses of Section 10.25 and suppose x belongs
to the old value and satisfies the formula with x inserted
at i. Choose an old selected slot j with child value x.
Again the updated assignment of names is admissible.

Replace x by the child value and use Section 9.4 in the
reverse direction. The test is now evaluation at the
updated assignment of names. Uniform truth supplies a
condition q in A forcing that instance. It may fail to
strengthen the label at j.

Apply directedness to the selected old label and q. We
obtain r in A below both. By Section 9.7 the instance
forced at q persists at r. Thus j together with r,
its bound by the label and this forcing proof forms a slot
of Section 10.24. Its guard is selected and its child still
has value x. This witnesses the required membership.
-/

theorem cut_reverse (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) {i : Nat}
    (hx : x ∈ value A t)
    (read : evaluateFormula (valueDomain A T) f
      (assign (value A ∘ v) i x)) :
    x ∈ value A (cutTree T t i f v) := by
  obtain ⟨j, hj, e⟩ := (value_mem A t x).mp hx
  have on := assign_domain hv i (closed t ht j)
  rw [← e, ← value_assign] at read
  obtain ⟨q, hq, yes⟩ := (good f _ on).mpr read
  obtain ⟨r, hr, rj, rq⟩ := ha.2.2 _ _ hj hq
  have yr := formula_persistent T f _ yes rq
  apply (value_mem A _ _).mpr
  exact ⟨⟨j, r, rj, yr⟩, hr, e⟩

/-!
### 10.27  The exact value of a cut

**Theorem.** Under the hypotheses of Section 10.25 the
value of the new tree is the subset of the original value
selected by the interpreted formula.

**Proof.** Test an arbitrary ambient set z. The membership
rule for separation in the surrounding universe asks for
two facts. First z belongs to the old value. Second the
formula holds in the value domain, with z inserted into
the evaluated assignment. Section 10.25 extracts these
facts from membership in the new value. Section 10.26
uses them to recover membership there. Extensionality
proves equality.

The right side uses ambient separation with a predicate
that refers to the value domain. We have not taken
separation in that domain as a premise. The remaining
question is whether the displayed subset is itself an
object of the domain.
-/

theorem cut_value (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (i : Nat) (f : Formula) :
    value A (cutTree T t i f v) =
      (value A t).sep (fun x =>
        evaluateFormula (valueDomain A T) f
          (assign (value A ∘ v) i x)) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sep]
  exact ⟨cut_forward ha good closed ht hv,
    fun h => cut_reverse ha good closed ht hv h.1 h.2⟩

/-!
### 10.28  Exercise. An instance of separation

**Problem.** For a fixed formula, variable and parameter
assignment, state the internal separation property and
give a sufficient closure hypothesis for it.

**Difficulty.** ★★★★★

**Conceptual hint.** Distinguish equality with the desired
subset from membership of that subset in the domain.

**Strategy.** Require the tree from Section 10.24 to be
available for each source name. Keep the parameters fixed.

**Solution.** For every x in the domain ask for a y there
whose members z in the domain are exactly the members of x
passing the formula with z inserted. Represent x by t.
Under the assumptions of Section 10.25 and closure under
this particular construction the new tree belongs to T.
Its value is therefore available as y. Section 10.27
and the ambient membership rule for separation give the
desired equivalence for every tested z. This proves one
instance at the stated parameters. An application to the
entire scheme must account for all formulas and admissible
parameters.
-/

def Separates (M : Domain) (f : Formula) (i : Nat)
    (a : Nat → ZFSet.{0}) : Prop :=
  ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ M, z ∈ y ↔
    z ∈ x ∧ evaluateFormula M f (assign a i z)

theorem domain_separation (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (hv : OnDomain T v) (i : Nat) (f : Formula)
    (build : ∀ t ∈ T, cutTree T t i f v ∈ T) :
    Separates (valueDomain A T) f i (value A ∘ v) := by
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨value A (cutTree T t i f v),
    ⟨cutTree T t i f v, build t ht, rfl⟩, ?_⟩
  intro z _
  rw [cut_value ha good closed ht hv, ZFSet.mem_sep]

/-!
### 10.29  Representing a sequence of parameters

The result of Section 10.28 starts from names. An observer
working inside the value domain starts from sets. Given an
assignment of sets with each entry in the value domain,
can we choose one assignment of names that evaluates to it?

Unfold membership at an arbitrary index k. It gives a name
in T whose value is the required entry at k. Apply external
choice to these existence proofs, indexed by k, to obtain
a function v. The two parts of the witness specification
give admissibility of v and equality of its value at each
index with the prescribed entry. Function extensionality
yields equality of assignments.

The choices are made in the surrounding mathematics. This
proof supplies neither a choice function inside the value
domain nor an enumeration of all parameters. The latter
would be a very different requirement from representing
one given sequence.
-/

def ParametersIn (M : Domain) (a : Nat → ZFSet.{0}) : Prop :=
  ∀ k, a k ∈ M

omit [Preorder P] in
theorem lift_parameters {a : Nat → ZFSet.{0}}
    (ha : ParametersIn (valueDomain A T) a) :
    ∃ v, OnDomain T v ∧ value A ∘ v = a := by
  have witnesses : ∀ k, ∃ t ∈ T, value A t = a k := ha
  let v := fun k => Classical.choose (witnesses k)
  have spec : ∀ k, v k ∈ T ∧ value A (v k) = a k :=
    fun k => Classical.choose_spec (witnesses k)
  exact ⟨v, fun k => (spec k).1, funext fun k => (spec k).2⟩

/-!
### 10.30  Separation with parameters

Call T *closed under cuts* when for every formula, index
and admissible assignment the tree of Section 10.24 belongs
to T for every source name in T. This is an external
assumption about the availability of the indicated names.

For a domain M, the *separation scheme* here asks for
Section 10.28 at every formula, variable and assignment of
parameters in M. The quantifiers over formulas and
assignments are in our surrounding mathematics.

**Theorem.** Assume closure under children and cuts. Every
filter with uniform truth gives a value domain satisfying
this scheme.

**Proof.** Fix the formula, index and assignment of sets.
Section 10.29 lifts those parameters to an admissible
assignment v of names. Replace the given assignment by the
evaluation of v. The cut closure assumption specializes
to the formula, index and v, precisely the last hypothesis
required in Section 10.28. Apply that result to obtain
the requested separation property.
-/

def CutClosed (T : Set (NameTree P)) : Prop :=
  ∀ (f : Formula) (i : Nat) (v : Nat → NameTree P), OnDomain T v →
    ∀ t ∈ T, cutTree T t i f v ∈ T

def SeparationScheme (M : Domain) : Prop :=
  ∀ (f : Formula) (i : Nat) (a : Nat → ZFSet.{0}),
    ParametersIn M a → Separates M f i a

theorem separation_scheme (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (build : CutClosed T) : SeparationScheme (valueDomain A T) := by
  intro f i a adm
  obtain ⟨v, hv, e⟩ := lift_parameters adm
  rw [← e]
  exact domain_separation ha good closed hv i f (build f i v hv)

/-!
### 10.31  Exercise. Reserve two indices

**Problem.** The formula f tests a candidate by inserting
it at i. Find two further indices j and k, all three
pairwise distinct, such that neither j nor k is free in f.

**Difficulty.** ★★★

**Conceptual hint.** The chosen i need not occur in f.
A bound on free variables alone could therefore select i.

**Strategy.** Take the larger of the width and the successor
of i. Use this maximum and its successor.

**Solution.** Call the maximum j. Because it is at least
the successor of i, it strictly exceeds i. Its successor k
exceeds both previous indices. Also j and k are at least
the width. Either of them occurring freely would contradict
the strict bound of Section 9.29. The construction reserves
an index for the input set and a separate index for the
resulting subset.
-/

def FreshPair (f : Formula) (i j k : Nat) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ¬ Free j f ∧ ¬ Free k f

def firstFresh (f : Formula) (i : Nat) : Nat :=
  max (width f) (i + 1)

theorem fresh_pair (f : Formula) (i : Nat) :
    FreshPair f i (firstFresh f i) (firstFresh f i + 1) := by
  have b : width f ≤ firstFresh f i := le_max_left _ _
  have u : i < firstFresh f i := Nat.lt_of_succ_le
    (le_max_right (width f) (i + 1))
  refine ⟨ne_of_lt u, ne_of_lt (Nat.lt_succ_of_lt u),
    Nat.ne_of_lt (Nat.lt_succ_self _), ?_, ?_⟩
  · intro h
    exact Nat.not_lt_of_le b (free_lt h)
  · intro h
    exact Nat.not_lt_of_le (Nat.le_succ_of_le b) (free_lt h)

/-!
### 10.32  Which updates can the test see?

Fix indices as in Section 10.31. Compare two assignments.
The first starts at a, inserts x at j and y at k and then
inserts the candidate z at i. The second inserts just z at i.
These assignments agree for f.

Indeed take a free index r of f. If r equals i, both
assignments return z by their final update. Otherwise r
differs from j because j is not free. It likewise differs
from k. Remove the update at i on both sides, then remove
the updates at k and j from the first side. The two
expressions both read the original entry at r.

The argument is independent of the kind of objects assigned.
For use with sets, Section 9.25 now turns this agreement
into equivalence of the two evaluations. The next calculation
will use it under the three binders.
-/

theorem fresh_updates {i j k : Nat} (h : FreshPair f i j k)
    (a : Nat → Y) (x y z : Y) :
    Agrees f (assign (assign (assign a j x) k y) i z)
      (assign a i z) := by
  obtain ⟨_, _, _, nj, nk⟩ := h
  intro r hr
  by_cases e : r = i
  · subst r
    rw [assigned, assigned]
  · have dj : r ≠ j := by
      intro dr
      subst r
      exact nj hr
    have dk : r ≠ k := by
      intro dr
      subst r
      exact nk hr
    rw [unassigned _ _ e, unassigned _ _ e, unassigned _ _ dk,
      unassigned _ _ dj]

/-!
### 10.33  The membership comparison for a cut

The source set occupies j and the proposed subset occupies
k. Bind i universally around a biconditional. Membership
of i in k is to be equivalent to membership of i in j
together with f. Place the two outer binders in source,
then subset, order in the full expression.

To read the comparison after assigning x at j and y at k,
choose a candidate z in M. Section 10.4 turns the two
sides into an equivalence. The left atom tests z in y.
Indeed the last update leaves k unchanged. On the right
the first atom tests z in x because j differs from both
later indices.

The remaining conjunct is evaluated under all three
updates. By Section 10.32 and Section 9.25 this is
equivalent to evaluation at the original parameters with
only z inserted at i. Substitution gives exactly the
desired membership characterization for every z in M.
-/

def cutSpecF (i j k : Nat) (f : Formula) : Formula :=
  everyF i (iffF (.member i k) (.both (.member i j) f))

def separationF (i j k : Nat) (f : Formula) : Formula :=
  everyF j (.someAt k (cutSpecF i j k f))

theorem cut_spec_read (M : Domain) (a : Nat → ZFSet.{0})
    {i j k : Nat} (h : FreshPair f i j k) (x y : ZFSet.{0}) :
    evaluateFormula M (cutSpecF i j k f) (assign (assign a j x) k y) ↔
      ∀ z ∈ M, z ∈ y ↔
        z ∈ x ∧ evaluateFormula M f (assign a i z) := by
  rw [cutSpecF, every_read]
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro _
  have sub := evaluation_agrees M (fresh_updates h a x y z)
  obtain ⟨ij, ik, jk, _, _⟩ := h
  rw [iff_read, evaluateFormula, evaluateFormula, evaluateFormula,
    sub]
  simp [assign, Ne.symm ij, Ne.symm ik, jk]

/-!
### 10.34  Exercise. Read the full instance

**Problem.** Show that the formula obtained by binding j
universally and k existentially in Section 10.33 evaluates
to separation for the stated formula and assignment.

**Difficulty.** ★★★★

**Conceptual hint.** The assignment may contain parameters
at indices other than i, j and k. Keep them fixed.

**Strategy.** Choose x in the outer universal clause. Compare
the two existential assertions using the very same y.

**Solution.** For each x in M, Section 9.40 interprets the
outer binder by insertion at j. The existential clause then
asks for y in M and updates the resulting assignment at k.
For each fixed y, the assertion left to check is precisely
the comparison of Section 10.33. Use its equivalence in
both directions while retaining y and its domain proof.
Quantifying over x proves the equivalence with the property
of Section 10.28. In particular the subset witness may
depend on x but is fixed before we test its members.
-/

theorem separation_read (M : Domain) (a : Nat → ZFSet.{0})
    {i j k : Nat} (h : FreshPair f i j k) :
    evaluateFormula M (separationF i j k f) a ↔ Separates M f i a := by
  rw [separationF, every_read]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  rw [evaluateFormula]
  exact exists_congr fun y => and_congr_right fun _ =>
    cut_spec_read M a h x y

/-!
### 10.35  Forcing every separation instance

**Theorem.** Suppose T is closed under children and cuts
and admits uniform supply. Fix an admissible assignment v.
For every formula f and variable i, each condition forces
the corresponding instance with the two fresh indices of
Section 10.31.

**Proof.** Use the semantic criterion of Section 9.38. Take
a filter B from that criterion. The two indices are fresh,
so Section 10.34 reduces the required evaluation to
separation in its value domain with parameters obtained by
evaluating v. For each k the name v at k represents the
corresponding parameter. Its membership in T follows from
admissibility. Apply Section 10.30 using these parameters,
the filter laws, uniform truth and the two closures.

This is one external theorem with f as an argument. It does
not add a quantifier over codes of formulas to the language.
The construction of a family satisfying the hypotheses
remains a separate issue.
-/

theorem forced_separation (closed : ClosedNames T)
    (build : CutClosed T) (supply : UniformSupply T)
    (hv : OnDomain T v) (p : P) (i : Nat) (f : Formula) :
    forcesFormula T
      (separationF i (firstFresh f i) (firstFresh f i + 1) f) v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen good _
  apply (separation_read _ _ (fresh_pair f i)).mpr
  have adm : ParametersIn (valueDomain B T) (value B ∘ v) :=
    fun k => ⟨v k, hv k, rfl⟩
  exact separation_scheme gen.1 good closed build f i _ adm

/-!
### 10.36  Exercise. Capture changes the answer

**Problem.** Show why the new source index must be fresh.
Choose a formula and a candidate so that also updating a
free parameter changes the candidate test itself.

**Difficulty.** ★★★

**Conceptual hint.** Use an equality atom with one entry
for the candidate and the other for the parameter.

**Strategy.** Assign the empty set everywhere and then
change just the parameter to its singleton.

**Solution.** Let the test compare zero and one for
equality. With the empty candidate inserted at zero and the
original assignment, both entries are empty. If one first
assigns the singleton of the empty set to index one and
then inserts the same candidate, the test compares the
empty set with its singleton. They differ because the
singleton contains the empty set while the empty set has
no members. The calculation works over any domain since
the atom has no search binder. It isolates the failed step
in Section 10.32 when one of the proposed fresh indices is
in fact free.
-/

theorem capture_changes_test (M : Domain) :
    let a : Nat → ZFSet.{0} := fun _ => ∅
    let f := Formula.equal 0 1
    evaluateFormula M f (assign a 0 ∅) ∧
      ¬ evaluateFormula M f (assign (assign a 1 {∅}) 0 ∅) := by
  refine ⟨rfl, ?_⟩
  change ¬ (∅ : ZFSet.{0}) = {∅}
  intro h
  have u : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) :=
    ZFSet.mem_singleton.mpr rfl
  rw [← h] at u
  exact ZFSet.notMem_empty _ u

/-!
### 10.37  Testing inclusion inside the domain

An internal power set must account for the subsets present
in the domain. First isolate the subset test. Say that x
is *contained in y inside M* if each z in M belonging to
x also belongs to y.

**Lemma.** For transitive M and x in M, internal containment
is equivalent to ambient inclusion of x in y. There is no
need to assume y in M for this particular comparison.

**Proof.** Suppose internal containment holds and take any
ambient z in x. Apply transitivity to x to place z in M.
Now the internal test at z supplies membership in y.
Conversely ambient inclusion gives membership in y for any
z in x, so in particular for the ones in M.

When this lemma is used with the quantifiers for power
sets, the tested subset must first be chosen in the domain.
Replacing its membership comparison by ambient inclusion
does not remove that restriction on the choice of subset.
-/

def containedIn (M : Domain) (x y : ZFSet.{0}) : Prop :=
  ∀ z ∈ M, z ∈ x → z ∈ y

theorem contained_iff (tr : TransitiveDomain M) (hx : x ∈ M) :
    containedIn M x y ↔ x ⊆ y := by
  rw [ZFSet.subset_def]
  constructor
  · intro test z hz
    exact test z (tr x hx z hz) hz
  · intro sub z _ hz
    exact sub hz

/-!
### 10.38  Exercise. Trim a candidate

**Problem.** Given two names t and s in T, construct from
the cut operation a name for the intersection of their
values. Prove that the value of s is recovered when it
is a subset of the value of t.

**Difficulty.** ★★★★

**Conceptual hint.** Use membership in the second set as
the test on members of the first.

**Strategy.** Use zero for the candidate, one for the
parameter, and the constant assignment of s. Assume child
closure and a filter with uniform truth.

**Solution.** The assignment is admissible since s lies
in T. By Section 10.27 membership of z in this cut asks
for membership in the value of t together with the test
at z. The variable at zero reads z and the one at one
still reads the value of s. This is the membership rule
for intersection, so extensionality gives equality. Under
the subset hypothesis intersection with the larger set
returns the smaller set. Applying this identity gives the
second assertion.
-/

def trimTree (T : Set (NameTree P)) (t s : NameTree P) :=
  cutTree T t 0 (.member 0 1) (fun _ => s)

theorem trim_value (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hs : s ∈ T) :
    value A (trimTree T t s) = value A t ∩ value A s := by
  have adm : OnDomain T (fun _ => s) := fun _ => hs
  rw [trimTree, cut_value ha good closed ht adm]
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sep, ZFSet.mem_inter]
  rfl

theorem trim_subset (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hs : s ∈ T) (h : value A s ⊆ value A t) :
    value A (trimTree T t s) = value A s := by
  rw [trim_value ha good closed ht hs]
  exact ZFSet.inter_eq_right_of_subset h

/-!
### 10.39  Collecting the trimmed names

Suppose L indexes T. For a fixed name t in T and condition p,
construct a tree with one slot for each index j, all labelled
p. In slot j place the cut from Section 10.38 formed with t
and the name at j. In particular the indexing type here
must be small enough to be the slot type of a name.

**Forward inclusion.** For a filter with uniform truth and
T closed under children, each member x of this tree's value
is a subset of the value of t. Indeed, a selected slot
identifies x with the value of its cut. The name placed
at index j lies in the range by that very index. Thus the
calculation of Section 10.38 applies, identifying x with
the intersection of the two values. Membership in this
intersection supplies membership in the first factor.

No separate assumption that p is selected was needed for
this inclusion. The initial membership witness already
came from a selected slot.
-/

def powerTree (L : I → NameTree P) (p : P) (t : NameTree P) :=
  guarded (fun _ : I => p)
    (fun j => trimTree (Set.range L) t (L j))

theorem power_forward (L : I → NameTree P) (ha : ForcingFilter A)
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (hx : x ∈ value A (powerTree L p t)) :
    x ⊆ value A t := by
  obtain ⟨j, _, e⟩ := (value_mem A _ x).mp hx
  change I at j
  change value A (trimTree (Set.range L) t (L j)) = x at e
  rw [← e, trim_value ha good closed ht (show L j ∈ Set.range L
    from ⟨j, rfl⟩), ZFSet.subset_def]
  intro z hz
  exact (ZFSet.mem_inter.mp hz).1

/-!
### 10.40  Which subsets are recovered?

Fix the setting of Section 10.39 and now assume the outer
label p belongs to the filter. Let x be an object of the
value domain and a subset of the value of t. Its domain
membership supplies a name s and an index j representing
s in the family. Replace s by that indexed name and x by
its value.

The cut in slot j has exactly this value by the second
calculation in Section 10.38. The index, the selection of p
and the equality of values witness membership in the new
tree's value. We did not need any enumeration of all
ambient subsets.

The *internal power set property* asks that each object x
of M have a witness u in M such that for every z in M,
membership of z in u is equivalent to internal containment
of z in x. Membership of the witness itself in M remains
to be checked.
-/

theorem power_reverse (L : I → NameTree P) (ha : ForcingFilter A)
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (hp : A p) (hx : x ∈ valueDomain A (Set.range L))
    (sub : x ⊆ value A t) : x ∈ value A (powerTree L p t) := by
  obtain ⟨s, ⟨j, rfl⟩, rfl⟩ := hx
  apply (value_mem A _ _).mpr
  have hj : L j ∈ Set.range L := ⟨j, rfl⟩
  exact ⟨j, hp, trim_subset ha good closed ht hj sub⟩

def PowersInside (M : Domain) : Prop :=
  ∀ x ∈ M, ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x

/-!
### 10.41  Exercise. Put the witness in the domain

**Problem.** Complete the internal power set argument under
closure of the indexed range under children and under the
construction of Section 10.39. Assume a filter with uniform
truth for this range.

**Difficulty.** ★★★★★

**Conceptual hint.** A single outer label works simultaneously
for all the trimmed names.

**Strategy.** Choose any member p of the filter. Use the
internal containment lemma only after the subset candidate
is known to belong to the value domain.

**Solution.** Represent the input set by t. Construction
closure gives the new tree at p in the range, hence its
value is available as u. For z in the domain, transitivity
from Section 10.1 gives the comparison of Section 10.37.
The forward implication now follows from Section 10.39.
The converse uses p in the filter and the hypothesis that
z is in the domain, exactly as required in Section 10.40.
-/

def PowerClosed (L : I → NameTree P) : Prop :=
  ∀ p : P, ∀ t ∈ Set.range L, powerTree L p t ∈ Set.range L

theorem domain_powers (L : I → NameTree P) (ha : ForcingFilter A)
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (build : PowerClosed L) :
    PowersInside (valueDomain A (Set.range L)) := by
  obtain ⟨p, hp⟩ := ha.1
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨value A (powerTree L p t),
    ⟨powerTree L p t, build p t ht, rfl⟩, ?_⟩
  intro z hz
  rw [contained_iff (domain_transitive closed A) hz]
  exact ⟨power_forward L ha good closed ht,
    power_reverse L ha good closed ht hp hz⟩

/-!
### 10.42  The inner power set test

Place the input at zero, its proposed power set at one and
the candidate subset at two. To test inclusion bind three
universally around the implication from membership in two
to membership in zero. Section 9.40 interprets both the
universal binder and the implication. Updating three leaves
the two compared objects unchanged. The resulting property
is internal containment of the candidate in the input.

Next equate that test with membership of two in one using
the biconditional of Section 10.4. Bind two universally.
In each instance the chosen object now occupies two and
the input and proposed power set stay in place. The
assertion is exactly the required agreement on all
candidate subsets of the domain. A candidate that fails
the subset test must also fail the membership test.
-/

def subsetF : Formula := everyF 3 (arrowF (.member 3 2) (.member 3 0))

def powerSpecF : Formula := everyF 2 (iffF (.member 2 1) subsetF)

def powerF : Formula := everyF 0 (.someAt 1 powerSpecF)

theorem subset_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M subsetF a ↔ containedIn M (a 2) (a 0) := by
  simp only [subsetF, every_read, arrow_read]
  simp [evaluateFormula, assign, containedIn]

theorem power_spec_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M powerSpecF a ↔
      ∀ z ∈ M, z ∈ a 1 ↔ containedIn M z (a 0) := by
  simp only [powerSpecF, every_read, iff_read, subset_read]
  simp [evaluateFormula, assign]

/-!
### 10.43  From the witness to forcing

The full sentence quantifies universally over the input and
then existentially over its proposed power set. Substitute
the inner comparison of Section 10.42. For each x in M a
single u in M must pass that comparison for all candidates.
This gives the internal power set property of Section 10.40
in both directions.

Assume uniform supply for the indexed range, child closure
and closure under the construction of Section 10.39. The
semantic criterion of Section 9.38 reduces forcing of this
sentence at an admissible assignment to truth in the
specified filters. Each has the required filter laws and
uniform truth. Section 10.41 therefore supplies the property,
and our reading of the sentence gives evaluation.

This argument neither identifies u with the entire ambient
power set nor proves construction closure for a ground
model. In particular the external list L used to define
the tree would require justification in such an application.
-/

theorem power_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M powerF a ↔ PowersInside M := by
  rw [powerF, every_read]
  simp [evaluateFormula, power_spec_read, assign, PowersInside]

theorem forced_power (L : I → NameTree P)
    (closed : ClosedNames (Set.range L)) (build : PowerClosed L)
    (supply : UniformSupply (Set.range L))
    (hv : OnDomain (Set.range L) v) (p : P) :
    forcesFormula (Set.range L) powerF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen good _
  exact (power_read _ _).mpr (domain_powers L gen.1 good closed build)

/-!
### 10.44  A name for each number

Suppose we can name zero. Whenever we have named x, suppose
we can also name its successor, the set obtained by adding x
itself to its members. Starting with the empty set and
performing this operation any prescribed finite number of
times gives the *finite ordinals*. Write F(n) for the result
after n steps. Does this already give an object satisfying
infinity in the value domain?

The question distinguishes two uses of a natural number.
The index n belongs to our language of construction. The
object F(n) is a set. Our first goal is to determine every
member of that set without using any theory of infinite
ordinals.

By the definition of insertion, F(n) is a member of its
successor. This also distinguishes the two sets. If they
were equal, replacing the successor by F(n) in this
membership statement would contradict irreflexivity of
membership. This proves growth between neighbors. Comparing
distant stages will require more information.
-/

def finiteOrd : Nat → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (finiteOrd n) (finiteOrd n)

theorem finiteOrd_step (n : Nat) :
    finiteOrd n ∈ finiteOrd (n + 1) ∧
      finiteOrd n ≠ finiteOrd (n + 1) := by
  have h : finiteOrd n ∈ finiteOrd (n + 1) :=
    ZFSet.mem_insert _ _
  refine ⟨h, fun e => ?_⟩
  rw [← e] at h
  exact ZFSet.mem_irrefl _ h

/-!
### 10.45  The contents of a finite stage

**Proposition.** A set x belongs to F(n) precisely when x is
F(k) for some k strictly below n.

**Proof.** Induct on the stage. At zero, membership in the
empty set and the existence of an earlier natural number
are both impossible. For the successor, insertion allows two
cases. Equality to F(n) supplies index n. Membership in F(n)
supplies an earlier index by induction, still below the new
bound.

Conversely, an index strictly below the successor of n is
at most n. In case of strict inequality the induction
hypothesis gives membership in the old set, which persists
under insertion. Equality gives exactly the added point.
The orientation of equality in the witness is from F(k)
to x. The test for insertion reads it in reverse.
-/

theorem finiteOrd_mem (x : ZFSet.{0}) (n : Nat) :
    x ∈ finiteOrd n ↔ ∃ k < n, finiteOrd k = x := by
  induction n with
  | zero =>
    exact ⟨fun h => False.elim (ZFSet.notMem_empty _ h),
      fun ⟨k, hk, _⟩ => False.elim (Nat.not_lt_zero k hk)⟩
  | succ n ih =>
    rw [finiteOrd, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (e | ⟨k, hk, e⟩)
      · exact ⟨n, Nat.lt_succ_self _, e.symm⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, e⟩
    · rintro ⟨k, hk, e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
      · exact Or.inr ⟨k, h, e⟩
      · exact Or.inl e.symm

/-!
### 10.46  Exercise. Recover the order

**Problem.** Prove that F is injective and that membership
of F(i) in F(j) is equivalent to strict inequality of indices.

**Difficulty.** ★★★

**Conceptual hint.** Use irreflexivity before trying to
identify the witness in Section 10.45.

**Strategy.** Split a proposed equality by trichotomy of
the indices. Then return to the membership test.

**Solution.** If i is smaller, F(i) belongs to F(j) by
Section 10.45. Equality gives self-membership of F(j).
If j is smaller the reversed membership gives the same
contradiction. Thus the indices coincide. Now membership
supplies a k below j with F(k) equal to F(i), so injectivity
gives k equal to i. Conversely i itself is a witness when
i is smaller than j.
-/

theorem finiteOrd_injective : Function.Injective finiteOrd := by
  intro i j e
  rcases Nat.lt_trichotomy i j with h | h | h
  · have u := (finiteOrd_mem (finiteOrd i) j).mpr ⟨i, h, rfl⟩
    rw [e] at u
    exact False.elim (ZFSet.mem_irrefl _ u)
  · exact h
  · have u := (finiteOrd_mem (finiteOrd j) i).mpr ⟨j, h, rfl⟩
    rw [e] at u
    exact False.elim (ZFSet.mem_irrefl _ u)

theorem finiteOrd_order (i j : Nat) :
    finiteOrd i ∈ finiteOrd j ↔ i < j := by
  rw [finiteOrd_mem]
  constructor
  · rintro ⟨k, h, e⟩
    rwa [← finiteOrd_injective e]
  · exact fun h => ⟨i, h, rfl⟩

/-!
### 10.47  A transitive domain made of numbers

Take as domain just the range of F. It is transitive.
Indeed, write an object in the range as F(n). Each member
is F(k) for an earlier k by Section 10.45 and so is in the
range again. This supplies every finite stage without
adding anything beyond them.

Is this example relevant to names? Fix an active label b
and consider the range of the function sending n to the
check name of F(n) at b. Every object in its value domain
comes from one of those names. Section 7.3 evaluates the
name to F(n), which proves one inclusion. For the other,
a witness n for membership in the range of F gives the
required name at that same index.

These are two different transitivity questions. We have
proved transitivity for the sets obtained by evaluation.
This calculation makes no closure claim about the chosen
presentations of the check names.
-/

def finitePart : Domain := Set.range finiteOrd

theorem finitePart_transitive : TransitiveDomain finitePart := by
  rintro _ ⟨n, rfl⟩ y hy
  obtain ⟨k, _, e⟩ := (finiteOrd_mem y n).mp hy
  exact ⟨k, e⟩

theorem finitePart_values {B : X → Prop} {b : X} (hb : B b) :
    valueDomain B (Set.range fun n => checkName b (finiteOrd n)) =
      finitePart := by
  ext z
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, (check_eval hb _).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, check_eval hb _⟩

/-!
### 10.48  Exercise. Every stage and no witness

**Problem.** Call a set *inductive* if it contains the empty
set and, with each member z, also contains the result of
inserting z into itself. Show that every inductive set
contains every finite ordinal. Deduce that the domain of
Section 10.47 has no inductive object.

**Difficulty.** ★★★★

**Conceptual hint.** Distinguish being in the domain from
being a member of an object in that domain.

**Strategy.** Induct on an external index. If a candidate
is F(n), specialize the resulting statement at n itself.

**Solution.** Stage zero belongs to the candidate by its
first property. Given membership of a stage, the second
property gives membership of its successor. Thus F(n)
belongs to any inductive set, for each n. If the set itself
were F(n), it would belong to itself, which is impossible.
The domain contains every stage individually, yet none of
its objects can serve as the required collection.
-/

def InductiveObject (x : ZFSet.{0}) : Prop :=
  ∅ ∈ x ∧ ∀ z ∈ x, insert z z ∈ x

theorem contains_ordinals (h : InductiveObject x) (n : Nat) :
    finiteOrd n ∈ x := by
  induction n with
  | zero => exact h.1
  | succ n ih => exact h.2 _ ih

theorem finitePart_fails : ¬ ∃ x ∈ finitePart, InductiveObject x := by
  rintro ⟨_, ⟨n, rfl⟩, h⟩
  exact ZFSet.mem_irrefl _ (contains_ordinals h n)

/-!
### 10.49  One root for all stages

The previous construction supplied a family from outside
the domain. To turn the family into one object, add a new
root with one slot for each natural number. Its child at n
is the check name of F(n), and each edge has the same
label b as the child presentation. Call the resulting name
the collector at b.

**Membership test.** If b is selected, the members of the
collector's value are exactly the objects of the finite
domain. To see the forward inclusion, a membership witness
chooses an index n and identifies the observed object with
the value of the child. Check evaluation at b identifies
that value with F(n).

For the converse, begin with a witness n for the given
finite ordinal. Use n as the slot, selection of b as the
edge test and check evaluation followed by the witnessing
equality as the value test. At this stage we need only
one selected label. We have not assumed that the ambient
family of names contains this new tree.
-/

noncomputable def collectOrd (b : X) : NameTree X :=
  guarded (fun _ : Nat => b) (fun n => checkName b (finiteOrd n))

theorem collectOrd_mem {B : X → Prop} {b : X} (hb : B b)
    (z : ZFSet.{0}) : z ∈ value B (collectOrd b) ↔ z ∈ finitePart := by
  rw [value_mem]
  constructor
  · rintro ⟨n, _, e⟩
    change Nat at n
    change value B (checkName b (finiteOrd n)) = z at e
    rw [check_eval hb] at e
    exact ⟨n, e⟩
  · rintro ⟨n, e⟩
    exact ⟨n, hb, (check_eval hb (finiteOrd n)).trans e⟩

/-!
### 10.50  The least inductive object

**Theorem.** Under an active label the collector evaluates
to an inductive set contained in every inductive set.

**Proof.** The empty set occurs at slot zero by
Section 10.49. For a member z, that same test writes z
as F(n). The successor of z occurs at slot n plus one.
These two observations give the two clauses of
inductiveness. Only the existence of a slot matters.
Its uniqueness is unnecessary for this argument.

Now let x be an arbitrary inductive set. A member of
the value has a finite index n. By the induction of
Section 10.48, F(n) lies in x. This proves containment
for every choice of x.

Notice how the two inductions have been separated.
Selection of the next slot proves closure of one
particular set. Induction on an index proves that any
competitor must include the element at that slot.
-/

theorem collectOrd_inductive {B : X → Prop} {b : X} (hb : B b) :
    InductiveObject (value B (collectOrd b)) := by
  refine ⟨(collectOrd_mem hb _).mpr ⟨0, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨n, rfl⟩ := (collectOrd_mem hb z).mp hz
  exact (collectOrd_mem hb _).mpr ⟨n + 1, rfl⟩

theorem collectOrd_least {B : X → Prop} {b : X} (hb : B b)
    (h : InductiveObject x) : value B (collectOrd b) ⊆ x := by
  rw [ZFSet.subset_def]
  intro z hz
  obtain ⟨n, rfl⟩ := (collectOrd_mem hb z).mp hz
  exact contains_ordinals h n

/-!
### 10.51  Exercise. The common label fails

**Problem.** Evaluate the collector when its common label
is rejected. Determine precisely when its value
is inductive for an arbitrary selector.

**Difficulty.** ★★★

**Conceptual hint.** Look at the first edge, before
attempting to evaluate any check name.

**Strategy.** Prove emptiness by extensionality. For the
reverse implication about selection, use only the zero
clause of inductiveness.

**Solution.** Any purported member of the value supplies
a selected slot. Its label must be b, contradicting
rejection. Conversely, membership in the empty set is
impossible. The two sets therefore have the same members.
If the value is inductive, the empty set belongs to it,
so the corresponding slot exhibits selection of b.
When b is selected, Section 10.50 already proves
inductiveness. No assumption about directedness enters
either implication.
-/

theorem collectOrd_off {B : X → Prop} {b : X} (hb : ¬ B b) :
    value B (collectOrd b) = ∅ := by
  apply ZFSet.ext
  intro z
  rw [value_mem]
  exact ⟨fun ⟨_, h, _⟩ => False.elim (hb h),
    fun h => False.elim (ZFSet.notMem_empty _ h)⟩

theorem collectOrd_iff {B : X → Prop} {b : X} :
    InductiveObject (value B (collectOrd b)) ↔ B b := by
  refine ⟨?_, fun hb => collectOrd_inductive hb⟩
  intro h
  obtain ⟨_, hb, _⟩ := (value_mem B _ _).mp h.1
  exact hb

/-!
### 10.52  Recognizing a successor from inside

To express infinity in the language of Chapter 9, we
must replace insertion by membership and equality. For
x and y in M, test every z in M. Ask whether membership
in y is equivalent to equality with x or membership in x.
Call this relation the internal successor test.

**Lemma.** In a transitive domain this test is equivalent
to equality of y with the successor of x. For a member of
y, transitivity places the member in M, where the test
applies. Conversely, the newly inserted element x is
already in M and every old member of x lies in M by
transitivity. The test puts either kind of object into y.
Extensionality proves the equality.

For the other implication, substitute the successor
for y. The membership rule for insertion is precisely
the desired test at each point. That direction needs
no appeal to transitivity.
-/

def IsNext (M : Domain) (x y : ZFSet.{0}) : Prop :=
  ∀ z ∈ M, z ∈ y ↔ z = x ∨ z ∈ x

theorem next_iff (tr : TransitiveDomain M) (hx : x ∈ M)
    (hy : y ∈ M) : IsNext M x y ↔ y = insert x x := by
  constructor
  · intro test
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff]
    constructor
    · exact fun hz => (test z (tr y hy z hz)).mp hz
    · rintro (rfl | hz)
      · exact (test _ hx).mpr (Or.inl rfl)
      · exact (test z (tr x hx z hz)).mpr (Or.inr hz)
  · rintro rfl z _
    exact ZFSet.mem_insert_iff

/-!
### 10.53  Recognizing the starting point

For a proposed inductive set w in M, split the internal
test into two parts. The zero clause asks for a member
of w in M with no members visible in M. The step clause
asks, for each member in M, for a successor in M that
is again in w. Use Section 10.52 to specify a successor.

**Zero clause.** In a transitive domain this first test
means exactly that the empty set belongs to w. Indeed,
a witness y has no visible members. Every actual member
of y would be visible by transitivity, so y has none.
Extensionality gives equality with the empty set and
we can substitute into the witnessed membership.

Conversely, if w contains the empty set, transitivity
puts the empty set in M. Choose it. There are no members
to test, even in the ambient universe.
-/

def HasZero (M : Domain) (w : ZFSet.{0}) : Prop :=
  ∃ x ∈ M, x ∈ w ∧ ∀ z ∈ M, z ∉ x

def HasSteps (M : Domain) (w : ZFSet.{0}) : Prop :=
  ∀ x ∈ M, x ∈ w → ∃ y ∈ M, y ∈ w ∧ IsNext M x y

theorem zero_iff (tr : TransitiveDomain M) (hx : x ∈ M) :
    HasZero M x ↔ ∅ ∈ x := by
  constructor
  · rintro ⟨y, hy, h, test⟩
    have e : y = ∅ := by
      apply ZFSet.ext
      intro z
      exact ⟨fun hz => False.elim (test z (tr y hy z hz) hz),
        fun hz => False.elim (ZFSet.notMem_empty _ hz)⟩
    rwa [← e]
  · exact fun h => ⟨∅, tr x hx _ h, h,
      fun z _ => ZFSet.notMem_empty z⟩

/-!
### 10.54  Exercise. Where is the successor?

**Problem.** Show that in a transitive domain the internal
step test for an object w is equivalent to actual closure
of w under successors. Combine this with the zero clause.

**Difficulty.** ★★★★

**Conceptual hint.** The successor supplied by the test
has a specification. It must still be identified.

**Strategy.** Use transitivity on w twice, first on the
input and then, in the converse, on its successor.

**Solution.** Each member z of w is in the domain.
Apply the test to obtain y in the domain and in w.
By Section 10.52 this y is the actual successor of z,
so that successor belongs to w. Conversely, actual closure
puts the successor in w and hence in the domain. Choose it
and use the reverse direction of the same lemma. Taking
the conjunction with Section 10.53 gives exactly
inductiveness.
-/

theorem steps_iff (tr : TransitiveDomain M) (hx : x ∈ M) :
    HasSteps M x ↔ ∀ z ∈ x, insert z z ∈ x := by
  constructor
  · intro test z hz
    have h := tr x hx z hz
    obtain ⟨y, hy, member, spec⟩ := test z h hz
    rwa [← (next_iff tr h hy).mp spec]
  · intro step z h hz
    have m := step z hz
    exact ⟨_, tr x hx _ m, m, (next_iff tr h (tr x hx _ m)).mpr rfl⟩

theorem internal_inductive (tr : TransitiveDomain M) (hx : x ∈ M) :
    HasZero M x ∧ HasSteps M x ↔ InductiveObject x :=
  and_congr (zero_iff tr hx) (steps_iff tr hx)

/-!
### 10.55  A register for each role

Use position zero for the proposed inductive set, one for
a member, two for its proposed successor and three for a
test object. The first subformula chooses an object in
position one and tests its membership in position zero.
It then quantifies over three, denying membership of the
test object in one.

**Calculation.** The first binder ranges over M and leaves
position zero intact. The inner binder changes neither
zero nor one. Evaluation therefore gives exactly the
internal zero clause of Section 10.53.

For the successor comparison bind only three. The two
sides of the biconditional read as membership in position
two and the disjunction of equality with position one
and membership in position one. Evaluation of the
biconditional and disjunction gives the internal successor
test with the specified arguments. There is no insertion
symbol in either formula.
-/

def zeroInF : Formula :=
  .someAt 1 (.both (.member 1 0) (everyF 3 (.neg (.member 3 1))))

def nextF : Formula :=
  everyF 3 (iffF (.member 3 2) (eitherF (.equal 3 1) (.member 3 1)))

theorem zero_in_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M zeroInF a ↔ HasZero M (a 0) := by
  rw [zeroInF, evaluateFormula]
  simp only [evaluateFormula, every_read]
  simp [assign, HasZero]

theorem next_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M nextF a ↔ IsNext M (a 1) (a 2) := by
  simp only [nextF, every_read, iff_read, either_read]
  simp [evaluateFormula, assign, IsNext]

/-!
### 10.56  Binding the collection

Quantify universally over position one. Only when this
object belongs to the proposed collection do we demand
a witness at position two. The witness must belong to
that same collection and pass the comparison in
Section 10.55. The choice at position two is inside the
universal quantifier. It may depend on the input.

**Calculation.** The implication is evaluated at the
updated input. The existential update preserves both
the input and the collection. By the successor
calculation the consequent says precisely that some
successor in the domain belongs to the collection.
This yields the step clause, in both directions.

Finally choose the collection at position zero and
require both tests there. Reassignment in the zero test
has scope only in that conjunct. Both tests read the
same collection, giving one witness in the domain
satisfying both clauses. This calculation holds even
when the domain is empty.
-/

def stepsF : Formula :=
  everyF 1 (arrowF (.member 1 0) (.someAt 2 (.both (.member 2 0) nextF)))

def infinityF : Formula := .someAt 0 (.both zeroInF stepsF)

theorem steps_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M stepsF a ↔ HasSteps M (a 0) := by
  simp only [stepsF, every_read, arrow_read]
  simp [evaluateFormula, next_read, assign, HasSteps]

theorem infinity_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M infinityF a ↔ ∃ w ∈ M, HasZero M w ∧ HasSteps M w := by
  rw [infinityF, evaluateFormula]
  simp [evaluateFormula, zero_in_read, steps_read, assign]

/-!
### 10.57  Exercise. Refute the sentence itself

**Problem.** Translate the calculation of Section 10.56
to the ambient notion of inductiveness for transitive
domains. Show that the domain consisting of the finite
ordinals refutes the infinity sentence at every assignment.

**Difficulty.** ★★★★

**Conceptual hint.** The two clauses must be transferred
for the very same object.

**Strategy.** Keep the outer witness fixed and use
Section 10.54 in both directions. Then apply the earlier
counterexample.

**Solution.** From truth choose w in the domain satisfying
both tests. Their conjunction gives inductiveness by
transitivity. In reverse, keep the given inductive object
as witness. The same equivalence supplies the tests.
The finite domain is transitive by Section 10.47 but has
no inductive object by Section 10.48. Hence evaluation
fails there regardless of the initial assignment.
This last conclusion concerns the sentence with its
actual binders.
-/

theorem infinity_iff (tr : TransitiveDomain M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M infinityF a ↔ ∃ w ∈ M, InductiveObject w := by
  rw [infinity_read]
  constructor
  · rintro ⟨w, hw, hw'⟩
    exact ⟨w, hw, (internal_inductive tr hw).mp hw'⟩
  · rintro ⟨w, hw, hw'⟩
    exact ⟨w, hw, (internal_inductive tr hw).mpr hw'⟩

theorem finitePart_refutes (a : Nat → ZFSet.{0}) :
    ¬ evaluateFormula finitePart infinityF a :=
  fun h => finitePart_fails ((infinity_iff finitePart_transitive a).mp h)

/-!
### 10.58  Two ways to force infinity

Assume closure under children, uniform supply and an
admissible assignment. If the family contains the
collector at every label, every condition forces infinity.
Indeed, test any filter required by Section 9.38. Select
one of its labels. The collector at that label belongs
to the family and has inductive value by Section 10.50.
The value domain is transitive by Section 10.1, so
Section 10.57 proves truth there.

**Alternative with a greatest condition.** It suffices to
include just the collector at a greatest condition p. In
each test filter pick any q. Since q extends p, weakening
puts p in the filter. Now the one admitted collector has inductive
value in every such filter, and the same truth
criterion applies at any starting condition r.

The second argument uses an order hypothesis to reduce
the number of names required. Neither argument derives
admission of the collector from admission of its children.
-/

theorem forces_infinity (closed : ClosedNames T)
    (build : ∀ b : P, collectOrd b ∈ T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T infinityF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen _ _
  obtain ⟨b, hb⟩ := gen.1.1
  apply (infinity_iff (domain_transitive closed B) _).mpr
  exact ⟨_, ⟨collectOrd b, build b, rfl⟩, collectOrd_inductive hb⟩

theorem infinity_from_top (closed : ClosedNames T)
    (build : collectOrd p ∈ T) (top : ∀ q, q ≤ p)
    (supply : UniformSupply T) (hv : OnDomain T v) (r : P) :
    forcesFormula T infinityF v r := by
  apply (uniform_semantics supply hv _ r).mpr
  intro B gen _ _
  obtain ⟨q, hq⟩ := gen.1.1
  have hp := gen.1.2.1 p q hq (top q)
  apply (infinity_iff (domain_transitive closed B) _).mpr
  exact ⟨_, ⟨collectOrd p, build, rfl⟩, collectOrd_inductive hp⟩

/-!
### 10.59  From a predicate to its image

Separation begins with a container and removes unwanted
members. A relation instead proposes outputs that may lie
far outside the source set. Can we bound the outputs to be
considered before knowing which filter will be used?

Use register zero for the input and register one for the
output. A formula f at parameters a relates z to y when
it holds after these two updates. A relation is *single
valued on x* when, for any member z of x, two outputs
in the domain related to z must coincide. An input may
have no output. This convention covers partial functions.

An *image* must pass an exact test on every ambient y.
Membership means that y belongs to the domain and that
some member of x is related to y. Keeping the domain
restriction on outputs explicit will matter when we
use uniqueness. For applications the domain is transitive
and x lies in it, so each input is available as well.
-/

def Relates (M : Domain) (f : Formula) (a : Nat → ZFSet.{0})
    (x y : ZFSet.{0}) : Prop :=
  evaluateFormula M f (assign (assign a 0 x) 1 y)

def SingleOn (M : Domain) (f : Formula) (a : Nat → ZFSet.{0})
    (x : ZFSet.{0}) : Prop :=
  ∀ z ∈ x, ∀ b ∈ M, ∀ c ∈ M,
    Relates M f a z b → Relates M f a z c → b = c

def IsImage (M : Domain) (f : Formula) (a : Nat → ZFSet.{0})
    (x u : ZFSet.{0}) : Prop :=
  ∀ y, y ∈ u ↔ y ∈ M ∧ ∃ z ∈ x, Relates M f a z y

/-!
### 10.60  Exercise. Two elementary checks on an image

**Problem.** Prove uniqueness of an image whenever it
exists. Find an image of the empty set. Do either of these
arguments require a single-valued relation?

**Difficulty.** ★★

**Conceptual hint.** Distinguish the uniqueness of one
output at an input from uniqueness of the entire result.

**Strategy.** Compare two images at an arbitrary ambient
point. For empty input, investigate which part of the
membership test would have to provide a witness.

**Solution.** At each point membership in the first
candidate is equivalent to the test in Section 10.59.
The reverse implication for the second candidate converts
the test to membership in that candidate, and both steps
are equivalences. Extensionality gives equality. For empty
input, take the empty output set. No member exists in this
proposed image. Conversely a positive test would give
a member of the empty input. Both arguments work for any
relation. Whether the empty image is itself available in a
particular domain is a separate issue.
-/

theorem image_unique {a : Nat → ZFSet.{0}} {u w : ZFSet.{0}}
    (hu : IsImage M f a x u) (hw : IsImage M f a x w) : u = w := by
  apply ZFSet.ext
  exact fun z => (hu z).trans (hw z).symm

theorem image_empty (M : Domain) (f : Formula) (a : Nat → ZFSet.{0}) :
    IsImage M f a ∅ ∅ := by
  intro y
  constructor
  · exact fun h => False.elim (ZFSet.notMem_empty _ h)
  · rintro ⟨_, z, hz, _⟩
    exact False.elim (ZFSet.notMem_empty _ hz)

/-!
### 10.61  The identity relation as a test

Take the equality formula on registers zero and one.
The first update installs z. The second leaves that entry
alone and installs y. The resulting formula says precisely
that z equals y, independently of the old parameters.

**Example.** For x in a transitive domain this relation
is single valued on x and its image is x. Indeed, any
two outputs both equal their common input. For membership
in the proposed image, take y in x. Transitivity places y
in the domain, and y itself gives a witnessing input by
reflexivity. Conversely a witness z is in x and is equal
to y, giving membership of y in x.

We will return to this calculation in Section 10.69.
There the construction will make many arbitrary choices.
The identity example lets us test whether they affect the
result after evaluation.
-/

theorem diagonal_read (M : Domain) (a : Nat → ZFSet.{0})
    (z y : ZFSet.{0}) :
    Relates M (.equal 0 1) a z y ↔ z = y := by
  simp [Relates, evaluateFormula, assign]

theorem diagonal_image (tr : TransitiveDomain M) (hx : x ∈ M)
    (a : Nat → ZFSet.{0}) :
    SingleOn M (.equal 0 1) a x ∧ IsImage M (.equal 0 1) a x x := by
  constructor
  · intro z _ b _ c _ hb hc
    exact ((diagonal_read M a z b).mp hb).symm.trans
      ((diagonal_read M a z c).mp hc)
  · intro y
    constructor
    · exact fun h => ⟨tr x hx y h, y, h, (diagonal_read M a y y).mpr rfl⟩
    · rintro ⟨_, z, hz, r⟩
      rwa [← (diagonal_read M a z y).mp r]

/-!
### 10.62  Bounding the search by positions

Let t be a name for the source set. An input comes from
a slot i of t. Pair i with a condition q extending the
label at i. Keep the pair exactly when some output name
in T makes q force the relation with the child at i as
input. Use the same parameter assignment v throughout.

The resulting index consists of a slot and a condition
with a proof of eligibility. The existential witness is
in that proof. There is no coordinate ranging over the
whole family of output names. This is how we keep the
index small when the collection T itself has a higher
universe level.

For each eligible position use external choice to fix
one such output name. Its specification supplies both
membership in T and forcing at q. There is no appeal to
single-valuedness at this stage. Different positions are
free to use different presentations of the same value.
-/

abbrev OutputSlot (T : Set (NameTree P)) (t : NameTree P)
    (f : Formula) (v : Nat → NameTree P) :=
  Σ i : slots t, {q : P // q ≤ labelAt t i ∧ ∃ s ∈ T,
    forcesFormula T f (assign (assign v 0 (childAt t i)) 1 s) q}

noncomputable def pickOutput (d : OutputSlot T t f v) : NameTree P :=
  Classical.choose d.2.property.2

theorem picked (d : OutputSlot T t f v) :
    pickOutput d ∈ T ∧ forcesFormula T f
      (assign (assign v 0 (childAt t d.1)) 1 (pickOutput d)) d.2.val :=
  Classical.choose_spec d.2.property.2

/-!
### 10.63  Reading a chosen output

Use the condition of each eligible position as its label
and the chosen output name as its child. This gives
one tree before selection of a filter.

**Lemma.** Assume uniform truth, closure under children,
membership of t in T and admissibility of v. At a
selected position the interpreted relation holds between
the input child and the chosen output.

**Proof.** The input child belongs to T by closure and
the output belongs by its specification. Updating v at
zero and one therefore preserves admissibility. The
condition at this position forces the relation at that
assignment by Section 10.62. Its selection supplies a
witness for the forward direction of uniform truth.
Evaluation commutes with the two assignment updates
by Section 9.4. The resulting statement is exactly
the desired relation on values.

The tree has been constructed externally. Membership of
this whole tree in T has not been used.
-/

noncomputable def outputTree (T : Set (NameTree P)) (t : NameTree P)
    (f : Formula) (v : Nat → NameTree P) : NameTree P :=
  guarded (fun d : OutputSlot T t f v => d.2.val) pickOutput

theorem selected_output (good : UniformTruth T A)
    (closed : ClosedNames T) (ht : t ∈ T) (hv : OnDomain T v)
    (d : OutputSlot T t f v) (hd : A d.2.val) :
    Relates (valueDomain A T) f (value A ∘ v)
      (value A (childAt t d.1)) (value A (pickOutput d)) := by
  have on := assign_domain (assign_domain hv 0 (closed t ht d.1))
    1 (picked d).1
  have test := (good f _ on).mp ⟨_, hd, (picked d).2⟩
  unfold TrueAt at test
  rw [value_assign, value_assign] at test
  exact test

/-!
### 10.64  Exercise. Exclude unwanted outputs

**Problem.** Under the hypotheses of Section 10.63 and
the filter laws, prove that every member of the output
value is in the domain and has a related input in the
source value. Avoid any uniqueness assumption.

**Difficulty.** ★★★★

**Conceptual hint.** The guard on the output edge is
stronger than the guard needed to expose its input.

**Strategy.** Read the selected position. Use its proof
of eligibility once for the order and once for the
output name.

**Solution.** The membership witness gives a position d,
selection of its condition and equality of its output
value with y. The chosen name belongs to T, so this
equality places y in the domain. Weakening brings the
label of the input slot into the filter. Its child value
therefore belongs to the source. By Section 10.63 that
value is related to the chosen output value. Substitute
the witnessed equality to finish.
-/

theorem output_forward (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v)
    (h : y ∈ value A (outputTree T t f v)) :
    y ∈ valueDomain A T ∧ ∃ z ∈ value A t,
      Relates (valueDomain A T) f (value A ∘ v) z y := by
  obtain ⟨d, hd, e⟩ := (value_mem A _ _).mp h
  change OutputSlot T t f v at d
  change A d.2.val at hd
  change value A (pickOutput d) = y at e
  have on := ha.2.1 _ _ hd d.2.property.1
  refine ⟨⟨_, (picked d).1, e⟩, value A (childAt t d.1),
    (value_mem A t _).mpr ⟨d.1, on, rfl⟩, ?_⟩
  rw [← e]
  exact selected_output good closed ht hv d hd

/-!
### 10.65  Turning a true instance into a position

Suppose y is in the value domain, x belongs to the source
value and the relation holds from x to y. Keep the filter,
closure and assignment hypotheses of Section 10.64.

Choose a name s in T for y and a selected source slot i
with child value x. Substituting these identities and
commuting evaluation with reassignment makes the given
relation a truth at names. Both names are admissible.
By uniform truth some selected p forces that instance.

Directedness supplies a selected q extending both p and
the source label. Persistence carries the forced instance
to q. Thus i and q form an eligible position with s as
a possible witness. Its input still evaluates to x.

This argument has found a position. The chosen output at
that position may differ from s. Claiming equality of the
names here would go beyond what even a functional relation
could guarantee.
-/

theorem output_slot (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v)
    (hy : y ∈ valueDomain A T) (hz : x ∈ value A t)
    (h : Relates (valueDomain A T) f (value A ∘ v) x y) :
    ∃ d : OutputSlot T t f v, A d.2.val ∧
      value A (childAt t d.1) = x := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨i, hi, e⟩ := (value_mem A _ _).mp hz
  have on := assign_domain (assign_domain hv 0 (closed t ht i)) 1 hs
  unfold Relates at h
  rw [← e, ← value_assign, ← value_assign] at h
  obtain ⟨p, hp, yes⟩ := (good f _ on).mpr h
  obtain ⟨q, hq, qi, qp⟩ := ha.2.2 _ _ hi hp
  exact ⟨⟨i, q, qi, s, hs, formula_persistent T f _ yes qp⟩, hq, e⟩

/-!
### 10.66  Exercise. The choice need not be your witness

**Problem.** In the situation of Section 10.65 assume the
relation is single valued on the source value. Show that
y occurs in the output value.

**Difficulty.** ★★★★★

**Conceptual hint.** Compare the values of two output
names at one input. Do not compare their presentations.

**Strategy.** At the position obtained above, read the
chosen output by Section 10.63. Verify both domain
hypotheses of single-valuedness.

**Solution.** The position is selected and its input value
is x. The chosen output value is related to x by the
reading lemma and the input equality. The chosen name
lies in T, so its value is in the domain. The proposed
output y is also in the domain and was related to x by
assumption. Single-valuedness at the member x gives
equality of these outputs. The selected position together
with this equality witnesses membership of y in the
output value.
-/

theorem output_reverse (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v)
    (uniq : SingleOn (valueDomain A T) f (value A ∘ v) (value A t))
    (hy : y ∈ valueDomain A T) (hz : x ∈ value A t)
    (h : Relates (valueDomain A T) f (value A ∘ v) x y) :
    y ∈ value A (outputTree T t f v) := by
  obtain ⟨d, hd, e⟩ := output_slot ha good closed ht hv hy hz h
  have rel := selected_output good closed ht hv d hd
  rw [e] at rel
  have inM : value A (pickOutput d) ∈ valueDomain A T :=
    ⟨_, (picked d).1, rfl⟩
  have match_value := uniq x hz _ inM y hy rel h
  exact (value_mem A _ _).mpr ⟨d, hd, match_value⟩

/-!
### 10.67  Exactness for a partial function

**Theorem.** Suppose a family of names is closed under
children, the filter satisfies uniform truth, the source
belongs to the family and the assignment is admissible.
If the interpreted relation is single valued on the
source value, the value of the constructed tree is its
exact image.

**Proof.** Test an arbitrary ambient y. Membership in
the output gives domain membership and a related input
by Section 10.64. Conversely such a test supplies both
the domain witness and a member z of the source related
to y. Apply Section 10.66 with z as input. The output
then contains y. These two implications give precisely
the definition in Section 10.59.

Only the reverse inclusion uses uniqueness. Neither
direction requires a value at every input. An input
outside the domain of the partial function contributes
no witness to the reverse test.
-/

theorem output_image (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v)
    (uniq : SingleOn (valueDomain A T) f (value A ∘ v) (value A t)) :
    IsImage (valueDomain A T) f (value A ∘ v) (value A t)
      (value A (outputTree T t f v)) := by
  intro y
  constructor
  · exact output_forward ha good closed ht hv
  · rintro ⟨hy, z, hz, rel⟩
    exact output_reverse ha good closed ht hv uniq hy hz rel

/-!
### 10.68  What remains for Replacement

Call a family *closed under output trees* when the tree
of Section 10.63 belongs to it for every source name in
the family, formula and admissible assignment. The
construction uses one externally chosen witness per
eligible position. This hypothesis concerns that precise
construction.

Our version of the *Replacement scheme* asks for an
image in the domain for each formula with parameters
there, at each object where the relation is single
valued. For a filter with uniform truth, child closure
and output closure suffice for this scheme.

Indeed, lift the parameters to one admissible assignment
by Section 10.29. Represent the input by a name t.
Output closure puts the constructed tree in the family,
so its value is available. Section 10.67 supplies
exactness under the given uniqueness hypothesis.
This calculation leaves open the availability of the
selection and bounds inside a ground model.
-/

def OutputClosed (T : Set (NameTree P)) : Prop :=
  ∀ t ∈ T, ∀ (f : Formula) (v : Nat → NameTree P),
    OnDomain T v → outputTree T t f v ∈ T

def ReplacementScheme (M : Domain) : Prop :=
  ∀ (f : Formula) (a : Nat → ZFSet.{0}), ParametersIn M a →
    ∀ x ∈ M, SingleOn M f a x → ∃ w ∈ M, IsImage M f a x w

theorem replacement_scheme (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (build : OutputClosed T) : ReplacementScheme (valueDomain A T) := by
  intro f a adm
  obtain ⟨v, hv, rfl⟩ := lift_parameters adm
  rintro _ ⟨t, ht, rfl⟩ uniq
  exact ⟨_, ⟨_, build t ht f v hv, rfl⟩,
    output_image ha good closed ht hv uniq⟩

/-!
### 10.69  Exercise. The identity after arbitrary choices

**Problem.** Run the construction with the equality test
of Section 10.61. Assuming child closure, a filter with
uniform truth, an admissible source and assignment,
prove that the output value equals the input value.
Determine whether output closure is required.

**Difficulty.** ★★★★

**Conceptual hint.** A property of the ambient value
of a tree can be proved before deciding whether that
tree belongs to the family.

**Strategy.** Give the same image specification to the
two values, then apply Section 10.60.

**Solution.** Child closure gives transitivity of the
value domain. The source value belongs to that domain,
witnessed by its source name. Section 10.61 therefore
supplies single-valuedness and identifies the source
value itself as an image. Section 10.67 makes the value
of the output tree another image. Uniqueness gives
equality. Output closure was unnecessary throughout.
-/

theorem output_identity (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) :
    value A (outputTree T t (.equal 0 1) v) = value A t := by
  have obj : value A t ∈ valueDomain A T := ⟨t, ht, rfl⟩
  have diag := diagonal_image (domain_transitive closed A)
    obj (value A ∘ v)
  exact image_unique (output_image ha good closed ht hv diag.1) diag.2

/-!
### 10.70  How much can one witness tell us?

In Section 10.66 the last step used single-valuedness.
Erase that hypothesis. Does the position constructed in
Section 10.65 still tell us anything about the proposed
output? The right question is whether the position keeps
a witness for the *input* that led us there.

Say u *collects* outputs on x if it meets two requirements.
Whenever a member z of x has some related output in the
domain, u contains a domain output related to z. Also,
every member of u is in the domain and comes from some
input in x. This second clause discards spurious elements.
Both clauses allow inputs without any related output.

An exact image collects. Indeed, given a witness y at z,
the forward test for building membership in the image
puts that very y into it. Conversely the membership
specification provides a related input for each member.
Neither step uses uniqueness.
-/

def Collects (M : Domain) (f : Formula) (a : Nat → ZFSet.{0})
    (x u : ZFSet.{0}) : Prop :=
  (∀ z ∈ x, (∃ y ∈ M, Relates M f a z y) →
    ∃ b ∈ u, b ∈ M ∧ Relates M f a z b) ∧
  ∀ b ∈ u, b ∈ M ∧ ∃ z ∈ x, Relates M f a z b

theorem image_collects {a : Nat → ZFSet.{0}} {u : ZFSet.{0}}
    (h : IsImage M f a x u) : Collects M f a x u := by
  constructor
  · rintro z hz ⟨y, hy, r⟩
    exact ⟨y, (h y).mpr ⟨hy, z, hz, r⟩, hy, r⟩
  · exact fun b => (h b).mp

/-!
### 10.71  Reading the output tree again

**Proposition.** Retain uniform truth, the filter laws,
child closure and admissibility of the source and
parameters. For any relation its output tree evaluates
to a collection in the sense of Section 10.70.

**Proof.** Take an input z in the source value with some
related output y in the domain. Section 10.65 finds a
selected position with input value z. Take the output
chosen there. Its name is in the family by Section 10.62,
so its value belongs to the domain. Selection makes this
value a member of the output. Section 10.63 shows that it
is related to the input value, which is z.

The second requirement is precisely Section 10.64.
No step had to identify the chosen value with y. When
several outputs work, membership of the particular y
we started with is still undecided by this proof.
-/

theorem output_collects (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (f : Formula) :
    Collects (valueDomain A T) f (value A ∘ v) (value A t)
      (value A (outputTree T t f v)) := by
  constructor
  · rintro z hz ⟨y, hy, r⟩
    obtain ⟨d, hd, e⟩ := output_slot ha good closed ht hv hy hz r
    have test := selected_output good closed ht hv d hd
    rw [e] at test
    exact ⟨value A (pickOutput d), (value_mem A _ _).mpr ⟨d, hd, rfl⟩,
      ⟨_, (picked d).1, rfl⟩, test⟩
  · exact fun _ => output_forward ha good closed ht hv

/-!
### 10.72  Exercise. An alternative proof of exactness

**Problem.** Prove that any collection for a single-valued
relation is an exact image. Use this abstract implication
to recover Section 10.67 by a second route.

**Difficulty.** ★★★

**Conceptual hint.** One direction of the image test is
already a clause of the collection property.

**Strategy.** For the reverse inclusion use the given
output as evidence that the input has an output at all.

**Solution.** Membership implies legitimacy by the second
clause. In reverse, take y in the domain related to a
member z of the source. The first clause gives b in the
collection and domain related to z. Single-valuedness
gives b equal to y. Substitution proves the required
membership. Apply this argument to the collection of
Section 10.71. The proof splits the earlier calculation
into one statement about guards and a separate statement
about relations on sets.
-/

theorem collected_image {a : Nat → ZFSet.{0}} {u : ZFSet.{0}}
    (h : Collects M f a x u) (uniq : SingleOn M f a x) :
    IsImage M f a x u := by
  intro y
  refine ⟨h.2 y, ?_⟩
  rintro ⟨hy, z, hz, rel⟩
  obtain ⟨b, hb, inM, seen⟩ := h.1 z hz ⟨y, hy, rel⟩
  rwa [← uniq z hz b inM y hy seen rel]

theorem output_via_collection (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v)
    (uniq : SingleOn (valueDomain A T) f (value A ∘ v) (value A t)) :
    IsImage (valueDomain A T) f (value A ∘ v) (value A t)
      (value A (outputTree T t f v)) :=
  collected_image (output_collects ha good closed ht hv f) uniq

/-!
### 10.73  One input with many outputs

Take the domain of finite ordinals from Section 10.47
and take F(1) as the source. Use as the relation the
formula saying that the input equals itself. This is a
binary relation even though its formula ignores the
second register. At every pair of arguments the test
reduces to equality of one value with itself.

**Counterexample.** The relation is not single valued on
this source. Indeed, F(0) belongs to F(1) by the successor
calculation in Section 10.44. The two outputs F(0) and
F(1) belong to the domain by their respective indices.
Both pass the test at that same input. Single-valuedness
would equate these outputs, contradicting the second
part of Section 10.44.

The example isolates a question of size. An adequate
collection is allowed to be very small, even if the
entire range of the relation would exhaust the domain.
-/

def allOutputs : Formula := .equal 0 0

theorem all_relations (M : Domain) (a : Nat → ZFSet.{0}) (z b : ZFSet.{0}) :
    Relates M allOutputs a z b := by
  unfold Relates allOutputs
  rw [evaluateFormula]

theorem all_not_single (a : Nat → ZFSet.{0}) :
    ¬ SingleOn finitePart allOutputs a (finiteOrd 1) := by
  intro h
  have zero := (finiteOrd_step 0).1
  have e := h _ zero _ ⟨0, rfl⟩ _ ⟨1, rfl⟩
    (all_relations _ _ _ _) (all_relations _ _ _ _)
  exact (finiteOrd_step 0).2 e

/-!
### 10.74  Exercise. A collection without an image

**Problem.** For Section 10.73 find a collecting object
in the domain. Prove that no object of that domain is
an exact image.

**Difficulty.** ★★★★

**Conceptual hint.** A constant choice can work at every
input. An exact image would have to contain itself.

**Strategy.** Try F(1) as the collection, then test the
image specification on its own proposed witness.

**Solution.** F(1) is in the domain by index one. Use
F(0) as output at every input. It belongs to both F(1)
and the domain and passes the relation. Every member
of F(1) lies in the domain by transitivity and is related
to the input F(0). Thus F(1) collects. Suppose now that
u in this domain is an exact image. Since F(0) is an
input and u itself is an allowed output, the image test
gives membership of u in u. This contradicts irreflexivity.
-/

theorem small_collection (a : Nat → ZFSet.{0}) :
    finiteOrd 1 ∈ finitePart ∧
      Collects finitePart allOutputs a (finiteOrd 1) (finiteOrd 1) := by
  refine ⟨⟨1, rfl⟩, ?_⟩
  have zero := (finiteOrd_step 0).1
  constructor
  · intro z _ _
    exact ⟨_, zero, ⟨0, rfl⟩, all_relations _ _ _ _⟩
  · intro b hb
    exact ⟨finitePart_transitive _ ⟨1, rfl⟩ b hb,
      _, zero, all_relations _ _ _ _⟩

theorem no_all_image (a : Nat → ZFSet.{0}) :
    ¬ ∃ u ∈ finitePart, IsImage finitePart allOutputs a (finiteOrd 1) u := by
  rintro ⟨u, hu, h⟩
  exact ZFSet.mem_irrefl u ((h u).mpr
    ⟨hu, _, (finiteOrd_step 0).1, all_relations _ _ _ _⟩)

/-!
### 10.75  Transferring collection

**Theorem.** Assume child closure, closure under the output
construction, a filter and uniform truth. Each formula
with parameters in the value domain has a collecting
object there on each source object of the domain.

**Proof.** Represent the parameter assignment by an
admissible sequence of names using Section 10.29. The
given source has some representing name t. At these
parameters and at t the output construction produces a
tree belonging to the family by the closure hypothesis.
Its value is therefore available as an object of the
domain. It has the required two properties by
Section 10.71.

This proof works for arbitrary relations. Applying
Section 10.72 to a single-valued one gives the route
back to Replacement. For the next step we need to see
what single-valuedness itself looks like as a formula.
One output register will have to serve twice.
-/

theorem collection_in_domain (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (build : OutputClosed T) (f : Formula) {a : Nat → ZFSet.{0}}
    (adm : ParametersIn (valueDomain A T) a)
    (hx : x ∈ valueDomain A T) :
    ∃ w ∈ valueDomain A T, Collects (valueDomain A T) f a x w := by
  obtain ⟨v, hv, rfl⟩ := lift_parameters adm
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨_, ⟨_, build t ht f v hv, rfl⟩,
    output_collects ha good closed ht hv f⟩

/-!
### 10.76  Two rules for moving assignments

We will store an output in a temporary position while
reusing the output register. Two elementary rules
control this operation.

**Commutation.** Updates at different positions commute.
Compare the assignments at k. At the first position the
second update misses, and both readings give the first
entry. Away from the first position, the second position
gives the second entry in either order. Off both positions
both updates miss and we recover the old assignment.
Function extensionality now gives the identity.

**Irrelevance.** Changing a position that is not free in a
formula preserves its truth. Indeed each free index differs
from the updated position. At every such index the old
entry is preserved, and Section 9.25 applies. The first
rule compares entire assignments. This second rule can
apply even when they disagree somewhere.
-/

theorem swap_assign (a : Nat → Y) {i j : Nat} (h : i ≠ j) (b c : Y) :
    assign (assign a i b) j c = assign (assign a j c) i b := by
  funext k
  by_cases e : k = i
  · subst k
    rw [unassigned _ _ h, assigned, assigned]
  · rw [unassigned _ _ e]
    by_cases u : k = j
    · subst k
      rw [assigned, assigned]
    · rw [unassigned _ _ u, unassigned _ _ u, unassigned _ _ e]

theorem ignore_fresh {k : Nat} (hk : ¬ Free k f)
    (M : Domain) (a : Nat → ZFSet.{0}) (b : ZFSet.{0}) :
    evaluateFormula M f (assign a k b) ↔ evaluateFormula M f a := by
  apply evaluation_agrees M
  intro i hi
  exact unassigned _ _ fun e => hk (e ▸ hi)

/-!
### 10.77  Exercise. Reserve two registers

**Problem.** Find distinct positions j and k different
from zero and one and absent from the free indices of f.
Prove that a change at a nonfree position preserves the
relation defined by f on given arguments.

**Difficulty.** ★★★

**Conceptual hint.** Use the fresh pair of Section 10.31
with the output index as the distinguished index.

**Strategy.** Check the lower bound two. For invariance
compare the two assignments after installing both arguments.

**Solution.** The first proposed index is the maximum of
the width and two. The next is one larger. They therefore
miss zero, and Section 10.31 gives every other condition.
For invariance, a free index cannot be the changed position.
The two assignments agree there before the updates. After
the updates either both read the same new argument or
both still agree there. Apply Section 9.25.
-/

def Spare (f : Formula) (j k : Nat) : Prop :=
  FreshPair f 1 j k ∧ 0 ≠ j ∧ 0 ≠ k

theorem spare_indices (f : Formula) :
    Spare f (firstFresh f 1) (firstFresh f 1 + 1) := by
  have b : 2 ≤ firstFresh f 1 := le_max_right (width f) 2
  have h : 0 < firstFresh f 1 := lt_of_lt_of_le (by decide : 0 < 2) b
  exact ⟨fresh_pair f 1, ne_of_lt h, ne_of_lt (Nat.lt_succ_of_lt h)⟩

theorem relates_fresh {j : Nat} (h : ¬ Free j f)
    (M : Domain) (a : Nat → ZFSet.{0}) (u z b : ZFSet.{0}) :
    Relates M f (assign a j u) z b ↔ Relates M f a z b := by
  unfold Relates
  apply evaluation_agrees M
  intro i hi
  have ne : i ≠ j := fun e => h (e ▸ hi)
  simp [assign, ne]

/-!
### 10.78  Compare a second output

Write b in position one and copy it to a fresh position k.
The comparison formula quantifies a new candidate c in
position one and requires that, if f holds, the saved
entry equals the new candidate. Here and below a fresh
position for this comparison differs from one and is
not free in f.

**Reading.** The universal quantifier ranges over c in
the domain. Updating one leaves k equal to b and puts
c at one. Thus the equality test reads b equal to c.
For the antecedent, move the update at k past the last
update at one by Section 10.76. The two consecutive
updates at one collapse to the last by Section 9.2.
Finally the update at k disappears from evaluation
by irrelevance. What remains is f evaluated with only
the new output c installed.

This comparison describes a property of b. The next
formula must arrange the copy without using any extra
operation in the language.
-/

def compareF (k : Nat) (f : Formula) : Formula :=
  everyF 1 (arrowF f (.equal k 1))

theorem compare_read {k : Nat} (hk : 1 ≠ k) (fresh : ¬ Free k f)
    (M : Domain) (a : Nat → ZFSet.{0}) (b : ZFSet.{0}) :
    evaluateFormula M (compareF k f) (assign (assign a 1 b) k b) ↔
      ∀ c ∈ M, evaluateFormula M f (assign a 1 c) → b = c := by
  rw [compareF, every_read]
  apply forall_congr'
  intro c
  apply imp_congr_right
  intro _
  rw [arrow_read, evaluateFormula, assigned, unassigned _ _ (Ne.symm hk),
    assigned, swap_assign _ (Ne.symm hk), shadow, ignore_fresh fresh]

/-!
### 10.79  Exercise. Save by quantifying

**Problem.** Suppose b belongs to M and is installed at
one. Express the copy to k by quantifying universally at
k and requiring the comparison only when k equals one.
Prove that this yields Section 10.78.

**Difficulty.** ★★★★

**Conceptual hint.** The equality guard makes only one
choice of the universally quantified object relevant.

**Strategy.** Specialize the universal test at b. In the
converse direction extract equality before substitution.

**Solution.** Because b is in M we may specialize at b.
The updated register k reads b and register one is
unchanged, so the guard holds and gives the desired
comparison. Conversely take any z in M satisfying the
guard. The two reads give z equal to b. Substitute and
apply the reverse direction of Section 10.78. No copy
operation was added to the syntax.
-/

def saveF (k : Nat) (f : Formula) : Formula :=
  everyF k (arrowF (.equal k 1) (compareF k f))

theorem save_read {k : Nat} (hk : 1 ≠ k) (fresh : ¬ Free k f)
    (M : Domain) (a : Nat → ZFSet.{0}) (b : ZFSet.{0}) (hb : b ∈ M) :
    evaluateFormula M (saveF k f) (assign a 1 b) ↔
      ∀ c ∈ M, evaluateFormula M f (assign a 1 c) → b = c := by
  rw [saveF, every_read]
  constructor
  · intro h
    apply (compare_read hk fresh M a b).mp
    apply (arrow_read M _).mp (h b hb)
    rw [evaluateFormula, assigned, unassigned _ _ hk, assigned]
  · intro h z _
    apply (arrow_read M _).mpr
    intro e
    rw [evaluateFormula, assigned, unassigned _ _ hk, assigned] at e
    subst z
    exact (compare_read hk fresh M a b).mpr h

/-!
### 10.80  At most one successful candidate

Install a first candidate b in position one by universal
quantification. When f holds at this update, demand the
saved comparison of Section 10.79. Call the resulting
test the uniqueness test at the current input.

**Proposition.** Evaluation is equivalent to saying that
any two successful candidates in M are equal.

**Proof.** Given two successful candidates b and c,
specialize the outer universal test at b. Success at b
gives the saved comparison, which applies at c because
c too succeeds. Thus b equals c. Conversely, after a
successful b is installed, any successful c equals b
by the assumed uniqueness in the required order. The
reverse implication of Section 10.79 gives the saved
comparison. This works for every b in M.

No existential quantifier has required an output.
The comparison applies to a partial relation exactly as
in Section 10.59.
-/

def atMostF (k : Nat) (f : Formula) : Formula :=
  everyF 1 (arrowF f (saveF k f))

def AtMost (M : Domain) (f : Formula) (a : Nat → ZFSet.{0}) : Prop :=
  ∀ b ∈ M, ∀ c ∈ M, evaluateFormula M f (assign a 1 b) →
    evaluateFormula M f (assign a 1 c) → b = c

theorem at_most_read {k : Nat} (hk : 1 ≠ k) (fresh : ¬ Free k f)
    (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M (atMostF k f) a ↔ AtMost M f a := by
  rw [atMostF, every_read]
  constructor
  · intro h b hb c hc first second
    have u := (arrow_read M _).mp (h b hb) first
    exact (save_read hk fresh M a b hb).mp u c hc second
  · intro h b hb
    apply (arrow_read M _).mpr
    intro test
    exact (save_read hk fresh M a b hb).mpr
      (fun c hc => h b hb c hc test)

/-!
### 10.81  Restrict the input to the source

Store the proposed source x at j and quantify a candidate
input z at zero. The antecedent asks whether position
zero belongs to the set at j. In the consequent run
the uniqueness test at that input. Use the spare pair
of Section 10.77, so that k is available to save an
output.

**Calculation.** The new input does not overwrite the
source. The guard therefore says z belongs to x. By
Section 10.80 the consequent compares any two successful
outputs with the source update still present. Neither
evaluation of f can see that extra update. Apply the
relation invariance of Section 10.77 once to each
candidate. The result is the uniqueness test with just
the input z installed.

This is why the construction reserves the source
position outside the free indices of f, even though
the guard must be able to read it.
-/

def singleF (j k : Nat) (f : Formula) : Formula :=
  everyF 0 (arrowF (.member 0 j) (atMostF k f))

theorem single_at_read {j k : Nat} (h : Spare f j k)
    (M : Domain) (a : Nat → ZFSet.{0}) (x z : ZFSet.{0}) :
    evaluateFormula M (arrowF (.member 0 j) (atMostF k f))
      (assign (assign a j x) 0 z) ↔
      (z ∈ x → AtMost M f (assign a 0 z)) := by
  obtain ⟨⟨_, hk, _, nj, nk⟩, hj, _⟩ := h
  rw [arrow_read, evaluateFormula, assigned, unassigned _ _ (Ne.symm hj),
    assigned, at_most_read hk nk]
  unfold AtMost
  have drop (b : ZFSet.{0}) := relates_fresh nj M a x z b
  unfold Relates at drop
  simp only [drop]

/-!
### 10.82  From visible inputs to all inputs

**Lemma.** Let x belong to a transitive domain M. Put
x at the fresh source position. The universally
quantified input test of Section 10.81 holds precisely
when the interpreted relation is single valued on x.

**Proof.** Take a member z of x. By transitivity it
belongs to M, so the input test can be specialized at
z. The guard is true. Section 10.81 gives uniqueness
for the output register at this input, which is the
comparison in Section 10.59.

In reverse, take any z in M. When z belongs to x,
the uniqueness hypothesis already compares outputs at
that input. Use the reverse reading of Section 10.81
to supply the implication. If the guard fails there is
nothing further to prove.

Transitivity was used for one purpose alone. The
external quantifier over members of x must not include
an input invisible to the formula.
-/

theorem single_read {j k : Nat} (h : Spare f j k)
    (tr : TransitiveDomain M) (hx : x ∈ M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M (singleF j k f) (assign a j x) ↔
      SingleOn M f a x := by
  rw [singleF, every_read]
  constructor
  · intro test z hz
    exact (single_at_read h M a x z).mp (test z (tr x hx z hz)) hz
  · intro uniq z _
    exact (single_at_read h M a x z).mpr (fun hz => uniq z hz)

/-!
### 10.83  Reverse the order of the arguments

For a proposed image u in position k, the comparison
will start from an output b in position one and look
for an input z at zero. This writes the arguments in
the reverse of the order used to define the relation.

**Calculation.** The input must pass the source guard
and make f true. After assigning x at j, u at k, b at
one and z at zero, the guard compares z to x. Indeed,
zero, one and k all miss j. Commute the two last
assignments by Section 10.76. The formula now sees
the arguments in their defining order.

The update at k and then the update at j can be removed
from the underlying parameter assignment by
Section 10.77. We obtain precisely membership of z in
x together with the relation from z to b. No choice
of a canonical representative of either argument occurs.
-/

def reachesF (j : Nat) (f : Formula) : Formula :=
  .someAt 0 (.both (.member 0 j) f)

theorem reaches_test {j k : Nat} (h : Spare f j k) (M : Domain)
    (a : Nat → ZFSet.{0}) (x u b z : ZFSet.{0}) :
    evaluateFormula M (.both (.member 0 j) f)
      (assign (assign (assign (assign a j x) k u) 1 b) 0 z) ↔
      z ∈ x ∧ Relates M f a z b := by
  obtain ⟨⟨oj, _, jk, nj, nk⟩, hj, _⟩ := h
  rw [evaluateFormula, evaluateFormula, assigned,
    unassigned _ _ (Ne.symm hj), unassigned _ _ (Ne.symm oj),
    unassigned _ _ jk, assigned, swap_assign _ (by decide : 1 ≠ 0)]
  exact and_congr Iff.rfl ((relates_fresh nk M (assign a j x) u z b).trans
    (relates_fresh nj M a x z b))

/-!
### 10.84  Exercise. Recover a preimage

**Problem.** With x in a transitive domain and the same
two spare positions, show that the existential search
of Section 10.83 is equivalent to having some related
input in x.

**Difficulty.** ★★★

**Conceptual hint.** Compare an existential quantifier
over M with an existential quantifier over members of x.

**Strategy.** Retain the same witness in both directions
and check where its domain membership is needed.

**Solution.** An internal witness z passes the source
guard and the relation test. Section 10.83 gives both
membership in x and the relation. Keep z and discard
the extra domain proof. Conversely, any witnessing
member z of x belongs to M by transitivity. Use it as
the internal witness and combine the two given facts
by the reverse direction of Section 10.83.

The proof needs no uniqueness and makes no demand on
whether the proposed output is itself in M.
-/

theorem reaches_read {j k : Nat} (h : Spare f j k)
    (tr : TransitiveDomain M) (hx : x ∈ M)
    (a : Nat → ZFSet.{0}) (u b : ZFSet.{0}) :
    evaluateFormula M (reachesF j f)
      (assign (assign (assign a j x) k u) 1 b) ↔
      ∃ z ∈ x, Relates M f a z b := by
  rw [reachesF, evaluateFormula]
  constructor
  · rintro ⟨z, _, test⟩
    exact ⟨z, (reaches_test h M a x u b z).mp test⟩
  · rintro ⟨z, hz, r⟩
    exact ⟨z, tr x hx z hz, (reaches_test h M a x u b z).mpr ⟨hz, r⟩⟩

/-!
### 10.85  Read the image comparison

The stored object u should contain exactly the outputs
reachable from the source. Bind an output b universally
at one. Equate membership in the set at k with the
existential search at zero. In this part of the formula
k holds the proposed image. Its previous use to save
an output was confined to the uniqueness test.

**Lemma.** Evaluation gives, for each b in M, equivalence
of membership in u and existence of a related source
member. Indeed, b is the new entry at one. Since k
differs from one, it still holds u. The left side of
the biconditional therefore reads membership of b in u.
The right side has exactly the assignment required by
Section 10.84, giving the desired existential. Applying
the biconditional reading under the universal binder
proves both implications.

The test has only compared points visible in M. The
definition of an exact image quantifies over all
ambient points.
-/

def imageF (j k : Nat) (f : Formula) : Formula :=
  everyF 1 (iffF (.member 1 k) (reachesF j f))

theorem image_test_read {j k : Nat} (h : Spare f j k)
    (tr : TransitiveDomain M) (hx : x ∈ M)
    (a : Nat → ZFSet.{0}) (u : ZFSet.{0}) :
    evaluateFormula M (imageF j k f) (assign (assign a j x) k u) ↔
      ∀ b ∈ M, b ∈ u ↔ ∃ z ∈ x, Relates M f a z b := by
  rw [imageF, every_read]
  apply forall_congr'
  intro b
  apply imp_congr_right
  intro _
  have ok := h.1.2.1
  rw [iff_read, evaluateFormula, assigned, unassigned _ _ (Ne.symm ok),
    assigned, reaches_read h tr hx]

/-!
### 10.86  Exercise. Rule out invisible members

**Problem.** Assume that both x and u lie in a transitive
domain. Show that the test in Section 10.85 is equivalent
to the full image specification of Section 10.59.

**Difficulty.** ★★★★

**Conceptual hint.** Membership in the proposed image
must itself imply visibility.

**Strategy.** Use transitivity on u for one implication
and the explicit domain clause of the specification
for the other.

**Solution.** If b belongs to u, transitivity puts b in
M. The internal test now supplies a related input.
Conversely a visible b with such an input belongs to
u by that test. This gives the full specification.
Starting instead with the specification, fix b in M.
In the forward direction discard the redundant proof
of visibility. In the reverse direction attach the
given proof to the witnessing input and use the exact
image test. This yields the internal comparison.
-/

theorem image_read {j k : Nat} (h : Spare f j k)
    (tr : TransitiveDomain M) (hx : x ∈ M)
    {u : ZFSet.{0}} (hu : u ∈ M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M (imageF j k f) (assign (assign a j x) k u) ↔
      IsImage M f a x u := by
  rw [image_test_read h tr hx]
  constructor
  · intro test b
    constructor
    · intro hb
      have inside := tr u hu b hb
      exact ⟨inside, (test b inside).mp hb⟩
    · exact fun hb => (test b hb.1).mpr hb.2
  · intro test b hb
    exact ⟨fun m => ((test b).mp m).2, fun r => (test b).mpr ⟨hb, r⟩⟩

/-!
### 10.87  A single instance of Replacement

For every source at j, require that the single-valuedness
test imply the existence of an image at k passing the
membership comparison. The saving binder in the
antecedent and the image binder in the consequent have
disjoint scopes. Both may use k.

**Reading theorem.** In a transitive domain this formula
means that every source in the domain on which the
relation is single valued has an exact image there.

**Proof.** Fix the source x chosen by the universal
quantifier. By Section 10.82 the antecedent becomes
single-valuedness on x. In the consequent the new binder
ranges over objects w in the domain. Apply Section 10.86
using membership of x and w in the domain. Exactly the
same w works in both readings of the existential.
The equivalence is preserved by the implication and
the outer universal quantifier.
-/

def replaceF (j k : Nat) (f : Formula) : Formula :=
  everyF j (arrowF (singleF j k f) (.someAt k (imageF j k f)))

theorem replace_read {j k : Nat} (h : Spare f j k)
    (tr : TransitiveDomain M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M (replaceF j k f) a ↔
      ∀ x ∈ M, SingleOn M f a x → ∃ w ∈ M, IsImage M f a x w := by
  rw [replaceF, every_read]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  rw [arrow_read, single_read h tr hx, evaluateFormula]
  apply imp_congr_right
  intro _
  exact exists_congr fun w => and_congr_right fun hw =>
    image_read h tr hx hw a

/-!
### 10.88  Forcing the instance

**Theorem.** Assume child closure, output closure and
uniform supply. At any admissible assignment and any
condition the instance of Section 10.87 is forced,
using the two indices computed in Section 10.77.

**Proof.** Apply Section 9.38. Take a filter from the
semantic test. It has the filter laws and uniform
truth. The value domain is transitive by child closure.
Use the reading theorem with the spare indices. Each
interpreted parameter belongs to the value domain,
witnessed by the corresponding assigned name.

Section 10.68 applies to these parameters and gives
precisely the implication for every possible source.
Thus the formula holds at the test filter. The
criterion now gives forcing at the original condition.

The closure hypothesis still refers to a particular
external selection of outputs. The proof does not
move that selection into a ground model.
-/

theorem forced_replacement (closed : ClosedNames T)
    (build : OutputClosed T) (supply : UniformSupply T)
    (hv : OnDomain T v) (p : P) (f : Formula) :
    forcesFormula T (replaceF (firstFresh f 1) (firstFresh f 1 + 1) f)
      v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen good _
  apply (replace_read (spare_indices f) (domain_transitive closed B) _).mpr
  have adm : ParametersIn (valueDomain B T) (value B ∘ v) :=
    fun i => ⟨v i, hv i, rfl⟩
  exact replacement_scheme gen.1 good closed build f _ adm

/-!
### 10.89  Exercise. Remove the supply hypothesis

**Problem.** Suppose the names are given as the range of
a map from an encodable type with a specified default
index. Assume that the conditions are encodable, the
range is closed under children and output trees, and
the assignment is admissible. Derive the forcing result
without taking uniform supply as a separate premise.

**Difficulty.** ★★★★

**Conceptual hint.** Uniform supply concerns how many
requirements are needed to test formulas. Output closure
concerns which names are present.

**Strategy.** Instantiate the scheduling theorem of
Section 9.37 with the same range and default index as
in the problem.

**Solution.** The two encodings, the default index and
child closure meet all hypotheses of Section 9.37.
Its conclusion supplies the missing premise of
Section 10.88 for exactly this range. Apply
that theorem with the given output closure, assignment,
condition and formula. The conclusion concerns every
formula separately with fresh indices computed from it.
We have retained the output closure assumption.
-/

theorem forced_replacement_encoded [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I)
    (closed : ClosedNames (Set.range L))
    (build : OutputClosed (Set.range L)) (hv : OnDomain (Set.range L) v)
    (p : P) (f : Formula) :
    forcesFormula (Set.range L)
      (replaceF (firstFresh f 1) (firstFresh f 1 + 1) f) v p :=
  forced_replacement closed build (uniform_supply L d closed) hv p f

/-!
### 10.90  A choice set for a disjoint family

Imagine laying the members of x on a table as separate
boxes. A mark on one object then registers in just one
box. Can a single set of marked objects record one
decision in every box, even when there are infinitely
many boxes?

Call a member b of x a *block*. The family is *inhabited
in each block* when every b contains some object. It has
*separate blocks* when a common element forces two blocks
to be equal. We allow x itself to be empty.

A *transversal* u meets every block in exactly one element.
For each block we require a witness z in both sets and a
proof that every w in both equals z. This formulation
leaves the behaviour of u outside the union unrestricted.

The disjoint-family form of *Choice* in a domain M asks
for a transversal in M for each such x in M. We use this
form throughout the argument. Equivalence with other
formulations in weak domains is a separate question.

Our route will be to order a supply of possible answers
externally, then use forcing to specify a name before
the filter is known. The crucial question is whether
the domain admits this name.
-/

def InhabitedBlocks (x : ZFSet.{0}) : Prop :=
  ∀ b ∈ x, ∃ z, z ∈ b

def SeparateBlocks (x : ZFSet.{0}) : Prop :=
  ∀ b ∈ x, ∀ c ∈ x, ∀ z, z ∈ b → z ∈ c → b = c

def Transversal (x u : ZFSet.{0}) : Prop :=
  ∀ b ∈ x, ∃ z, z ∈ b ∧ z ∈ u ∧ ∀ w, w ∈ b → w ∈ u → w = z

def BlockChoice (M : Domain) : Prop :=
  ∀ x ∈ M, InhabitedBlocks x → SeparateBlocks x →
    ∃ u ∈ M, Transversal x u

/-!
### 10.91  Exercise. Two ways to see an empty set

**Problem.** Determine which sets meet the transversal
test when the family is empty and when it consists of
one empty block. Does the domain with the empty set as
its only object satisfy the property of Section 10.90?

**Difficulty.** ★★

**Conceptual hint.** Distinguish the universal
quantifier over blocks from the existential quantifier
over their elements.

**Strategy.** In the second case, specialize the test at
the unique block. In the domain question first identify
all possible families.

**Solution.** Every u works for the empty family. Any
attempt to challenge it begins with membership in the
empty set. For the family containing one empty block,
the block belongs to the family by the singleton test.
A transversal would produce a member of this block,
which is impossible. The domain with just the empty
set has only the first family available. Take its one
object for the required transversal. □

This test gives a useful warning about inferring other
axioms from Choice. Compare the same domain in
Section 10.13.
-/

theorem empty_blocks (u : ZFSet.{0}) :
    Transversal ∅ u ∧ ¬ Transversal {∅} u := by
  constructor
  · intro b hb
    exact False.elim (ZFSet.notMem_empty b hb)
  · intro h
    obtain ⟨z, hz, _⟩ := h ∅ (ZFSet.mem_singleton.mpr rfl)
    exact ZFSet.notMem_empty z hz

theorem singleton_choice : BlockChoice {∅} := by
  intro x hx _ _
  have e : x = ∅ := hx
  subst x
  exact ⟨∅, rfl, (empty_blocks ∅).1⟩

/-!
### 10.92  A family of three blocks

Choose two sets x and y. Form a family consisting of
the singleton of x, the singleton of y and their
unordered pair. We will first isolate two facts which
hold even if x and y coincide.

**Lemma 10.92.** Every block is inhabited. Whenever
a family contains a singleton, every transversal of
that family contains the unique element of the
singleton.

**Proof.** Unpack the insertion used to build the
three-block family and then the remaining pair test.
In the first singleton use x, in the second use y,
and in the pair use x by the left alternative of the
membership rule. Coincidences can give more than one
way of finding a block, but each case supplies a witness.

For the second assertion, let the singleton of y be a
block. A transversal provides a witness z in that
singleton and in the transversal. The singleton test
says z equals y. Substitute this equality into the
second membership. This argument uses only existence
in the transversal test. □
-/

def overlapFamily (x y : ZFSet.{0}) : ZFSet.{0} :=
  insert ({x} : ZFSet.{0}) ({{y}, {x,y}} : ZFSet.{0})

theorem overlap_blocks (x y : ZFSet.{0}) :
    InhabitedBlocks (overlapFamily x y) := by
  intro b hb
  rw [overlapFamily, ZFSet.mem_insert_iff, ZFSet.mem_pair] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨x, ZFSet.mem_singleton.mpr rfl⟩
  · exact ⟨y, ZFSet.mem_singleton.mpr rfl⟩
  · exact ⟨x, ZFSet.mem_pair.mpr (Or.inl rfl)⟩

theorem singleton_forced_in {u : ZFSet.{0}}
    (h : Transversal x u) (hy : ({y} : ZFSet.{0}) ∈ x) : y ∈ u := by
  obtain ⟨z, hz, hu, _⟩ := h _ hy
  rwa [← ZFSet.mem_singleton.mp hz]

/-!
### 10.93  Exercise. Why disjointness matters

**Problem.** For distinct x and y, show that the
family of Section 10.92 fails the separation condition
and has no transversal, even in the ambient universe.

**Difficulty.** ★★★

**Conceptual hint.** A marked element can count twice
when blocks overlap.

**Strategy.** First compare the pair with a singleton.
Then apply the singleton lemma twice and uniqueness once.

**Solution.** Both singletons and the pair are blocks
by insertion and pair membership. The pair shares x
with its singleton. Equality of those blocks would put
y in the singleton of x, contradicting distinctness.
Now a transversal must include both x and y. In the
pair block both must equal its unique marked element.
Transitivity of equality would give x equal to y. □
-/

theorem overlap_obstruction (ne : x ≠ y) :
    ¬ SeparateBlocks (overlapFamily x y) ∧
    ¬ ∃ u, Transversal (overlapFamily x y) u := by
  have a : ({x} : ZFSet.{0}) ∈ overlapFamily x y := ZFSet.mem_insert _ _
  have b : ({y} : ZFSet.{0}) ∈ overlapFamily x y :=
    ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_pair.mpr (Or.inl rfl)))
  have c : ({x,y} : ZFSet.{0}) ∈ overlapFamily x y :=
    ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_pair.mpr (Or.inr rfl)))
  have hx : x ∈ ({x,y} : ZFSet.{0}) := ZFSet.mem_pair.mpr (Or.inl rfl)
  have hy : y ∈ ({x,y} : ZFSet.{0}) := ZFSet.mem_pair.mpr (Or.inr rfl)
  constructor
  · intro h
    have e := h _ c _ a x hx (ZFSet.mem_singleton.mpr rfl)
    rw [e] at hy
    exact ne (ZFSet.mem_singleton.mp hy).symm
  · rintro ⟨u, h⟩
    obtain ⟨z, _, _, uniq⟩ := h _ c
    exact ne ((uniq x hx (singleton_forced_in h a)).trans
      (uniq y hy (singleton_forced_in h b)).symm)

/-!
### 10.94  A least successful index

Let r be a sequence of sets. The statement *first in b
at n* means that entry n belongs to b and every earlier
entry misses b. A number is being minimized here. No
order on the entries themselves is needed.

**Lemma 10.94.** Once some entry hits a block, there is
exactly one first index for that block.

**Proof.** Use strong induction on an index n known to
hit. If an earlier index j hits, the induction hypothesis
at j gives a first index, with all earlier failures
already certified. If there is no such j, use n itself.
The same reasoning covers n equal to zero.

For uniqueness, compare two proposed first indices m
and n. If m is smaller, the success at m contradicts
the earlier failures recorded at n. The opposite strict
comparison is excluded by the symmetric argument.
Trichotomy leaves equality. □

The induction only assumes the existence of a hit.
It imposes no computability requirement on the entry
test, which may involve an arbitrary set.
-/

def FirstIn (r : Nat → ZFSet.{0}) (b : ZFSet.{0}) (n : Nat) : Prop :=
  r n ∈ b ∧ ∀ j < n, r j ∉ b

theorem first_in_exists {r : Nat → ZFSet.{0}} {n : Nat} (h : r n ∈ x) :
    ∃ i, FirstIn r x i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j < n, r j ∈ x
    · obtain ⟨j, hj, hjx⟩ := earlier
      exact ih j hj hjx
    · exact ⟨n, h, fun j hj hjx => earlier ⟨j, hj, hjx⟩⟩

theorem first_in_unique {r : Nat → ZFSet.{0}} {m n : Nat}
    (hm : FirstIn r x m) (hn : FirstIn r x n) : m = n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · exact False.elim (hn.2 _ h hm.1)
  · exact h
  · exact False.elim (hm.2 _ h hn.1)

/-!
### 10.95  From first indices to a transversal

Call u the *range of first hits* for x when its elements
are precisely the entries at the first successful
indices for blocks of x.

**Proposition 10.95.** Suppose r hits every block, the
blocks are separate, and u is the range of first hits.
Then u is a transversal.

**Proof.** Fix a block b. Take a hit and use Section 10.94
to find the first one, at i. The entry there is in b and
belongs to u by the defining test with b itself.

For uniqueness consider z in b and in u. Its membership
in u supplies a possibly different block c and a first
index j for c with entry z. Thus z belongs to c too.
Separation of the blocks gives c equal to b. We can
now compare the indices by Section 10.94. They coincide,
so z equals the entry at i. □

This is where it matters that a membership claim about
u gives the block of origin. Knowing only that each
block has some marked element would lose that information.
-/

def FirstRange (r : Nat → ZFSet.{0}) (x u : ZFSet.{0}) : Prop :=
  ∀ z, z ∈ u ↔ ∃ b ∈ x, ∃ n, FirstIn r b n ∧ r n = z

theorem first_range_transversal {r : Nat → ZFSet.{0}} {u : ZFSet.{0}}
    (cover : ∀ b ∈ x, ∃ n, r n ∈ b) (sep : SeparateBlocks x)
    (hu : FirstRange r x u) : Transversal x u := by
  intro b hb
  obtain ⟨k, hk⟩ := cover b hb
  obtain ⟨i, hi⟩ := first_in_exists hk
  refine ⟨r i, hi.1, (hu _).mpr ⟨b, hb, i, hi, rfl⟩, ?_⟩
  intro z hz hzu
  obtain ⟨c, hc, j, hj, e⟩ := (hu z).mp hzu
  have mem : z ∈ c := e ▸ hj.1
  have eq := sep c hc b hb z mem hz
  subst c
  exact e.symm.trans (congrArg r (first_in_unique hj hi))

/-!
### 10.96  Exercise. Every entry is the same

**Problem.** Let r constantly return z. Determine every
first index for the singleton of z. Compute a range of
first hits for the family whose sole block is this
singleton.

**Difficulty.** ★★

**Conceptual hint.** Repeated entries do not give
repeated first indices.

**Strategy.** Verify the defining conjunction at zero,
then invoke uniqueness. Prove the proposed range by
testing membership in both directions.

**Solution.** Zero succeeds by singleton membership.
There is no natural number below zero. Uniqueness forces
every first index to be zero. Conversely an index equal
to zero passes the test by substitution. The singleton
of z is the required range. Each member equals z, so
the unique block and index zero witness its origin.
In reverse, any proposed witness at any index has
entry z, which puts the object in the singleton. □
-/

theorem repeat_first (z : ZFSet.{0}) (n : Nat) :
    FirstIn (fun _ => z) {z} n ↔ n = 0 := by
  have h : FirstIn (fun _ => z) {z} 0 :=
    ⟨ZFSet.mem_singleton.mpr rfl, fun j hj =>
      False.elim (Nat.not_lt_zero j hj)⟩
  exact ⟨fun g => first_in_unique g h, fun e => e.symm ▸ h⟩

theorem constant_range (z : ZFSet.{0}) :
    FirstRange (fun _ => z) {{z}} {z} := by
  intro w
  constructor
  · intro hw
    exact ⟨{z}, ZFSet.mem_singleton.mpr rfl, 0,
      (repeat_first z 0).mpr rfl, (ZFSet.mem_singleton.mp hw).symm⟩
  · rintro ⟨_, _, _, _, e⟩
    exact ZFSet.mem_singleton.mpr e.symm

/-!
### 10.97  Encoding the earlier failures

We now need a name that will work for different filters.
Reserve register zero for the family and one for the
block. Store the candidate at position j in register
j plus two. These conventions let us ask about a finite
initial segment using a finite formula.

Let the formula for zero earlier failures be reflexive
equality at register one. For the next stage conjoin
the old formula with the negation of the new membership
test.

**Lemma 10.97.** The formula at n holds precisely when
every entry with index below n misses the block.

**Proof.** At zero both sides hold, by reflexivity and
the absence of smaller naturals. At the successor of n,
evaluate the conjunction and use the induction hypothesis.
Given an index below the successor, it is either below n
or equal to n. Apply the previous failures or the last
failure accordingly. Conversely restrict the universal
claim to indices below n, then apply it once more at n.
This recovers both conjuncts. □
-/

def missBefore : Nat → Formula
  | 0 => .equal 1 1
  | n + 1 => .both (missBefore n) (.neg (.member (n+2) 1))

theorem miss_read (M : Domain) (a : Nat → ZFSet.{0}) (n : Nat) :
    evaluateFormula M (missBefore n) a ↔
      ∀ j < n, a (j+2) ∉ a 1 := by
  induction n with
  | zero =>
    rw [missBefore, evaluateFormula]
    exact ⟨fun _ j hj => False.elim (Nat.not_lt_zero j hj), fun _ => rfl⟩
  | succ n ih =>
    rw [missBefore, evaluateFormula, ih, evaluateFormula, evaluateFormula]
    constructor
    · rintro ⟨prev, last⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact prev j h
      · exact last
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj),
        h _ (Nat.lt_succ_self n)⟩

/-!
### 10.98  Exercise. Reading a search query

**Problem.** For a list L indexed by all natural numbers,
a family name t in its range and a proposed block L m,
give an admissible assignment and a formula testing that
the block belongs to the family and the first hit is
at n. Prove the interpretation.

**Difficulty.** ★★★

**Conceptual hint.** Block and candidate may be given
by different occurrences of the same name.

**Strategy.** Use registers zero and one as in
Section 10.97. Keep the two positive tests outside the
recursive test.

**Solution.** Install t, then L m, then all entries of L
in order. The first is admitted by hypothesis, the next
by index m and the others by their respective indices.
Evaluate the two conjunctions. The membership atoms say
that the block value belongs to the family value and that
the candidate value belongs to the block value. By
Section 10.97 the remaining conjunct excludes all earlier
hits. This is precisely the definition in Section 10.94.
The interpretation itself needs no closure hypothesis. □
-/

def firstTest (n : Nat) : Formula :=
  .both (.member 1 0) (.both (.member (n+2) 1) (missBefore n))

def searchEnv (L : Nat → NameTree X) (t : NameTree X) (m : Nat) :
    Nat → NameTree X
  | 0 => t
  | 1 => L m
  | n + 2 => L n

theorem search_on {L : Nat → NameTree X} {t : NameTree X}
    (ht : t ∈ Set.range L) (m : Nat) :
    OnDomain (Set.range L) (searchEnv L t m)
  | 0 => ht
  | 1 => ⟨m, rfl⟩
  | n + 2 => ⟨n, rfl⟩

theorem first_test_read (L : Nat → NameTree X) (t : NameTree X)
    (B : X → Prop) (n m : Nat) :
    TrueAt (Set.range L) B (firstTest n) (searchEnv L t m) ↔
      value B (L m) ∈ value B t ∧
        FirstIn (value B ∘ L) (value B (L m)) n := by
  unfold TrueAt firstTest
  rw [evaluateFormula, evaluateFormula, evaluateFormula,
    evaluateFormula, miss_read]
  rfl

/-!
### 10.99  A name for the selected entries

Make a slot from indices m and n and a condition p
forcing the query of Section 10.98. Attach label p and
child L n. The definition uses the forcing relation
and the list of names. The future filter plays no part
in the slot specification.

**Lemma 10.99.** Assume uniform truth for the range of L
and let t lie in that range. Every member of the value
of the constructed tree comes from a first hit for a
block in the value of t.

**Proof.** Unpack a membership witness into a slot, its
accepted label and the equality identifying the member.
The slot contains the forcing proof. The assignment is
admissible by Section 10.98, so the accepted label
witnesses the forcing side of uniform truth. Its other
side evaluates the query. Reading that evaluation gives
the required block and first index. The equality supplied
by the original slot identifies the candidate value with
the given member. □
-/

abbrev SearchSlot (L : Nat → NameTree P) (t : NameTree P) :=
  Σ m : Nat, Σ n : Nat, {p : P //
    forcesFormula (Set.range L) (firstTest n) (searchEnv L t m) p}

def selectTree (L : Nat → NameTree P) (t : NameTree P) : NameTree P :=
  guarded (fun d : SearchSlot L t => d.2.2.val)
    (fun d => L d.2.1)

theorem select_forward {L : Nat → NameTree P}
    (good : UniformTruth (Set.range L) A) (ht : t ∈ Set.range L)
    (hz : x ∈ value A (selectTree L t)) :
    ∃ b ∈ value A t, ∃ n, FirstIn (value A ∘ L) b n ∧
      (value A ∘ L) n = x := by
  obtain ⟨d, hd, e⟩ := (value_mem A _ x).mp hz
  change SearchSlot L t at d
  obtain ⟨m, n, p, test⟩ := d
  have read := (good (firstTest n) _ (search_on ht m)).mp ⟨p, hd, test⟩
  obtain ⟨mem, first⟩ := (first_test_read L t A n m).mp read
  exact ⟨_, mem, n, first, e⟩

/-!
### 10.100  Recovering every first hit

**Theorem 10.100.** If the range of L is closed under
children, the hypotheses of Section 10.99 give the
exact range of first hits for the sequence of values.

**Proof.** First observe that every object in the value
domain has an index. A witness is a name in the range,
together with its value equation. Unpacking membership
in the range gives the required index.

One direction is Section 10.99. For the other, suppose
a block b of the family has first hit at n with value z.
Transitivity from Section 10.1 places b in the value
domain. Choose an index m for b by the observation above.
The two tests of Section 10.98 now hold. The reverse
direction of uniform truth supplies an accepted condition
p forcing the query. The triple of indices m, n and
label p, together with this proof, is an actual slot.
Its child has value z, as required. □

No canonical presentation of b was selected. Any index
for its value gives a usable assignment.
-/

theorem value_index {B : X → Prop} {L : Nat → NameTree X}
    (hx : x ∈ valueDomain B (Set.range L)) :
    ∃ i, value B (L i) = x := by
  obtain ⟨_, ⟨i, rfl⟩, e⟩ := hx
  exact ⟨i, e⟩

theorem select_value {L : Nat → NameTree P}
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L) :
    FirstRange (value A ∘ L) (value A t) (value A (selectTree L t)) := by
  intro z
  refine ⟨select_forward good ht, ?_⟩
  rintro ⟨b, hb, n, first, e⟩
  have dom := domain_transitive closed A _ ⟨t, ht, rfl⟩ b hb
  obtain ⟨m, rfl⟩ := value_index dom
  have read := (first_test_read L t A n m).mpr ⟨hb, first⟩
  obtain ⟨p, hp, test⟩ := (good _ _ (search_on ht m)).mpr read
  exact (value_mem A _ z).mpr ⟨⟨m, n, p, test⟩, hp, e⟩

/-!
### 10.101  Exercise. Two uses of transitivity

**Problem.** Suppose x is in the value domain of a list
closed under children. If each block is inhabited, prove
that the list of values hits every block. Deduce a
transversal for a disjoint family under uniform truth.

**Difficulty.** ★★★★

**Conceptual hint.** The object to be indexed lies two
membership steps below the given family.

**Strategy.** Descend one step to the block and another
to its witness. Apply the index observation of
Section 10.100. Then use Section 10.95.

**Solution.** Let b belong to x. Take z in b. By
transitivity b is in the domain since x is, and z is
in the domain since b is. An index for z gives the
required hit. For the value of an admitted name t, use
this very name to place the family in the domain. The
first-hit range is the value of the search tree by
Section 10.100. With separate blocks, Section 10.95
identifies this value as a transversal. □
-/

theorem blocks_covered {B : X → Prop} {L : Nat → NameTree X}
    (closed : ClosedNames (Set.range L))
    (hx : x ∈ valueDomain B (Set.range L)) (h : InhabitedBlocks x) :
    ∀ b ∈ x, ∃ n, (value B ∘ L) n ∈ b := by
  intro b hb
  obtain ⟨z, hz⟩ := h b hb
  have tr := domain_transitive closed B
  obtain ⟨n, rfl⟩ := value_index (tr b (tr x hx b hb) z hz)
  exact ⟨n, hz⟩

theorem select_transversal {L : Nat → NameTree P}
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (h : InhabitedBlocks (value A t)) (sep : SeparateBlocks (value A t)) :
    Transversal (value A t) (value A (selectTree L t)) :=
  first_range_transversal (blocks_covered closed ⟨t, ht, rfl⟩ h)
    sep (select_value good closed ht)

/-!
### 10.102  Where closure enters Choice

**Theorem 10.102.** Let L enumerate names. Suppose its
range is closed under children and also contains the
search tree of every name in the range, using this
same L to form each tree. If a filter admits uniform
truth for the range, its value domain satisfies the
disjoint-family form of Choice.

**Proof.** An input family in the value domain is
presented by some admitted t. For inhabited and separate
blocks, Section 10.101 provides a transversal, the value
of the search tree for t. To witness the remaining
domain-membership requirement use that tree, its admission
by the new closure hypothesis and reflexivity of its
value equation. □

The search test at each n is finite. The new name
assembles slots for arbitrarily large n. An external
enumeration alone supplies no certificate that this
assembly is available inside a proposed ground model.
Even the enumeration used to describe the assembly
may be external. This conditional theorem keeps that
issue visible in its hypotheses.
-/

def SearchClosed (L : Nat → NameTree P) : Prop :=
  ∀ t ∈ Set.range L, selectTree L t ∈ Set.range L

theorem domain_choice {L : Nat → NameTree P}
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (build : SearchClosed L) :
    BlockChoice (valueDomain A (Set.range L)) := by
  rintro _ ⟨t, ht, rfl⟩ h sep
  exact ⟨_, ⟨_, build t ht, rfl⟩, select_transversal good closed ht h sep⟩

/-!
### 10.103  Exercise. Search over a leaf

**Problem.** Assume uniform truth for the range of L
and suppose the leaf occurs in L. Compute the value of
the search tree on the leaf. Do you need either of the
closure hypotheses of Section 10.102?

**Difficulty.** ★★

**Conceptual hint.** Seek an inclusion in the empty
set. The forward calculation may suffice.

**Strategy.** Look at the block that a successful slot
would have to supply. Finish by extensionality.

**Solution.** A member of the value would, by
Section 10.99, give a block in the value of the leaf.
That value is empty. This rules out every proposed
member. The opposite inclusion holds because the empty
set has no members. Extensionality gives equality with
the empty set. Neither closure hypothesis is used.
The computation asks for the value of a specified tree,
so admission of that tree is unnecessary. □
-/

theorem blank_select (L : Nat → NameTree P)
    (good : UniformTruth (Set.range L) A)
    (ht : leaf P ∈ Set.range L) :
    value A (selectTree L (leaf P)) = ∅ := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨b, hb, _⟩ := select_forward good ht hz
    rw [blank_value] at hb
    exact False.elim (ZFSet.notMem_empty b hb)
  · exact fun hz => False.elim (ZFSet.notMem_empty z hz)

/-!
### 10.104  Expressing inhabitedness

The search construction used indices for names. Its
conclusion can be written entirely in the language of
membership and equality. To prepare that sentence put
the family in register zero. Its blocks will be tested
using register one.

**Lemma 10.104.** In a transitive domain containing the
family, the formula below states exactly that each
block is inhabited.

**Proof.** Expand the universal quantifier over blocks,
the implication and the existential quantifier at two.
The updates leave the family in place. The result says
that each domain object belonging to the family contains
a domain object.

Starting with this test, take an arbitrary block. It
lies in the domain by transitivity, so the test supplies
a member. In reverse start with an admitted block in the
family and take a member by inhabitedness. Transitivity
at the block admits this member as an existential
witness. The two directions use transitivity at
different levels. □
-/

def inhabitedF : Formula :=
  everyF 1 (arrowF (.member 1 0) (.someAt 2 (.member 2 1)))

theorem inhabited_read (tr : TransitiveDomain M) (a : Nat → ZFSet.{0})
    (hx : a 0 ∈ M) :
    evaluateFormula M inhabitedF a ↔ InhabitedBlocks (a 0) := by
  have raw : evaluateFormula M inhabitedF a ↔
      ∀ b ∈ M, b ∈ a 0 → ∃ z ∈ M, z ∈ b := by
    simp only [inhabitedF, every_read, arrow_read]
    simp [evaluateFormula, assign]
  rw [raw]
  constructor
  · intro test b hb
    obtain ⟨z, _, hz⟩ := test b (tr _ hx b hb) hb
    exact ⟨z, hz⟩
  · intro h b inside hb
    obtain ⟨z, hz⟩ := h b hb
    exact ⟨z, tr _ inside z hz, hz⟩

/-!
### 10.105  Translating disjointness

Reserve registers one and two for blocks, and three
for a proposed common member. After guarding the first
two quantifiers by membership in the family, guard
equality of the two blocks by the two memberships of
the proposed element.

**Lemma 10.105.** For a family in a transitive domain
this formula is equivalent to separation of the blocks.

**Proof.** Expand the three universal quantifiers and
their implications. All register indices are distinct,
so the updates give the displayed test on domain objects.
For the ambient assertion take two blocks b and c and
a common member z. Both blocks are admitted by
transitivity at the family. Membership in b already
admits z. The test applied to these three objects and
their membership proofs gives equality. Conversely the
ambient assertion can be applied directly to any three
admitted objects passing the guards. □

The variable at three will be available again when this
formula is used as a premise of an implication. Its
binding ends within the premise.
-/

def disjointF : Formula :=
  everyF 1 (arrowF (.member 1 0)
    (everyF 2 (arrowF (.member 2 0)
      (everyF 3 (arrowF (.member 3 1)
        (arrowF (.member 3 2) (.equal 1 2)))))))

theorem disjoint_read (tr : TransitiveDomain M) (a : Nat → ZFSet.{0})
    (hx : a 0 ∈ M) :
    evaluateFormula M disjointF a ↔ SeparateBlocks (a 0) := by
  have raw : evaluateFormula M disjointF a ↔
      ∀ b ∈ M, b ∈ a 0 → ∀ c ∈ M, c ∈ a 0 →
        ∀ z ∈ M, z ∈ b → z ∈ c → b = c := by
    simp only [disjointF, every_read, arrow_read]
    simp [evaluateFormula, assign]
  rw [raw]
  constructor
  · intro test b hb c hc z hz
    have bm := tr _ hx b hb
    exact test b bm hb c (tr _ hx c hc) hc z (tr _ bm z hz) hz
  · intro sep b _ hb c _ hc z _
    exact sep b hb c hc z

/-!
### 10.106  Exercise. One witness and all competitors

**Problem.** Place a block at register one and the
proposed transversal at three. Write the test for their
intersection to have exactly one member and justify it
when only the block is known to lie in a transitive
domain.

**Difficulty.** ★★★

**Conceptual hint.** Every candidate for the
intersection already belongs to the block.

**Strategy.** Choose a witness at two. Use four for
a competitor and require equality to the witness under
the two membership guards.

**Solution.** Expand the existential quantifier before
the universal one. Their distinct indices preserve the
two given sets. If the internal test succeeds, retain
its witness. Every ambient competitor in the block
lies in the domain by transitivity, so the internal
uniqueness clause applies. Conversely an ambient witness
in the block is admitted for the existential test by
transitivity. Its uniqueness applies in particular to
competitors in the domain. No membership of the
proposed transversal in the domain was used. □
-/

def oneHitF : Formula :=
  .someAt 2 (.both (.member 2 1) (.both (.member 2 3)
    (everyF 4 (arrowF (.member 4 1) (arrowF (.member 4 3) (.equal 4 2))))))

theorem one_hit_read (tr : TransitiveDomain M) (a : Nat → ZFSet.{0})
    (hb : a 1 ∈ M) :
    evaluateFormula M oneHitF a ↔ ∃ z, z ∈ a 1 ∧ z ∈ a 3 ∧
      ∀ w, w ∈ a 1 → w ∈ a 3 → w = z := by
  have raw : evaluateFormula M oneHitF a ↔
      ∃ z ∈ M, z ∈ a 1 ∧ z ∈ a 3 ∧
        ∀ w ∈ M, w ∈ a 1 → w ∈ a 3 → w = z := by
    simp [oneHitF, every_read, arrow_read, evaluateFormula, assign]
  rw [raw]
  constructor
  · rintro ⟨z, _, hz, hu, uniq⟩
    exact ⟨z, hz, hu, fun w hw => uniq w (tr _ hb w hw) hw⟩
  · rintro ⟨z, hz, hu, uniq⟩
    exact ⟨z, tr _ hb z hz, hz, hu, fun w _ => uniq w⟩

/-!
### 10.107  One transversal for all the blocks

Put the family at zero and the proposed transversal
at three. For every object at one, ask for the test of
Section 10.106 whenever that object is in the family.

**Lemma 10.107.** If the domain is transitive and
contains the family, evaluation of this formula agrees
with the transversal test of Section 10.90.

**Proof.** Expand the universal binder at one. Fix an
admitted b. After the update, register one contains b,
so Section 10.106 applies to the consequent of the
implication. The family and proposed transversal are
unchanged. Thus the implication is exactly the required
test for b under the guard that b is a block.

To apply the universal formula to an arbitrary block,
first infer its admission from transitivity at the
family. In the other direction the ambient transversal
test already applies to each admitted block once the
guard is supplied. □

In particular the proposed transversal has survived
the whole argument unchanged. We can now bind it
outside the universal quantifier on blocks.
-/

def transversalF : Formula := everyF 1 (arrowF (.member 1 0) oneHitF)

theorem transversal_read (tr : TransitiveDomain M) (a : Nat → ZFSet.{0})
    (hx : a 0 ∈ M) :
    evaluateFormula M transversalF a ↔ Transversal (a 0) (a 3) := by
  rw [transversalF, every_read]
  have step (b : ZFSet.{0}) (hb : b ∈ M) :
      evaluateFormula M (arrowF (.member 1 0) oneHitF) (assign a 1 b) ↔
        (b ∈ a 0 → ∃ z, z ∈ b ∧ z ∈ a 3 ∧
          ∀ w, w ∈ b → w ∈ a 3 → w = z) := by
    have ok : assign a 1 b 1 ∈ M := by rwa [assigned]
    rw [arrow_read, one_hit_read tr _ ok]
    simp [evaluateFormula, assign]
  constructor
  · intro test b hb
    have bm := tr _ hx b hb
    exact (step b bm).mp (test b bm) hb
  · intro h b bm
    exact (step b bm).mpr (h b)

/-!
### 10.108  The Choice sentence

Bind zero universally. Under the two premises of
Section 10.104 and Section 10.105 choose a set at three
and apply Section 10.107. In the disjointness premise
three denoted a common element. Its local binder does
not extend into the conclusion.

**Theorem 10.108.** In a transitive domain the resulting
sentence expresses exactly the property of Section 10.90
for every initial assignment.

**Proof.** For an admitted family x the assignment
updated at zero satisfies the membership assumption of
both premise lemmas. They identify the two antecedents
with inhabitedness and separation. Assume both and
expand the existential binder. Compare possible
witnesses u one at a time, retaining the requirement
that u be admitted. Assigning u at three leaves x at
zero. Thus Section 10.107 gives exactly the transversal
test for x and u. All replacements were equivalences,
so this proves both directions. □
-/

def choiceF : Formula :=
  everyF 0 (arrowF inhabitedF
    (arrowF disjointF (.someAt 3 transversalF)))

theorem choice_read (tr : TransitiveDomain M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M choiceF a ↔ BlockChoice M := by
  rw [choiceF, every_read]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  have ok : assign a 0 x 0 ∈ M := by rwa [assigned]
  rw [arrow_read, inhabited_read tr _ ok, arrow_read, disjoint_read tr _ ok,
    evaluateFormula, assigned]
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  have mem : assign (assign a 0 x) 3 u 0 ∈ M := by
    simp [assign, hx]
  rw [transversal_read tr _ mem]
  simp [assign]

/-!
### 10.109  Forcing the Choice sentence

**Theorem 10.109.** Suppose the conditions are encodable
and the list L of names indexed by the natural numbers
is closed under children and the search construction.
Every condition forces the Choice sentence of
Section 10.108 for every admissible assignment over
the range of L.

**Proof.** Take zero as the default list index. The
encoding hypotheses and child closure give the uniform
supply of Section 9.37. Use the fixed-condition
criterion of Section 9.38. In each relevant filter,
child closure makes the value domain transitive.
Uniform truth in this filter and the two closures give
Choice by Section 10.102. Apply Section 10.108 to obtain
the required evaluation. The criterion now gives forcing
at the original condition. □

The hypotheses serve different purposes. Encodability
and child closure supply filters. The search construction
identifies a value and its admission gives a set in the
domain. The theorem does not show that an arbitrary
ground model can carry out the external search.
-/

theorem forced_choice [Encodable P] {L : Nat → NameTree P}
    (closed : ClosedNames (Set.range L)) (build : SearchClosed L)
    (hv : OnDomain (Set.range L) v) (p : P) :
    forcesFormula (Set.range L) choiceF v p := by
  have supply := uniform_supply L 0 closed
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ good _
  exact (choice_read (domain_transitive closed B) _).mpr
    (domain_choice good closed build)

/-!
### 10.110  Exercise. A domain too small for pairs

**Problem.** Let the conditions be encodable and use
just the leaf as the domain of names. Prove directly
that every condition forces the Choice sentence at the
constant assignment. Compare Section 10.17.

**Difficulty.** ★★★★

**Conceptual hint.** A small domain can have very few
families to test.

**Strategy.** Use a constant list for uniform supply.
Compute the value domain before invoking Section 10.91.

**Solution.** The constant list of leaves has range
the singleton of the leaf. Every occurrence gives the
leaf and zero supplies an occurrence. Child closure
holds because the leaf has no slots. Section 9.37 gives
uniform supply. The constant assignment is admitted.
Apply Section 9.38 and use transitivity to translate
the sentence by Section 10.108. For every filter the
value domain consists solely of the empty set. It
satisfies the property by Section 10.91, completing
the forcing proof. Section 10.17 showed the failure
of the pairing sentence in this very value domain. □
-/

theorem leaf_forces_choice [Encodable P] (p : P) :
    forcesFormula {leaf P} choiceF (fun _ => leaf P) p := by
  let L : Nat → NameTree P := fun _ => leaf P
  have e : Set.range L = {leaf P} := by
    ext s
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, Eq.symm h⟩⟩
  have closed := (only_leaf (fun _ : P => False)).1
  have supply : UniformSupply {leaf P} := by
    rw [← e]
    apply uniform_supply L 0
    rwa [e]
  have hv : OnDomain {leaf P} (fun _ => leaf P) := fun _ => rfl
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ _ _
  apply (choice_read (domain_transitive closed B) _).mpr
  rw [(only_leaf B).2]
  exact singleton_choice

/-!
## 11. Cohen forcing

### 11.1  Conditions with gaps

A record saying that the second switch is on need not
say anything about the first. Chapter 1 used initial
segments. We now allow any finite collection of recorded
bits. This is the finite partial function presentation
of Cohen forcing for one binary sequence.

Represent a partial record by a function on natural
numbers returning either no entry or one Boolean bit.
Require a bound n at and beyond which all entries are
absent. This is our convention for finite support on
the natural numbers. The bound is evidence, so two
different bounds do not give different records.

A refinement retains each recorded answer. A branch
reads the record if it has all those answers. In the
order convention of Chapter 5 the refining condition
is stronger.

**Lemma 11.1.** Refinements compose and readings pass
to weaker records. Indeed, take any answer in the
original record. Pass it through the first refinement,
then through the second. For the reading statement,
pass it through the refinement and read it there. □

We state order and reading laws without the bound
whenever the argument ignores it.
-/

abbrev PartialBits := Nat → Option Bool

def BoundedBits (f : PartialBits) : Prop :=
  ∃ n, ∀ i, n ≤ i → f i = none

def RefinesBits (g f : PartialBits) : Prop :=
  ∀ i b, f i = some b → g i = some b

def ReadsBits (x : Branch) (f : PartialBits) : Prop :=
  ∀ i b, f i = some b → x i = b

theorem refines_trans {f g h : PartialBits}
    (a : RefinesBits h g) (b : RefinesBits g f) : RefinesBits h f :=
  fun i v hv => a i v (b i v hv)

theorem read_weaker {f g : PartialBits} {x : Branch}
    (a : ReadsBits x g) (h : RefinesBits g f) : ReadsBits x f :=
  fun i b e => a i b (h i b e)

/-!
### 11.2  Exercise. Order and completion

**Problem.** Prove the remaining partial order laws for
refinement. Give a reading of every partial record even
when a bound is unavailable.

**Difficulty.** ★★

**Conceptual hint.** At a blank coordinate, mutual
refinement only gives information if the other record
contains a bit.

**Strategy.** Use function extensionality, splitting on
the two possible forms of an optional answer. For the
completion, fix one default.

**Solution.** Reflexivity returns the answer it is given.
For antisymmetry, suppose the records refine one another.
At a recorded coordinate of the first, the second has
the same answer. At a blank coordinate a blank in the
second gives immediate equality, and a recorded answer
would propagate back to the first, contradicting the
blank. Thus the two functions agree everywhere.

For a completion replace each blank by the default
Boolean and leave every recorded bit unchanged. At
a coordinate known to have an answer the default
operation simply returns the answer. □
-/

theorem refines_order (f : PartialBits) :
    RefinesBits f f ∧ ∀ g, RefinesBits f g → RefinesBits g f → f = g := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro g a b
  funext i
  cases h : f i with
  | some v => exact (b i v h).symm
  | none =>
    cases k : g i with
    | none => rfl
    | some v => exact h.symm.trans (a i v k)

def resolveBits (f : PartialBits) (b : Bool) : Branch :=
  fun i => (f i).getD b

theorem resolve_reads (f : PartialBits) (b : Bool) :
    ReadsBits (resolveBits f b) f := by
  intro i v h
  simp [resolveBits, h]

/-!
### 11.3  Recovering the order from cylinders

Call the collection of branches reading f its *cylinder*.
A bit is fixed throughout this cylinder exactly when
f explicitly records it.

**Proof.** If the coordinate is blank, use the opposite
of the proposed answer as the default in Section 11.2.
The resulting reading is a counterexample. Otherwise
complete with false and compare the value there with
the proposed answer. They must agree because both
describe the same reading. The reverse implication is
the definition of reading. □

**Corollary 11.3.** The record g refines f exactly
when every branch reading g also reads f.

**Proof.** One direction is Section 11.1. Conversely
fix any answer of f. By the cylinder inclusion each
reading of g must give this answer. Apply the result
above to recover it in g. □

The reverse implication explains why the cylinder
remembers more than mere compatibility.
-/

theorem bits_test (f : PartialBits) (i : Nat) (b : Bool) :
    (∀ x, ReadsBits x f → x i = b) ↔ f i = some b := by
  constructor
  · intro test
    cases h : f i with
    | none =>
      have wrong := test _ (resolve_reads f (!b))
      simp [resolveBits, h] at wrong
    | some v =>
      have r := resolve_reads f false
      exact congrArg some ((r i v h).symm.trans (test _ r))
  · exact fun h x hx => hx i b h

theorem bits_cylinder (f g : PartialBits) :
    RefinesBits g f ↔ ∀ x, ReadsBits x g → ReadsBits x f := by
  constructor
  · exact fun h _ r => read_weaker r h
  · intro h i b e
    exact (bits_test g i b).mp (fun x hx => h x hx i b e)

/-!
### 11.4  Turning lists into partial functions

Use the optional lookup operation on a list s to make
a partial record. The first missing entry occurs at
the length of the list. Every coordinate at or beyond
that length has no answer, giving the required bound.

**Lemma 11.4.** A branch reads this partial record
exactly when it fits the original list.

**Proof.** Suppose first that the branch reads the
record. At an index below the length, optional lookup
returns the actual indexed entry. Apply the reading
hypothesis with that entry. This gives the pointwise
equalities in the definition of fitting.

Conversely, an answer from optional lookup says by
Section 1.6 that every branch fitting the list gives
that answer. Apply this statement to the given branch
at the specified index. This handles every recorded
answer, which is the entire reading requirement. □

In the next step we must reflect the order as well.
Cylinder inclusion will supply agreement, but the
length inequality deserves an explicit check.
-/

def asBits (s : Condition) : PartialBits := fun i => s[i]?

theorem as_bits_bounded (s : Condition) : BoundedBits (asBits s) :=
  ⟨s.length, fun _ hi => List.getElem?_eq_none hi⟩

theorem as_bits_read (x : Branch) (s : Condition) :
    ReadsBits x (asBits s) ↔ Fits x s := by
  constructor
  · intro h i hi
    exact h i _ (List.getElem?_eq_getElem hi)
  · intro h i b e
    exact (bit_test s i b).mpr e x h

/-!
### 11.5  Exercise. Reflecting the order

**Problem.** Show that t extends s precisely when
the record of t refines the record of s.

**Difficulty.** ★★★

**Conceptual hint.** If t were shorter, ask what its
own record says at the index equal to its length.

**Strategy.** Once the length comparison is available,
complete t with false and use the shared prefix argument
of Section 1.8.

**Solution.** Suppose first that the records refine in
the indicated order. If t were shorter than s, the
entry of s at the length of t would have to occur at
the same index in t. Lookup there returns no entry.
Thus s is no longer than t. The completion of t fits
t and reads its record. It reads the weaker record of
s and so fits s. The length inequality and shared
prefix lemma give the extension.

For the other direction, a reading of the record of
t fits t. Restrict it to s and convert back to a
reading. Section 11.3 gives refinement. □
-/

theorem as_bits_reflect (s t : Condition) :
    RefinesBits (asBits t) (asBits s) ↔ Extends t s := by
  constructor
  · intro h
    have bound : s.length ≤ t.length := by
      by_contra miss
      have inside := Nat.lt_of_not_ge miss
      have e := h _ _ (List.getElem?_eq_getElem inside)
      change t[t.length]? = some _ at e
      rw [List.getElem?_eq_none le_rfl] at e
      contradiction
    have ht := fill_fits t false
    have hs := read_weaker ((as_bits_read _ _).mpr ht) h
    exact shared_prefix ((as_bits_read _ _).mp hs) ht bound
  · intro h
    apply (bits_cylinder _ _).mpr
    intro x hx
    exact (as_bits_read x s).mpr (restrict_fit h ((as_bits_read x t).mp hx))

/-!
### 11.6  A record outside the image

For an index i and a bit b put a single answer b at i
and leave every other position blank. The successor
of i is a bound. Any index at or beyond the successor
differs from i, so the record there is empty.

**Counterexample 11.6.** The record with just the
answer b at position one is outside the image of
the list representation, for either value of b.

**Proof.** Suppose a list s represents this record.
Its lookup at one succeeds. The test for optional
lookup supplies the strict inequality between one and
the length of s. In particular zero is a valid index.
The proposed equality of records says the lookup at
zero is empty. The indexed lookup rule says it returns
the first bit. Those two conclusions are incompatible. □

The missing record is perfectly legitimate information.
To compare forcing with the two presentations we need
a way to refine it to information from a list while
retaining its answer.
-/

def loneBit (i : Nat) (b : Bool) : PartialBits :=
  fun j => if j = i then some b else none

theorem lone_bound (i : Nat) (b : Bool) : BoundedBits (loneBit i b) := by
  refine ⟨i+1, fun j hj => ?_⟩
  have ne : j ≠ i := Nat.ne_of_gt hj
  simp [loneBit, ne]

theorem gap_at_zero (b : Bool) :
    ¬ ∃ s, asBits s = loneBit 1 b := by
  rintro ⟨s, e⟩
  have h : s[1]? = some b := by
    change asBits s 1 = _
    rw [e]
    rfl
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  have inside : 0 < s.length := Nat.lt_trans (by decide : 0 < 1) hi
  have z : s[0]? = none := by
    change asBits s 0 = _
    rw [e]
    rfl
  rw [List.getElem?_eq_getElem inside] at z
  contradiction

/-!
### 11.7  Refinement along a prescribed branch

**Theorem 11.7.** If a branch reads a bounded partial
record, some initial segment of that same branch
refines the record. Consequently the image of the
list representation is dense among bounded records.

**Proof.** Take a bound n and use the observation of
the branch through position n from Chapter 7. It fits
the branch and has length strictly greater than n.
Consider any recorded answer at i. We have i below n,
since otherwise the bound would say that the answer
is absent. Thus i lies inside the observation. Its
entry is the branch value there, and the reading
hypothesis identifies this with the recorded bit.
Optional lookup on the observation therefore gives
exactly the required answer.

For density, complete the record with false by
Section 11.2 and use this observation. Forget the
equation with the completing branch and retain the
refinement. □

Retaining the specified branch in the first assertion
will be essential when transferring a requirement
already met by a particular branch.
-/

theorem initial_refinement {f : PartialBits} (bound : BoundedBits f)
    {x : Branch} (hx : ReadsBits x f) :
    ∃ s, Fits x s ∧ RefinesBits (asBits s) f := by
  obtain ⟨n, hn⟩ := bound
  obtain ⟨fit, long⟩ := observe_spec x n
  refine ⟨observe x n, fit, ?_⟩
  intro i b e
  have short : i < n := by
    by_contra miss
    rw [hn i (Nat.le_of_not_gt miss)] at e
    contradiction
  have hi := Nat.lt_trans short long
  exact List.getElem?_eq_some_iff.mpr ⟨hi, (fit i hi).symm.trans (hx i b e)⟩

theorem as_bits_dense {f : PartialBits} (bound : BoundedBits f) :
    ∃ s, RefinesBits (asBits s) f := by
  obtain ⟨s, _, h⟩ := initial_refinement bound (resolve_reads f false)
  exact ⟨s, h⟩

/-!
### 11.8  Two records and one branch

Two partial records are *compatible* when some bounded
record refines them both. The bound is part of the
requirement on the witness.

**Theorem 11.8.** For bounded records, compatibility is
equivalent to having a common reading. In particular
the list representation preserves and reflects
compatibility.

**Proof.** Complete a common refinement with false.
Its reading descends to both records. Conversely take
a common reading. Apply Section 11.7 twice, keeping the
same branch throughout. This gives two lists fitting
that branch, each refining its respective record. The
lists are comparable by Section 1.8. In either case,
the longer list represents a bounded record refining
the other list by Section 11.5. Compose the refinements
to obtain a common strengthening of the inputs.

For two lists translate each reading back to fitting
by Section 11.4. The cylinder test of Section 1.8 now
gives exactly the earlier compatibility relation. □
-/

def JointBits (f g : PartialBits) : Prop :=
  ∃ h, BoundedBits h ∧ RefinesBits h f ∧ RefinesBits h g

theorem joint_bits_iff {f g : PartialBits}
    (hf : BoundedBits f) (hg : BoundedBits g) :
    JointBits f g ↔ ∃ x, ReadsBits x f ∧ ReadsBits x g := by
  constructor
  · rintro ⟨h, _, a, b⟩
    have read := resolve_reads h false
    exact ⟨_, read_weaker read a, read_weaker read b⟩
  · rintro ⟨x, a, b⟩
    obtain ⟨s, hs, se⟩ := initial_refinement hf a
    obtain ⟨t, ht, te⟩ := initial_refinement hg b
    rcases comparable hs ht with h | h
    · exact ⟨_, as_bits_bounded t,
        refines_trans ((as_bits_reflect _ _).mpr h) se, te⟩
    · exact ⟨_, as_bits_bounded s,
        se, refines_trans ((as_bits_reflect _ _).mpr h) te⟩

theorem joint_initial (s t : Condition) :
    JointBits (asBits s) (asBits t) ↔ Compatible s t := by
  rw [joint_bits_iff (as_bits_bounded s) (as_bits_bounded t),
    ← cylinder_test]
  exact exists_congr fun x => and_congr (as_bits_read x s) (as_bits_read x t)

/-!
### 11.9  Merging without filling the gaps

A common initial segment may record bits that neither
input specified. We next construct a common refinement
that preserves every gap shared by the two inputs.

Say that f and g *agree on their overlap* if any bit
recorded in f and any bit recorded in g at the same
coordinate are equal. Define the merge by trying f
first. When the answer is absent use g at that
coordinate, even if it too is blank.

**Lemma 11.9.** Under agreement, the merge refines both
records.

**Proof.** A recorded answer in f is taken directly.
For a recorded answer c in g, inspect f at the same
coordinate. If it is blank the definition uses c. If it
supplies b, overlap agreement says b equals c. Thus c
is recovered also in the second case. □

The definition gives priority to f syntactically. We
will see in Section 11.11 why the priority disappears
for compatible inputs.
-/

def sameBits (f g : PartialBits) : Prop :=
  ∀ i b c, f i = some b → g i = some c → b = c

def preferLeft (f g : PartialBits) : PartialBits :=
  fun i => match f i with
    | some b => some b
    | none => g i

theorem merge_bits {f g : PartialBits} (agree : sameBits f g) :
    RefinesBits (preferLeft f g) f ∧ RefinesBits (preferLeft f g) g := by
  constructor
  · intro i b h
    simp [preferLeft, h]
  · intro i c h
    cases e : f i with
    | none => simp [preferLeft, e, h]
    | some b => simp [preferLeft, e, agree i b c e h]

/-!
### 11.10  Exercise. A local compatibility test

**Problem.** Prove that bounded records are compatible
exactly when they agree on the overlap. Use this to
separate the two singleton records giving opposite
answers at the same coordinate.

**Difficulty.** ★★★

**Conceptual hint.** A common refinement must return
a single optional answer at each coordinate.

**Strategy.** For the converse use Section 11.9 and
take the maximum of the support bounds.

**Solution.** Beyond that maximum both records are
blank. Thus their merge is blank there too, and is
bounded. Given agreement, the two refinements from
Section 11.9 now witness compatibility. Conversely any
common refinement must return both prescribed answers
at a shared coordinate. Injectivity of the optional
answer constructor identifies the bits.

Each singleton is bounded by Section 11.6. Compatibility
would give overlap agreement at the specified index
and hence equality of true with false. These are distinct
constructors, giving the required contradiction. □
-/

theorem merge_bound {f g : PartialBits}
    (hf : BoundedBits f) (hg : BoundedBits g) :
    BoundedBits (preferLeft f g) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨max m n, fun i hi => ?_⟩
  have a := hm i (le_trans (le_max_left m n) hi)
  have b := hn i (le_trans (le_max_right m n) hi)
  simp [preferLeft, a, b]

theorem joint_bit_test {f g : PartialBits}
    (hf : BoundedBits f) (hg : BoundedBits g) :
    JointBits f g ↔ sameBits f g := by
  constructor
  · rintro ⟨h, _, a, b⟩ i u v hu hv
    exact Option.some.inj ((a i u hu).symm.trans (b i v hv))
  · intro agree
    exact ⟨_, merge_bound hf hg, merge_bits agree⟩

theorem opposite_lone (i : Nat) :
    ¬ JointBits (loneBit i true) (loneBit i false) := by
  intro h
  have agree := (joint_bit_test (lone_bound _ _) (lone_bound _ _)).mp h
  have e := agree i true false (by simp [loneBit]) (by simp [loneBit])
  cases e

/-!
### 11.11  Exercise. Does priority matter?

**Problem.** Prove that every common refinement
refines the left-priority merge. Deduce symmetry of
the merge under overlap agreement.

**Difficulty.** ★★★

**Conceptual hint.** No agreement assumption is needed
for the first implication. The premise already gives
the two refinements.

**Strategy.** Trace a recorded bit back to the input
that supplied it. Then compare the two possible merges
by antisymmetry.

**Solution.** Fix a common refinement and an answer v
in the merge. If f is blank there, g records v. Use
refinement of g. If f supplies w, the merge equation
identifies w with v, so use refinement of f. This
proves the first assertion.

Now agreement in the given order implies agreement in
the reverse order by symmetry of equality. Section 11.9
makes each merge a common refinement. The result just
proved makes each refine the other, interchanging the
two input roles for one application. Antisymmetry from
Section 11.2 identifies them. □
-/

theorem merge_least (f g h : PartialBits) :
    RefinesBits h f → RefinesBits h g → RefinesBits h (preferLeft f g) := by
  intro a b i v e
  cases k : f i with
  | none =>
    simp [preferLeft, k] at e
    exact b i v e
  | some w =>
    simp [preferLeft, k] at e
    subst w
    exact a i v k

theorem merge_symmetric {f g : PartialBits} (agree : sameBits f g) :
    preferLeft f g = preferLeft g f := by
  have a := merge_bits agree
  have b := merge_bits (f := g) (g := f)
    (fun i u v hu hv => (agree i v u hv hu).symm)
  exact (refines_order _).2 _ (merge_least _ _ _ a.2 a.1)
    (merge_least _ _ _ b.2 b.1)

/-!
### 11.12  Pulling a requirement back to lists

A requirement U on records is *dense* if every bounded
record has a bounded refinement in U. A branch *hits*
U when it reads some bounded member of U. We put
the bound into both definitions so an unrelated
unbounded record cannot supply a witness.

Let the translated requirement on lists ask for some
bounded f in U refined by the record of the list.
The witnessing f remains part of the evidence even
when U ceases to hold after further refinement.

**Lemma 11.12.** Translation takes a dense requirement
on records to a dense requirement on lists.

**Proof.** Start with s. Apply density to its bounded
record and obtain a stronger g in U. Section 11.7
places a list t below g in the forcing order. The
record of t refines the record of s by composition.
Reflect this comparison by Section 11.5, so t extends
s. The same g witnesses the translated requirement
on t. □

The next step checks the effect on a single branch.
It will not require density.
-/

def BitsDense (U : PartialBits → Prop) : Prop :=
  ∀ f, BoundedBits f → ∃ g, BoundedBits g ∧ RefinesBits g f ∧ U g

def BitsHit (x : Branch) (U : PartialBits → Prop) : Prop :=
  ∃ f, BoundedBits f ∧ ReadsBits x f ∧ U f

def toStems (U : PartialBits → Prop) (s : Condition) : Prop :=
  ∃ f, BoundedBits f ∧ RefinesBits (asBits s) f ∧ U f

theorem to_stems_dense {U : PartialBits → Prop} (d : BitsDense U) :
    Dense (toStems U) := by
  intro s
  obtain ⟨g, bg, ge, visit⟩ := d _ (as_bits_bounded s)
  obtain ⟨t, tg⟩ := as_bits_dense bg
  exact ⟨t, (as_bits_reflect s t).mp (refines_trans tg ge),
    g, bg, tg, visit⟩

/-!
### 11.13  Countably many requirements revisited

**Theorem 11.13.** A branch hits the translated
requirement precisely when it hits the original one.
Consequently any bounded record can be read by a
branch meeting a given sequence of dense requirements
on records.

**Proof.** A hit on the translation supplies a fitting
list s and a bounded record f in U refined by its
record. The branch reads the record of s and hence f.
Conversely take a bounded f in U read by this branch.
Use Section 11.7 along that branch. The resulting list
fits it and witnesses the translation by means of f.

For the second assertion first refine the starting
record by a list. Translate each requirement and use
Section 11.12 to obtain density on lists. Apply
Section 2.6 from the chosen initial list. The resulting
branch reads the initial record by weakening. At each
index the first part of this theorem turns its hit on
the translation into a hit on the original requirement. □
-/

theorem to_stems_hit (x : Branch) (U : PartialBits → Prop) :
    Hits x (toStems U) ↔ BitsHit x U := by
  constructor
  · rintro ⟨s, hs, f, bf, sf, visit⟩
    exact ⟨f, bf, read_weaker ((as_bits_read _ _).mpr hs) sf, visit⟩
  · rintro ⟨f, bf, hx, visit⟩
    obtain ⟨s, hs, sf⟩ := initial_refinement bf hx
    exact ⟨s, hs, f, bf, sf, visit⟩

theorem bits_meet {U : Nat → PartialBits → Prop}
    (h : ∀ i, BitsDense (U i)) {f : PartialBits} (bf : BoundedBits f) :
    ∃ x, ReadsBits x f ∧ ∀ i, BitsHit x (U i) := by
  obtain ⟨s, sf⟩ := as_bits_dense bf
  obtain ⟨x, hx, meet⟩ := meet_countably (D := fun i => toStems (U i))
    (fun i => to_stems_dense (h i)) s
  exact ⟨x, read_weaker ((as_bits_read _ _).mpr hx) sf,
    fun i => (to_stems_hit x _).mp (meet i)⟩

/-!
### 11.14  Exercise. The wrong translation

**Problem.** Require the first coordinate to be blank
and the second to be true. Find a branch meeting this
requirement that does not hit its direct inverse image
under the list representation.

**Difficulty.** ★★★

**Conceptual hint.** A blank can be a requirement in
its own right. We have imposed no closure on U.

**Strategy.** Use the branch from Section 1.2 with
third switch off and the singleton from Section 11.6.
Check what happens to coordinate zero in a list.

**Solution.** The singleton recording true at one is
bounded, meets both requirements and is read by this
branch. At index one both values are true. Elsewhere
the singleton cannot give a recorded answer. A list
meeting the direct inverse image would have an answer
at one. Its length must exceed one, so lookup at zero
also succeeds, contradicting the required blank. □
-/

def freeZero (f : PartialBits) : Prop :=
  f 0 = none ∧ f 1 = some true

theorem direct_pull_fails :
    BitsHit (window false) freeZero ∧
      ¬ Hits (window false) (fun s => freeZero (asBits s)) := by
  constructor
  · refine ⟨loneBit 1 true, lone_bound _ _, ?_, rfl, rfl⟩
    intro i b e
    by_cases h : i = 1
    · subst i
      exact Option.some.inj (show some (window false 1) = some b from e)
    · simp [loneBit, h] at e
  · rintro ⟨s, _, h, e⟩
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp
      (show s[1]? = some true from e)
    have hz : 0 < s.length := Nat.lt_trans (by decide : 0 < 1) hi
    change s[0]? = none at h
    rw [List.getElem?_eq_getElem hz] at h
    contradiction

/-!
### 11.15  Filters on partial records

A *record filter* is a nonempty family of bounded records,
closed under weakening, such that every two members have
a common refinement in the family. We have kept the
ambient type of all optional functions. Thus the first
clause of the definition checks the support of every
member, even when no support bound accompanies the input.

**Lemma 11.15.** A record weaker than a bounded record
is bounded. Hence the weakening clause can quantify over
all functions.

**Proof.** Suppose g refines f and that g has no entries
from n onward. Fix an index at or beyond n. If f has no
entry there we have the desired result. Otherwise take
its recorded bit and apply refinement. This gives an
entry of g at the same coordinate, contrary to its
bound. Use n itself as the bound for f. □

This small point will allow us to state equality of
families on the same ambient type rather than keeping
track of how their members were certified.
-/

def RecordFilter (H : PartialBits → Prop) : Prop :=
  (∀ f, H f → BoundedBits f) ∧ (∃ f, H f) ∧
  (∀ f g, H g → RefinesBits g f → H f) ∧
  ∀ f g, H f → H g → ∃ h, H h ∧ RefinesBits h f ∧ RefinesBits h g

theorem bounded_weaker {f g : PartialBits} (bg : BoundedBits g)
    (gf : RefinesBits g f) : BoundedBits f := by
  obtain ⟨n, hn⟩ := bg
  refine ⟨n, fun i hi => ?_⟩
  cases e : f i with
  | none => rfl
  | some v =>
    have h := gf i v e
    rw [hn i hi] at h
    contradiction

/-!
### 11.16  The filter of a branch

Given a branch x, retain just the bounded records it
reads. We claim the resulting family is a record filter.

**Proof.** Boundedness is built in. The empty list gives
a bounded record read by x. For an arbitrary weakening,
use Section 11.15 to keep the bound and Section 11.1
to keep the reading.

Consider two members f and g. Their common reading gives
compatibility by Section 11.8. The local compatibility
test gives agreement on their overlap. Take the merge
of the records. It is bounded and refines both by
Section 11.10 and Section 11.9.

It remains to show that x reads the merge. Fix an answer
in it. If f is blank at that coordinate, the answer
comes from g and x gives it. If f records a bit, the
merge returns this very bit, so the reading of f applies.
The merge is therefore a member, proving directedness. □

A common refinement chosen solely by compatibility would
lack this last check against the particular branch.
-/

def recordsOf (x : Branch) (f : PartialBits) : Prop :=
  BoundedBits f ∧ ReadsBits x f

theorem records_filter (x : Branch) : RecordFilter (recordsOf x) := by
  refine ⟨fun _ h => h.1, ⟨asBits [], as_bits_bounded _,
    (as_bits_read _ _).mpr (fits_empty x)⟩, ?_, ?_⟩
  · intro f g h gf
    exact ⟨bounded_weaker h.1 gf, read_weaker h.2 gf⟩
  · intro f g hf hg
    have common := (joint_bits_iff hf.1 hg.1).mpr ⟨x, hf.2, hg.2⟩
    have agree := (joint_bit_test hf.1 hg.1).mp common
    refine ⟨_, ⟨merge_bound hf.1 hg.1, ?_⟩, merge_bits agree⟩
    intro i b e
    cases k : f i with
    | none =>
      simp [preferLeft, k] at e
      exact hg.2 i b e
    | some v =>
      simp [preferLeft, k] at e
      subst v
      exact hf.2 i b k

/-!
### 11.17  Deciding individual coordinates

A partial record *decides* i if it has an answer there.
A family is *total* if it contains a record deciding i
for each natural number i. Different indices may use
different witnesses.

**Lemma 11.17.** For any fixed i the records deciding
i form a dense requirement.

**Proof.** Starting with a bounded record, refine it
by a list s using Section 11.7. By Section 2.1 some
extension t of s forces a Boolean answer at i. The
record of t refines the original record by Section 11.5
and transitivity. The bit test of Section 1.6 converts
the forcing assertion to the required lookup. □

**Example.** Every branch gives a total family. For
coordinate i, take its observation through i. This
list fits the branch and its length exceeds i. Its
record is therefore read by the branch and has an
answer there. Boundedness holds for every list record.

The next argument reverses the perspective. Instead of
starting from the branch we start with a total filter
and ask what it forces a reading to look like.
-/

def recordsDecide (i : Nat) (f : PartialBits) : Prop :=
  ∃ b, f i = some b

theorem records_decide_dense (i : Nat) : BitsDense (recordsDecide i) := by
  intro f bf
  obtain ⟨s, sf⟩ := as_bits_dense bf
  obtain ⟨t, ext, b, answer⟩ := decisions_dense i s
  exact ⟨asBits t, as_bits_bounded _,
    refines_trans ((as_bits_reflect _ _).mpr ext) sf,
    b, (bit_test t i b).mp answer⟩

def TotalRecords (H : PartialBits → Prop) : Prop :=
  ∀ i, ∃ f, H f ∧ recordsDecide i f

theorem records_total (x : Branch) : TotalRecords (recordsOf x) := by
  intro i
  obtain ⟨h, long⟩ := observe_spec x i
  exact ⟨asBits (observe x i), ⟨as_bits_bounded _, (as_bits_read _ _).mpr h⟩,
    _, List.getElem?_eq_getElem long⟩

/-!
### 11.18  Extracting a common reading

**Proposition 11.18.** There is a branch reading every
member of a total record filter.

**Proof.** First take two filter members. Directedness
supplies a common refinement inside the filter and hence
a bounded one. Section 11.10 gives agreement at each
coordinate where both have an answer.

Now fix i. Totality supplies a member g recording b
there. If any member f records c there, apply agreement
to g and f at i to get b equal to c. Thus b agrees
with every recorded answer at i.

Use classical choice on these existence statements,
one per coordinate, to form a function x. Given a member
f and any answer at i, the specification of the choice
at i proves the required equality. This verifies the
reading condition for the same x on every member. □

The choice here is made in the ambient theory. Compare
the quite different problem of exhibiting a set inside
a domain in Section 10.102.
-/

theorem records_agree {H : PartialBits → Prop} (filter : RecordFilter H)
    {f g : PartialBits} (a : H f) (b : H g) : sameBits f g := by
  obtain ⟨h, hh, hf, hg⟩ := filter.2.2.2 f g a b
  exact (joint_bit_test (filter.1 _ a) (filter.1 _ b)).mp
    ⟨h, filter.1 _ hh, hf, hg⟩

theorem realized_coordinate {H : PartialBits → Prop}
    (filter : RecordFilter H) (total : TotalRecords H) (i : Nat) :
    ∃ b, ∀ f, H f → ∀ c, f i = some c → b = c := by
  obtain ⟨g, hg, b, e⟩ := total i
  exact ⟨b, fun _ hf c eq => records_agree filter hg hf i b c e eq⟩

theorem records_realized {H : PartialBits → Prop}
    (filter : RecordFilter H) (total : TotalRecords H) :
    ∃ x, ∀ f, H f → ReadsBits x f := by
  let a := realized_coordinate filter total
  exact ⟨fun i => Classical.choose (a i),
    fun f hf i b e => Classical.choose_spec (a i) f hf b e⟩

/-!
### 11.19  Exercise. A finite collection of answers

**Problem.** Given a total record filter and n, find
one member deciding every coordinate below n.

**Difficulty.** ★★★

**Conceptual hint.** Totality supplies answers one at
a time. Directedness combines a finite number of them.

**Strategy.** Induct on the length of the interval.
At zero an actual member is still required.

**Solution.** Take any member at zero by nonemptiness.
There are no coordinates below zero. For the successor
choose a member covering the old interval and a second
member answering at n. Take a common refinement in the
filter. An index below the successor either belongs to
the old interval or equals n. In the first case lift its
old answer through the first refinement. In the second
lift the new answer through the second refinement. □

The order of the quantifiers in the problem is essential.
The witness may depend on the bound n.
-/

theorem covers_initial {H : PartialBits → Prop}
    (filter : RecordFilter H) (total : TotalRecords H) (n : Nat) :
    ∃ f, H f ∧ ∀ i < n, recordsDecide i f := by
  induction n with
  | zero =>
    obtain ⟨f, hf⟩ := filter.2.1
    exact ⟨f, hf, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨f, hf, cover⟩ := ih
    obtain ⟨g, hg, b, e⟩ := total n
    obtain ⟨h, hh, a, c⟩ := filter.2.2.2 f g hf hg
    refine ⟨h, hh, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k | rfl
    · obtain ⟨v, hv⟩ := cover i k
      exact ⟨v, a i v hv⟩
    · exact ⟨b, c _ b e⟩

/-!
### 11.20  The reverse inclusion

**Theorem 11.20.** Suppose x reads every member of a
total record filter H. Then H consists of exactly the
bounded records read by x.

**Proof.** Test an arbitrary record f. If it belongs
to H, boundedness follows from the first filter law and
the reading is given.

Conversely suppose f is bounded by n and is read by x.
Choose g in H deciding all positions below n by
Section 11.19. We claim g refines f. Take an answer b
of f at i. The bound forces i below n, so g records
some c at i. Since x reads g, c is the value of x
there. Since x reads f, b is that same value. Thus
g actually records b. This proves refinement, and
weakening now puts f in H. □

The argument is finite even though H can be infinite.
The bound used for the last application of directedness
comes from the record we want to recover.
-/

theorem record_recovery {H : PartialBits → Prop}
    (filter : RecordFilter H) (total : TotalRecords H)
    {x : Branch} (hx : ∀ f, H f → ReadsBits x f) :
    H = recordsOf x := by
  funext f
  apply propext
  constructor
  · exact fun h => ⟨filter.1 f h, hx f h⟩
  · rintro ⟨⟨n, hn⟩, read⟩
    obtain ⟨g, hg, cover⟩ := covers_initial filter total n
    apply filter.2.2.1 f g hg
    intro i b e
    have short : i < n := by
      by_contra miss
      rw [hn i (Nat.le_of_not_gt miss)] at e
      contradiction
    obtain ⟨c, eq⟩ := cover i short
    have same := (hx g hg i c eq).symm.trans (read i b e)
    exact eq.trans (congrArg some same)

/-!
### 11.21  Exercise. Unique representation

**Problem.** Show that two branches giving the same
family of bounded records coincide. Characterize total
record filters by existence of a unique representing
branch.

**Difficulty.** ★★★★

**Conceptual hint.** Recover equality at a coordinate
by choosing a deciding record in the common family.

**Strategy.** For existence use Section 11.18 and
Section 11.20. In the converse direction discard the
uniqueness proof after extracting the representation.

**Solution.** At any i, totality for the first branch
gives a record with an answer b. By equality of the
families both branches read this record, hence both
give b at i. Function extensionality proves injectivity.
For a total filter take a common reading and recover
the filter as its family. Any other representation
gives equality of the two families and therefore of the
two branches. Conversely substitute the representing
family. It is a filter by Section 11.16 and total by
Section 11.17. □
-/

theorem records_injective : Function.Injective recordsOf := by
  intro x y e
  funext i
  obtain ⟨f, hf, b, hb⟩ := records_total x i
  have a := hf.2 i b hb
  rw [e] at hf
  exact a.trans (hf.2 i b hb).symm

theorem records_representation (H : PartialBits → Prop) :
    (RecordFilter H ∧ TotalRecords H) ↔ ∃! x, H = recordsOf x := by
  constructor
  · rintro ⟨filter, total⟩
    obtain ⟨x, hx⟩ := records_realized filter total
    have e := record_recovery filter total hx
    exact ⟨x, e, fun y hy => records_injective (hy.symm.trans e)⟩
  · rintro ⟨x, rfl, _⟩
    exact ⟨records_filter x, records_total x⟩

/-!
### 11.22  A name using only singleton records

A branch x admits the singleton record with answer b
at n precisely when x gives b there. In one direction
read the record at n. Conversely use its support bound.
At n the singleton test identifies any proposed answer
with b. At a different coordinate there can be no
answer, so the reading test is complete.

Build a name by taking one slot per natural number n.
Label it with the singleton record giving true at n
and attach the check name for its numeral. Use the
record of the empty list as the common guard. Call the
result the *Cohen name* for the set of on positions.

**Lemma 11.22.** A set z belongs to the evaluated name
in the family of x precisely when some coordinate n
has value true and its numeral equals z.

**Proof.** The empty list fits x, so its record is a
member. Apply the selection calculation of Section 7.6
to the name. The resulting label test at n is exactly
admission of the singleton just analyzed. Replace it
by the bit equation and retain the numeral equality. □
-/

theorem lone_read (x : Branch) (n : Nat) (b : Bool) :
    recordsOf x (loneBit n b) ↔ x n = b := by
  constructor
  · exact fun h => h.2 n b (by simp [loneBit])
  · intro hn
    refine ⟨lone_bound n b, ?_⟩
    intro i c e
    by_cases h : i = n
    · subst i
      simp [loneBit] at e
      exact hn.trans e
    · simp [loneBit, h] at e

noncomputable def cohenName : NameTree PartialBits :=
  namedSelection (asBits []) (fun n => loneBit n true) numeral

theorem cohen_mem (x : Branch) (z : ZFSet.{0}) :
    z ∈ value (recordsOf x) cohenName ↔
      ∃ n, x n = true ∧ numeral n = z := by
  have empty : recordsOf x (asBits []) :=
    ⟨as_bits_bounded _, (as_bits_read _ _).mpr (fits_empty x)⟩
  rw [cohenName, selection_mem empty]
  exact exists_congr fun n => and_congr (lone_read x n true) Iff.rfl

/-!
### 11.23  Exercise. Equality of the two real names

**Problem.** Compare the values of the names in
Section 11.22 and Section 7.12 on the same branch.
Recover that branch by decoding the first value.

**Difficulty.** ★★★

**Conceptual hint.** The two names use different label
types. Their values inhabit the same universe.

**Strategy.** Test an arbitrary set z for membership.
In the direction starting from the list name, recover
the numeral presentation from the selection calculation.

**Solution.** From membership in the partial record
value obtain a true bit and a numeral equal to z.
Substitute the numeral. The bit calculation of
Section 7.13 gives membership in the other value.
Conversely unpack a slot of the list name using the
empty guard. It gives an index n, a fitting list
forcing true there, and the numeral equation. Apply
the forcing assertion to the branch itself. These data
witness membership by Section 11.22. Extensionality
gives equality. Substituting it into the decoder and
using Section 7.14 recovers the branch. □
-/

theorem cohen_eq_ones (x : Branch) :
    value (recordsOf x) cohenName = value (Fits x) onesName := by
  apply ZFSet.ext
  intro z
  rw [cohen_mem]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact (bit_read x n).mpr hn
  · intro h
    rw [onesName, selection_mem (fits_empty x)] at h
    obtain ⟨⟨⟨n, s⟩, d⟩, hs, e⟩ := h
    exact ⟨n, d x hs, e⟩

theorem cohen_decode (x : Branch) :
    decodeBits (value (recordsOf x) cohenName) = x := by
  rw [cohen_eq_ones, read_back]

/-!
### 11.24  Separating two branches

A record *excludes* y if y fails to read it. For each
fixed y exclusion is dense. Indeed, refine any bounded
record by a list s and then extend s to a list t which
y fails to fit, using Section 2.7. The record of t
refines the starting record by Section 11.5 and is
bounded. Reading it would make y fit t.

**Lemma 11.24.** A branch x hits this requirement
exactly when x differs from y.

**Proof.** A hit supplies a record read by x and
excluded by y, so equality is impossible. Conversely
if the two branches differ, there must be a coordinate
i where their answers differ. Otherwise double negation
elimination at each coordinate would imply equality
by function extensionality.

Take the singleton record carrying the value of x at i.
Section 11.22 puts it in the family of x. A reading
by y would put it in the family of y as well, since
its support is bounded. Section 11.22 would then give
equality of the two bits, a contradiction. □
-/

def excludesBranch (y : Branch) (f : PartialBits) : Prop :=
  ¬ ReadsBits y f

theorem excludes_dense (y : Branch) : BitsDense (excludesBranch y) := by
  intro f bf
  obtain ⟨s, sf⟩ := as_bits_dense bf
  obtain ⟨t, ext, avoid⟩ := avoid_dense y s
  exact ⟨asBits t, as_bits_bounded _,
    refines_trans ((as_bits_reflect _ _).mpr ext) sf,
    fun r => avoid ((as_bits_read y t).mp r)⟩

theorem excludes_hit (x y : Branch) :
    BitsHit x (excludesBranch y) ↔ x ≠ y := by
  constructor
  · rintro ⟨f, _, r, bad⟩ rfl
    exact bad r
  · intro ne
    have diff : ∃ i, x i ≠ y i := by
      by_contra miss
      apply ne
      funext i
      exact Classical.byContradiction fun h => miss ⟨i, h⟩
    obtain ⟨i, d⟩ := diff
    have a := (lone_read x i (x i)).mpr rfl
    exact ⟨_, a.1, a.2, fun r =>
      d ((lone_read y i (x i)).mp ⟨a.1, r⟩).symm⟩

/-!
### 11.25  Meeting and then excluding

Suppose U is dense and we also want to exclude a fixed
branch y. A refinement used for exclusion might lose
membership in U. To remember a hit, ask for a record
g excluding y and a bounded record f in U that g
refines.

**Lemma 11.25.** This combined requirement is dense.
Any branch meeting it hits U and differs from y.

**Proof.** Start with a bounded input. By density of U
take a bounded refinement g in U. By Section 11.24 take
a further bounded refinement h excluding y. The record
h refines the starting input by transitivity. Keep g
as the earlier witness and h as the final one.

Now let a branch read a final witness. By weakening it
reads the earlier bounded witness in U. It also reads
a bounded record excluding y, so it differs from y by
Section 11.24. □

There is no closure assumption on U. The proof uses two
records and a comparison between them. The next theorem
applies this construction separately at each index.
-/

def precededBy (U : PartialBits → Prop) (y : Branch) (g : PartialBits) :
    Prop :=
  excludesBranch y g ∧ ∃ f, BoundedBits f ∧ RefinesBits g f ∧ U f

theorem preceded_dense {U : PartialBits → Prop}
    (hu : BitsDense U) (y : Branch) : BitsDense (precededBy U y) := by
  intro f bf
  obtain ⟨g, bg, gf, visit⟩ := hu f bf
  obtain ⟨h, bh, hg, away⟩ := excludes_dense y g bg
  exact ⟨h, bh, refines_trans hg gf, away, g, bg, hg, visit⟩

theorem preceded_hit {U : PartialBits → Prop} {x y : Branch}
    (h : BitsHit x (precededBy U y)) : BitsHit x U ∧ x ≠ y := by
  obtain ⟨g, bg, r, away, f, bf, gf, visit⟩ := h
  exact ⟨⟨f, bf, read_weaker r gf, visit⟩,
    (excludes_hit x y).mp ⟨g, bg, r, away⟩⟩

/-!
### 11.26  A real outside a prescribed list

**Theorem 11.26.** Given a bounded record, a sequence
of dense requirements and a sequence Z of sets, there
is a total record filter containing that record which
meets every requirement and whose Cohen name evaluates
to a set different from every entry of Z.

**Proof.** At index i combine requirement i with
exclusion of the branch obtained by decoding Z at i.
Section 11.25 gives density. Use Section 11.13 through
the starting record and take the family of the resulting
branch x. It is a total filter containing that record.
For each i, recover a hit on the original requirement
by Section 11.25. Its bounded witness read by x belongs
to the filter. If the evaluated name equalled entry i,
decoding and Section 11.23 would identify x with the
excluded branch. This contradicts the other conclusion
of Section 11.25. □

Both sequences are specified externally. Applying the
result to a model requires separate justification that
the relevant dense sets and candidate reals are covered.
-/

theorem cohen_escape {U : Nat → PartialBits → Prop}
    (dense : ∀ i, BitsDense (U i)) (Z : Nat → ZFSet.{0})
    {f : PartialBits} (bf : BoundedBits f) :
    ∃ H, RecordFilter H ∧ TotalRecords H ∧ H f ∧
      (∀ i, ∃ g, H g ∧ U i g) ∧ ∀ i, value H cohenName ≠ Z i := by
  let V := fun i => precededBy (U i) (decodeBits (Z i))
  have d : ∀ i, BitsDense (V i) := fun i => preceded_dense (dense i) _
  obtain ⟨x, hx, meet⟩ := bits_meet d bf
  refine ⟨recordsOf x, records_filter x, records_total x, ⟨bf, hx⟩, ?_, ?_⟩
  · intro i
    obtain ⟨g, bg, r, visit⟩ := (preceded_hit (meet i)).1
    exact ⟨g, ⟨bg, r⟩, visit⟩
  · intro i e
    apply (preceded_hit (meet i)).2
    rw [← e, cohen_decode]

/-!
## 12. Chain conditions

### 12.1  What does maximal mean?

A filter choosing a branch can pass through at most
one of two incompatible conditions. To organize many
possible outcomes, collect conditions with the property
that no two distinct members can share a strengthening.
Such a family is called an *antichain* in forcing.
Throughout this chapter incompatibility refers to the
absence of a common strengthening. The order need
only be a preorder.

An antichain U is *maximal* when every antichain V
containing U is already contained in U. It is
*predense everywhere* when every condition has a
common strengthening with some member of U.

**Lemma 12.1.** A predense antichain is maximal.

**Proof.** Let V be a larger antichain in the sense of
inclusion. Pick p in V. Predensity gives a compatible
a in U. By inclusion a also belongs to V. Two compatible
members of V must be equal. Hence p equals a and
belongs to U. This proves the reverse inclusion. □

The witness for predensity was allowed to be weaker or
stronger than p or incomparable with it. Only a common
strengthening was needed.
-/

def ApartFamily (U : Set P) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, Joint a b → a = b

def MaximalApart (U : Set P) : Prop :=
  ApartFamily U ∧ ∀ V, U ⊆ V → ApartFamily V → V ⊆ U

def PredenseEverywhere (U : Set P) : Prop :=
  ∀ p : P, ∃ a ∈ U, Joint p a

theorem maximal_of_predense {U : Set P}
    (anti : ApartFamily U) (pred : PredenseEverywhere U) :
    MaximalApart U := by
  refine ⟨anti, ?_⟩
  intro V sub apart p hp
  obtain ⟨a, ha, joint⟩ := pred p
  have e := apart p hp a (sub ha) joint
  rwa [e]

/-!
### 12.2  Exercise. Inserting a missed condition

**Problem.** Prove that a family is a maximal antichain
exactly when it is an antichain predense everywhere.

**Difficulty.** ★★★

**Conceptual hint.** Failure of predensity gives
a condition you can attempt to insert.

**Strategy.** Check all pairs after insertion. Then
apply maximality to the enlarged family.

**Solution.** Suppose p is incompatible with every
member of U. In the enlarged family a pair of old
members satisfies the antichain test. Two occurrences
of p are equal. A mixed pair cannot have a common
strengthening, in either order, since interchanging
the two comparisons preserves the witness.

For maximal U, failure of predensity at q would give
just this situation. The enlarged family must then
lie in U, so q belongs to U. But q is compatible with
itself by reflexivity. This contradicts the failure
at q. Section 12.1 gives the converse. □
-/

theorem insert_apart {U : Set P} (anti : ApartFamily U)
    (miss : ∀ a ∈ U, ¬ Joint p a) :
    ApartFamily (insert p U) := by
  rintro a (rfl | ha) b (rfl | hb) joint
  · rfl
  · exact False.elim (miss b hb joint)
  · obtain ⟨q, qa, qp⟩ := joint
    exact False.elim (miss a ha ⟨q, qp, qa⟩)
  · exact anti a ha b hb joint

theorem maximal_iff_predense (U : Set P) :
    MaximalApart U ↔ ApartFamily U ∧ PredenseEverywhere U := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro q
    by_contra miss
    have alone : ∀ a ∈ U, ¬ Joint q a :=
      fun a ha joint => miss ⟨a, ha, joint⟩
    have sub : U ⊆ insert q U := fun _ ha => Or.inr ha
    have hq := h.2 _ sub (insert_apart h.1 alone) (Set.mem_insert q U)
    exact miss ⟨q, hq, q, le_rfl, le_rfl⟩
  · exact fun h => maximal_of_predense h.1 h.2

/-!
### 12.3  Predensity and the downward closure

There are two convenient ways of recognizing the second
condition of Section 12.2 in earlier language. Recall
that the family of refinements of U contains each
condition below some element of U.

**Proposition 12.3.** A family is predense everywhere
exactly when its family of refinements is dense. It
is also equivalent to predensity below each base
condition in the sense of Chapter 5.

**Proof.** For a given q choose a compatible a in U
and a common strengthening r. The comparison with a
puts r in the family of refinements. The comparison
with q establishes the required progress below q.
Conversely take such an r below q. Its membership
in the family of refinements supplies a in U above r.
Use r to witness compatibility of q and a.

For the local characterization apply global predensity
at the condition currently under consideration, ignoring
the upper bound. In reverse use each q as its own base
and apply the local assertion at q by reflexivity. □
-/

theorem predense_global (U : Set P) :
    PredenseEverywhere U ↔ DenseBelow (Refinements U) := by
  constructor
  · intro h q
    obtain ⟨a, ha, r, rq, ra⟩ := h q
    exact ⟨r, ⟨a, ha, ra⟩, rq⟩
  · intro h q
    obtain ⟨r, ⟨a, ha, ra⟩, rq⟩ := h q
    exact ⟨a, ha, r, rq, ra⟩

theorem predense_local_iff (U : Set P) :
    PredenseEverywhere U ↔ ∀ q : P, PredenseAt q U :=
  ⟨fun h _ r _ => h r, fun h q => h q q le_rfl⟩

/-!
### 12.4  How a filter picks an alternative

**Theorem 12.4.** Let U be a maximal antichain. Suppose
a filter is generic for a catalogue containing the
family of refinements of U. Then exactly one member of
U is accepted by the filter.

**Proof.** Section 12.2 gives predensity. Section 12.3
turns the family of refinements into a dense request
already present in the catalogue. Relative genericity
therefore supplies a hit. By the weakening argument
of Chapter 5 this gives an accepted member a of U.

Suppose another member b of U is accepted. Filter
directedness gives an accepted common strengthening
of b and a. Forgetting its acceptance leaves a witness
of compatibility. Since U is an antichain, b equals a.
This proves uniqueness. □

Existence uses the catalogue hypothesis. Uniqueness
uses just the antichain property and directedness. To
see how an existence argument can fail, consider an
order where even a singleton is maximal.
-/

theorem maximal_hit {U : Set P} {S : Set (Set P)}
    (maxi : MaximalApart U) (inList : Refinements U ∈ S)
    (gen : RelativeGeneric A S) :
    ∃! a, a ∈ U ∧ A a := by
  have pred := ((maximal_iff_predense U).mp maxi).2
  have visit := gen.2 _ inList ((predense_global U).mp pred)
  obtain ⟨a, ha, au⟩ := (meets_refinements gen.1 U).mp visit
  refine ⟨a, ⟨au, ha⟩, ?_⟩
  rintro b ⟨bu, hb⟩
  exact maxi.1 b bu a au (filter_joint gen.1 hb ha)

/-!
### 12.5  Exercise. Missing a maximal antichain

**Problem.** In the ordinary natural number order let
the singleton of one be U. Show that U is a maximal
antichain but fails density. Find a forcing filter
which misses it.

**Difficulty.** ★★★

**Conceptual hint.** The condition zero is stronger
than every natural number. Predensity allows zero as
a joint witness.

**Strategy.** Try the upper set starting at two as
a filter. Check its least member.

**Solution.** Two elements of U both equal one. Every
q has zero as a common strengthening with one. Thus
Section 12.1 applies. Density would give local density
below one, already contradicted in Section 5.8.

Take all naturals at least two. This includes two
and is closed under weakening by transitivity. For
two accepted naturals, two itself is an accepted
common strengthening. To meet U the filter would
have to accept one, which would require two to be
at most one. □
-/

theorem one_maximal :
    MaximalApart ({1} : Set Nat) ∧ ¬ DenseBelow ({1} : Set Nat) := by
  constructor
  · apply maximal_of_predense
    · intro a ha b hb _
      have ea : a = 1 := ha
      have eb : b = 1 := hb
      exact ea.trans eb.symm
    · intro q
      exact ⟨1, rfl, 0, Nat.zero_le _, Nat.zero_le _⟩
  · exact fun h => predense_only.2 (global_local h 1)

theorem maximal_missed :
    ForcingFilter (fun n : Nat => 2 ≤ n) ∧
      ¬ Meets (fun n : Nat => 2 ≤ n) {1} := by
  constructor
  · refine ⟨⟨2, le_rfl⟩, fun _ _ h e => le_trans h e, ?_⟩
    exact fun _ _ h k => ⟨2, le_rfl, h, k⟩
  · rintro ⟨q, hq, inOne⟩
    have e : q = 1 := inOne
    rw [e] at hq
    exact Nat.not_succ_le_self 1 hq

/-!
### 12.6  Two maximal antichains in one order

Return to the nonempty sets of Boolean values ordered by
inclusion from Chapter 9. There is a condition for each
singleton and a condition for the whole space. We will
compare two families in this one order.

**Example 12.6.** Both the family of singleton points
and the family whose only member is the whole space
are maximal antichains.

**Proof.** For two compatible singleton points, take
an element of their nonempty common strengthening.
It equals each point label by inclusion, so the labels
and hence the points agree. For predensity choose an
element b of the given nonempty condition. Its singleton
is itself a common strengthening with that condition.
This proves maximality by Section 12.1.

In the second family all members equal the whole space.
Every condition strengthens the whole space by inclusion,
so we can use the condition itself for the joint
witness. Apply Section 12.1 again. □

In the second calculation the whole space is an
element of a family of conditions. Keeping those two
levels distinct prevents a misleading size comparison.
-/

theorem cells_maximal : MaximalApart (Set.range point) := by
  apply maximal_of_predense
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨r, hr, kr⟩
    obtain ⟨c, hc⟩ := r.property
    have u : c = a := hr hc
    have v : c = b := kr hc
    exact congrArg point (u.symm.trans v)
  · intro q
    obtain ⟨b, hb⟩ := q.property
    refine ⟨point b, ⟨b, rfl⟩, point b, ?_, le_rfl⟩
    intro c hc
    have e : c = b := hc
    rwa [e]

theorem whole_maximal : MaximalApart ({whole} : Set Cell) := by
  apply maximal_of_predense
  · intro a ha b hb _
    have ea : a = whole := ha
    have eb : b = whole := hb
    exact ea.trans eb.symm
  · intro q
    exact ⟨whole, rfl, q, le_rfl, Set.subset_univ _⟩

/-!
### 12.7  Exercise. Maximality and size

**Problem.** Show that mapping every singleton point
to the whole space loses information. Prove that no
injection from the first antichain of Section 12.6
to the second exists.

**Difficulty.** ★★

**Conceptual hint.** We compare families of conditions,
so the codomain of the second map has exactly one
member.

**Strategy.** Use the incompatibility of the two points
to distinguish the domain elements. Compare the values
of any proposed map by their underlying conditions.

**Solution.** If the two singleton points were equal,
reflexivity would witness their compatibility, contrary
to the two-point example in Chapter 9. Thus they also
give distinct elements of the first family. The constant
map identifies them. More generally, every map to the
singleton family sends each of the two points to a
member with underlying condition the whole space.
Subtype extensionality makes the images equal. Injectivity
would force the original points to coincide. □
-/

theorem cells_distinct : point false ≠ point true := by
  intro e
  apply point_apart
  rw [e]
  exact ⟨_, le_rfl, le_rfl⟩

theorem maximal_not_largest :
    ¬ Function.Injective (fun _ : Set.range point => whole) ∧
      ¬ ∃ e : Set.range point → ({whole} : Set Cell), Function.Injective e := by
  let a : Set.range point := ⟨point false, false, rfl⟩
  let b : Set.range point := ⟨point true, true, rfl⟩
  have ne : a ≠ b := fun h => cells_distinct (congrArg Subtype.val h)
  constructor
  · exact fun h => ne (h (show (fun _ : Set.range point => whole) a =
        (fun _ : Set.range point => whole) b from rfl))
  · rintro ⟨e, inj⟩
    apply ne
    apply inj
    apply Subtype.ext
    have f : (e a).val = whole := (e a).property
    have g : (e b).val = whole := (e b).property
    exact f.trans g.symm

/-!
### 12.8  Chains of antichains

A dense family of conditions may list many redundant
possibilities. We want to retain an incompatible
selection while leaving every condition compatible
with some selected member.

For a fixed family U take as *candidates* the antichains
contained in U. Order candidates by inclusion. Here a
*chain* is a collection of candidates such that every
two are comparable by inclusion. Conditions inside one
candidate and candidates inside one chain are therefore
subject to quite different tests.

**Lemma 12.8.** The union of any chain of candidates
is an upper bound which is itself a candidate.

**Proof.** Each element of the union lies in some
candidate and hence in U. Given compatible a and b
in the union, obtain candidates V and W containing
them respectively. If V lies in W, both elements lie
in W and are equal. Otherwise W lies in V and the
same conclusion follows there. Thus the union is an
antichain. Every member of a candidate in the chain
belongs to the union with that candidate as witness.
This proves the upper bound. The proof also accepts
the empty chain. □
-/

def Candidates (U : Set P) : Set (Set P) :=
  {V | V ⊆ U ∧ ApartFamily V}

theorem chain_candidate {U : Set P} {c : Set (Set P)}
    (sub : c ⊆ Candidates U) (chain : IsChain (· ⊆ ·) c) :
    ⋃₀ c ∈ Candidates U ∧ ∀ V ∈ c, V ⊆ ⋃₀ c := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨V, hv, pv⟩ := Set.mem_sUnion.mp hp
    exact (sub hv).1 pv
  · intro a ha b hb joint
    obtain ⟨V, hv, av⟩ := Set.mem_sUnion.mp ha
    obtain ⟨W, hw, bw⟩ := Set.mem_sUnion.mp hb
    rcases chain.total hv hw with vw | wv
    · exact (sub hw).2 a (vw av) b bw joint
    · exact (sub hv).2 a av b (wv bw) joint
  · intro V hv p hp
    exact Set.mem_sUnion.mpr ⟨V, hv, hp⟩

/-!
### 12.9  Extending a prescribed selection

**Theorem 12.9.** If the antichain V lies in U there
is an antichain W between them such that each member
of U is compatible with a member of W.

**Proof.** We use the inclusion form of Zorn's lemma.
For a family of sets with an upper bound in the family
for each nonempty chain, any specified member lies in
a maximal one. Apply this to the candidates of
Section 12.8, starting at V. The union calculation
supplies the required bound. Obtain W containing V
which is an antichain in U and is maximal among such
candidates.

Suppose some p in U misses W in the sense that it is
incompatible with every member of W. Insert p as in
Section 12.2. The enlarged family remains in U and is
still an antichain. By maximality it is contained in W.
Then p belongs to W and is compatible with itself,
contrary to the choice of p. □

This use of Zorn's lemma takes place in the ambient
theory. It makes no claim that W belongs to a separately
specified domain of sets.
-/

theorem extend_inside {U V : Set P} (sub : V ⊆ U) (apart : ApartFamily V) :
    ∃ W, V ⊆ W ∧ W ⊆ U ∧ ApartFamily W ∧
      ∀ p ∈ U, ∃ a ∈ W, Joint p a := by
  have bound : ∀ c ⊆ Candidates U, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ B ∈ Candidates U, ∀ D ∈ c, D ⊆ B :=
    fun c h t _ => ⟨⋃₀ c, chain_candidate h t⟩
  obtain ⟨W, vw, h, maximal⟩ :=
    zorn_subset_nonempty (Candidates U) bound V ⟨sub, apart⟩
  refine ⟨W, vw, h.1, h.2, ?_⟩
  intro p hp
  by_contra miss
  have alone : ∀ a ∈ W, ¬ Joint p a :=
    fun a ha j => miss ⟨a, ha, j⟩
  have ok : insert p W ∈ Candidates U := by
    refine ⟨?_, insert_apart h.2 alone⟩
    rintro a (rfl | ha)
    · exact hp
    · exact h.1 ha
  have le : W ⊆ insert p W := fun _ ha => Or.inr ha
  exact miss ⟨p, maximal ok le (Set.mem_insert p W), p, le_rfl, le_rfl⟩

/-!
### 12.10  Exercise. Thinning a dense family

**Problem.** Suppose U is dense and V is an antichain
in U. Extend V to an antichain inside U which is
maximal in the whole order. Deduce the result when
no initial selection is given.

**Difficulty.** ★★★

**Conceptual hint.** Maximality inside U is only an
intermediate step. Reach U from an arbitrary condition.

**Strategy.** Use Section 12.9. Record the two
comparisons when passing from compatibility with a
refinement to compatibility with the starting point.

**Solution.** Take W as in Section 12.9. Starting at
p choose q in U below p by density. Take a in W
and r below both q and a. By transitivity r is also
below p. Thus W is predense everywhere, and since
it is an antichain Section 12.1 makes it maximal.
For the unseeded assertion start at the empty family.
Its antichain test cannot have a first input, and the
family is contained in U. Discard its inclusion in W
from the conclusion. □
-/

theorem maximal_in_dense {U V : Set P} (dense : DenseBelow U)
    (sub : V ⊆ U) (apart : ApartFamily V) :
    ∃ W, V ⊆ W ∧ W ⊆ U ∧ MaximalApart W := by
  obtain ⟨W, vw, wu, anti, reach⟩ := extend_inside sub apart
  refine ⟨W, vw, wu, maximal_of_predense anti ?_⟩
  intro p
  obtain ⟨q, hq, qp⟩ := dense p
  obtain ⟨a, ha, r, rq, ra⟩ := reach q hq
  exact ⟨a, ha, r, le_trans rq qp, ra⟩

theorem thin_dense {U : Set P} (dense : DenseBelow U) :
    ∃ W, W ⊆ U ∧ MaximalApart W := by
  have vac : ApartFamily (∅ : Set P) :=
    fun _ h => False.elim h
  obtain ⟨W, _, sub, maxW⟩ := maximal_in_dense dense (Set.empty_subset U) vac
  exact ⟨W, sub, maxW⟩

/-!
### 12.11  Localizing the construction

Suppose U supplies refinements only for conditions
below a fixed p. We want each selected alternative to
strengthen p as well as belong to U.

**Lemma 12.11.** If U is dense below p, it contains
an antichain W whose members are below p and which is
predense at p.

**Proof.** Restrict U to those members below p and
apply Section 12.9 to the restricted family starting
at the empty antichain. The two inclusions we need
for members of W are the two parts of belonging to
the restricted family.

Now take q below p. Local density gives r in U below q.
Transitivity gives r below p, so r belongs to the
restricted family. By the choice of W some a in W has
a common strengthening t with r. Since t is below r
and r is below q, we have t below q. Its other
comparison with a is unchanged. This witnesses
predensity at p. □

No assertion about a condition incompatible with p
was needed.
-/

theorem thin_local {U : Set P} (d : LocalDense p U) :
    ∃ W, W ⊆ U ∧ (∀ a ∈ W, a ≤ p) ∧ ApartFamily W ∧ PredenseAt p W := by
  let V := {q ∈ U | q ≤ p}
  have vac : ApartFamily (∅ : Set P) :=
    fun _ h => False.elim h
  obtain ⟨W, _, sub, anti, reach⟩ := extend_inside (Set.empty_subset V) vac
  refine ⟨W, fun _ h => (sub h).1, fun _ h => (sub h).2, anti, ?_⟩
  intro q qp
  obtain ⟨r, hr, rq⟩ := d q qp
  obtain ⟨a, ha, t, tr, ta⟩ := reach r ⟨hr, le_trans rq qp⟩
  exact ⟨a, ha, t, le_trans tr rq, ta⟩

/-!
### 12.12  Exercise. One alternative below a base

**Problem.** Suppose U is an antichain predense at p.
A relatively generic filter accepts p and its catalogue
includes the escape request for p and the refinements
of U. Show that exactly one member of U is accepted.

**Difficulty.** ★★★★

**Conceptual hint.** Acceptance of p rules out the
incompatible alternative in the escape request.

**Strategy.** Convert local predensity to local density
of the refinements. Apply the escape test of Chapter 5
and then use weakening.

**Solution.** By the predensity test the refinements
are dense below p. The escape test makes the listed
request dense globally. Relative genericity supplies
a hit. Since p is accepted, directedness excludes
escape by incompatibility. Thus the filter meets the
refinements, and by weakening it meets U. For any two
accepted members of U the filter gives a common
strengthening. The antichain test identifies them,
proving uniqueness. □
-/

theorem local_unique_hit {U : Set P} {S : Set (Set P)}
    (anti : ApartFamily U) (pred : PredenseAt p U)
    (gen : RelativeGeneric A S) (hp : A p)
    (listed : EscapeSet p (Refinements U) ∈ S) :
    ∃! a, a ∈ U ∧ A a := by
  have d := (predense_test p U).mp pred
  have visit := gen.2 _ listed ((escape_test p (Refinements U)).mpr d)
  have meet := (no_escape gen.1 hp _).mp visit
  obtain ⟨a, ha, au⟩ := (meets_refinements gen.1 U).mp meet
  refine ⟨a, ⟨au, ha⟩, ?_⟩
  rintro b ⟨bu, hb⟩
  exact anti _ bu _ au (filter_joint gen.1 hb ha)

/-!
### 12.13  The countable chain condition

Recall that a type is *countable* if there exists an
injection from it into the natural numbers. A set is
viewed here as the type of its elements. This convention
includes finite sets and requires no default element.
We use Mathlib's Countable class.

An order has the *countable chain condition*, often
abbreviated ccc, when every forcing antichain is
countable. Despite the historical name, the definition
quantifies over mutually incompatible alternatives.

**Example.** A countable order has the ccc. The map
from an element of an antichain to its underlying
condition is injective by subtype extensionality.
An injection into a countable type makes the source
countable by composition with a numbering.

**Corollary 12.13.** In an order with the ccc each
dense family contains a countable maximal antichain.

**Proof.** Thin the family by Section 12.10. Apply
the ccc to the antichain part of the resulting
maximality statement. Keep both its inclusion in the
original dense family and its maximality. □
-/

def HasCCC (P : Type) [Preorder P] : Prop :=
  ∀ U : Set P, ApartFamily U → Countable U

theorem ccc_countable [Countable P] : HasCCC P := by
  intro U _
  exact (show Function.Injective (fun a : U => (a : P)) from
    fun _ _ h => Subtype.ext h).countable

theorem ccc_thin (ccc : HasCCC P) {U : Set P} (d : DenseBelow U) :
    ∃ W, W ⊆ U ∧ MaximalApart W ∧ Countable W := by
  obtain ⟨W, sub, maxi⟩ := thin_dense d
  exact ⟨W, sub, maxi, ccc W maxi.1⟩

/-!
### 12.14  A countable dense range suffices

The countability of the entire order is more information
than the preceding argument needs. Suppose we have a
list of conditions indexed by a countable type, with
some listed condition below each given one. Repeated
entries are allowed.

**Theorem 12.14.** An order with such a dense range
has the ccc.

**Proof.** Fix an antichain U. For every member u of
U choose an index whose listed condition lies below u.
This gives a function from the type of members of U
to the index type. The associated comparison is the
specification of the chosen index.

Suppose two members receive equal indices. Replacing
one index by the other puts the same listed condition
below both members. They are compatible. The antichain
property gives equality of their underlying conditions.
Subtype extensionality identifies the members of U.
We have constructed the required injection into a
countable type. □

This is a use of external choice. The injection need
not be computable from a presentation of U.
-/

theorem ccc_dense_range [Countable I]
    (j : I → P) (dense : ∀ p, ∃ i, j i ≤ p) : HasCCC P := by
  intro U anti
  let tag (u : U) := Classical.choose (dense u.val)
  have spec (u : U) : j (tag u) ≤ u.val := Classical.choose_spec (dense u.val)
  have inj : Function.Injective tag := by
    intro u v e
    apply Subtype.ext
    have le := spec u
    rw [e] at le
    exact anti _ u.property _ v.property ⟨_, le, spec v⟩
  exact inj.countable

/-!
### 12.15  Transporting compatibility

Consider a dense map j as in Section 5.9. It preserves
and reflects the comparison of two source conditions,
and every target condition has a member of its range
below it.

**Lemma 12.15.** Two images are compatible exactly
when the original conditions are compatible. The image
of an antichain is an antichain.

**Proof.** For a common strengthening p of the images,
choose q with image below p. By transitivity its image
strengthens both images. Reflect these two comparisons
to obtain a source witness. In the reverse direction
apply j to the source witness and preserve both
comparisons.

Now take compatible members of the image of an
antichain. Choose source representatives belonging to
the antichain. By the first part they are compatible,
so they coincide. Applying j to this equality proves
equality of the image members. □

Reflection needed the density clause because the
original target witness need not have been an image.
-/

theorem map_joint_iff {j : Q → P} (d : DenseMap j) (a b : Q) :
    Joint (j a) (j b) ↔ Joint a b := by
  constructor
  · rintro ⟨p, pa, pb⟩
    obtain ⟨q, qp⟩ := d.2 p
    exact ⟨q, (d.1 _ _).mp (le_trans qp pa),
      (d.1 _ _).mp (le_trans qp pb)⟩
  · rintro ⟨q, qa, qb⟩
    exact ⟨j q, (d.1 _ _).mpr qa, (d.1 _ _).mpr qb⟩

theorem map_apart {j : Q → P} (d : DenseMap j)
    {U : Set Q} (anti : ApartFamily U) : ApartFamily (j '' U) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ joint
  exact congrArg j (anti a ha b hb ((map_joint_iff d a b).mp joint))

/-!
### 12.16  Exercise. Countability back to the source

**Problem.** Suppose j is a dense map from Q to P and
P has the ccc. Prove that Q has the ccc without adding
an injectivity hypothesis on j.

**Difficulty.** ★★★★

**Conceptual hint.** It suffices to prove injectivity
on one antichain at a time.

**Strategy.** Give the codomain of the restricted map
as the type of members of the image. Test equality of
two images by compatibility.

**Solution.** Take an antichain U in Q. Its image is
an antichain by Section 12.15 and hence is countable
in P. Send each member of U to its image with the
original member as evidence of image membership.
Equality in the new codomain gives equality of the
underlying images. They are therefore compatible by
reflexivity. Reflect compatibility by Section 12.15.
The source antichain gives equality, lifted to the
subtype by extensionality. This is the desired injection
into a countable type. □
-/

theorem ccc_source {j : Q → P} (d : DenseMap j) (ccc : HasCCC P) :
    HasCCC Q := by
  intro U anti
  have count := ccc _ (map_apart d anti)
  let send : U → (j '' U) := fun a => ⟨j a, a, a.property, rfl⟩
  have inj : Function.Injective send := by
    intro a b e
    have eq : j a = j b := congrArg Subtype.val e
    apply Subtype.ext
    apply anti _ a.property _ b.property
    apply (map_joint_iff d _ _).mp
    rw [eq]
    exact ⟨_, le_rfl, le_rfl⟩
  exact inj.countable

/-!
### 12.17  Countability forward to the target

**Theorem 12.17.** Suppose j is a dense map from Q to
P and Q has the ccc. Then P has the ccc.

**Proof.** For each member u of a target antichain U
choose a source condition whose image is below u.
Suppose the choices for a and b are compatible.
By Section 12.15 their images are compatible. A common
strengthening remains below a and b by the two choice
comparisons. Thus a and b coincide in U.

The range of the choices is an antichain. Indeed, take
representatives for two compatible choices. By the
preceding implication the representatives coincide, so
the choices are equal. Apply the ccc in Q to this range.

Finally map U into the range by the chosen function.
Equal choices are compatible by reflexivity. Our first
implication identifies the inputs, so the map is
injective. This proves countability of U. □
-/

theorem ccc_target {j : Q → P} (d : DenseMap j) (ccc : HasCCC Q) :
    HasCCC P := by
  intro U anti
  let pick (u : U) := Classical.choose (d.2 u.val)
  have spec (u : U) : j (pick u) ≤ u.val := Classical.choose_spec (d.2 u.val)
  have recover (a b : U) (joint : Joint (pick a) (pick b)) : a = b := by
    obtain ⟨r, ra, rb⟩ := (map_joint_iff d _ _).mpr joint
    exact Subtype.ext (anti _ a.property _ b.property
      ⟨r, le_trans ra (spec a), le_trans rb (spec b)⟩)
  have apart : ApartFamily (Set.range pick) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ joint
    exact congrArg pick (recover a b joint)
  have count := ccc _ apart
  let send : U → Set.range pick := fun a => ⟨pick a, a, rfl⟩
  have inj : Function.Injective send := by
    intro a b e
    apply recover
    rw [show pick a = pick b from congrArg Subtype.val e]
    exact ⟨_, le_rfl, le_rfl⟩
  exact inj.countable

/-!
### 12.18  Exercise. Countable alternatives for Cohen forcing

**Problem.** Summarize the two directions of transfer
for a dense map. Apply the underlying idea directly to
a family of bounded partial records whose distinct
members are incompatible.

**Difficulty.** ★★★★

**Conceptual hint.** The type of all optional functions
in Chapter 11 contains unbounded records. Use the
given bound for each member of the family.

**Strategy.** Choose refining lists from Section 11.7.
A shared list gives a joint witness in the sense of
Section 11.8.

**Solution.** Section 12.17 takes the ccc to the
target, and Section 12.16 brings it back. For the
record family choose, for each member, a list whose
record refines it. If two lists chosen this way agree,
the corresponding list record is bounded and refines
both inputs. They coincide by incompatibility of
distinct members. Thus the family injects into lists
of Boolean values, a countable type, proving the
claim. □
-/

theorem ccc_change {j : Q → P} (d : DenseMap j) :
    HasCCC Q ↔ HasCCC P := ⟨ccc_target d, ccc_source d⟩

theorem joint_separated {U : Set PartialBits}
    (bounded : ∀ f ∈ U, BoundedBits f)
    (anti : ∀ f ∈ U, ∀ g ∈ U, JointBits f g → f = g) : Countable U := by
  let pick (u : U) := Classical.choose (as_bits_dense (bounded _ u.property))
  have spec (u : U) : RefinesBits (asBits (pick u)) u.val :=
    Classical.choose_spec (as_bits_dense (bounded _ u.property))
  have inj : Function.Injective pick := by
    intro a b eq
    apply Subtype.ext
    have h := spec a
    rw [eq] at h
    exact anti _ a.property _ b.property
      ⟨_, as_bits_bounded (pick b), h, spec b⟩
  exact inj.countable

/-!
### 12.19  An order with too many alternatives

Take all nonempty sets of branches, ordered by inclusion.
For each branch x there is a singleton condition with x
as its distinguished element. This repeats the idea
of Section 12.6 with a different set of points.

**Lemma 12.19.** The singleton conditions form an
antichain. The type of branches is uncountable.

**Proof.** If the singletons of x and y have a common
strengthening, take a branch b from it. Both inclusions
hold, so b equals x and b equals y. Hence x equals y
and their singleton conditions agree.

For the second assertion suppose branches were countable.
This type is inhabited, for example by the branch
constantly false. The enumeration theorem for inhabited
countable types would give a surjection from the naturals
onto the branches. Section 2.8 excludes exactly this
surjection. □

We still need to relate the size of the type of branches
to the size of the antichain. An image description
alone would not justify equality of sizes.
-/

abbrev BranchCell := {s : Set Branch // s.Nonempty}

def branchPoint (x : Branch) : BranchCell := ⟨{x}, x, rfl⟩

theorem branch_points : ApartFamily (Set.range branchPoint) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ⟨r, rx, ry⟩
  obtain ⟨b, hb⟩ := r.property
  have e : b = x := rx hb
  have f : b = y := ry hb
  exact congrArg branchPoint (e.symm.trans f)

theorem branches_not_countable : ¬ Countable Branch := by
  intro h
  obtain ⟨s, onto⟩ := exists_surjective_nat Branch
  exact no_enumeration s onto

/-!
### 12.20  Exercise. No countable dense list

**Problem.** Show that the order of Section 12.19
fails the ccc and deduce that there is no sequence of
conditions dense in it.

**Difficulty.** ★★★

**Conceptual hint.** A singleton retains its generating
point, even after it is placed in the range of the
singleton map.

**Strategy.** Convert a hypothetical ccc into
countability of the family of singletons. Build an
injection into that family and use Section 12.14.

**Solution.** Under the ccc, Section 12.19 makes the
range of the singleton map countable. Send each branch
to its singleton viewed as a member of this range.
Equal images have equal underlying conditions. The
first branch belongs to its own singleton and hence
to the second singleton, forcing equality of the
branches. This injection contradicts uncountability
from Section 12.19. A dense sequence would give the
ccc by Section 12.14 with natural indices and hence
the same contradiction. □
-/

theorem branch_cells_fail_ccc : ¬ HasCCC BranchCell := by
  intro h
  have count := h _ branch_points
  let send : Branch → Set.range branchPoint := fun x => ⟨_, x, rfl⟩
  have inj : Function.Injective send := by
    intro x y e
    have eq : branchPoint x = branchPoint y := congrArg Subtype.val e
    have mem : x ∈ (branchPoint x).val := rfl
    rw [eq] at mem
    exact mem
  exact branches_not_countable inj.countable

theorem no_dense_list (s : Nat → BranchCell) :
    ¬ ∀ p, ∃ i, s i ≤ p :=
  fun dense => branch_cells_fail_ccc (ccc_dense_range s dense)

/-!
### 12.21  Counting possible answers

Suppose a condition can offer a label. All we require
of this relation is *consistency*: labels offered by
compatible conditions must coincide. An *offered* label
is one that some condition offers. There is no density
assumption on conditions offering labels.

**Lemma 12.21.** Under the ccc the set of offered
labels is countable.

**Proof.** Choose one offering condition per offered
label. If two chosen conditions are compatible,
consistency identifies the two labels. This makes the
range of the choices an antichain. Indeed, compatible
members arise from equal labels, so the choices agree.
The ccc counts this range.

Map each label into that range by its choice. If two
choices agree, they are compatible by reflexivity.
The first observation identifies the labels. Hence the
map is injective and its source is countable. □

The label type may live in a larger universe than the
conditions. The proof only counts the labels actually
offered.
-/

def ConsistentLabels (D : P → Y → Prop) : Prop :=
  ∀ p q x y, D p x → D q y → Joint p q → x = y

def Offers (D : P → Y → Prop) : Set Y :=
  {x | ∃ p, D p x}

theorem count_offers (ccc : HasCCC P) {D : P → Y → Prop}
    (ok : ConsistentLabels D) : Countable (Offers D) := by
  let pick (x : Offers D) := Classical.choose (show ∃ p, D p x.val from x.property)
  have spec (x : Offers D) : D (pick x) x.val :=
    Classical.choose_spec (show ∃ p, D p x.val from x.property)
  have recover (x y : Offers D) (h : Joint (pick x) (pick y)) : x = y :=
    Subtype.ext (ok _ _ _ _ (spec x) (spec y) h)
  have apart : ApartFamily (Set.range pick) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact congrArg pick (recover x y h)
  have small := ccc _ apart
  let send : Offers D → Set.range pick := fun x => ⟨_, x, rfl⟩
  have inj : Function.Injective send := by
    intro x y e
    apply recover
    rw [show pick x = pick y from congrArg Subtype.val e]
    exact ⟨_, le_rfl, le_rfl⟩
  exact inj.countable

/-!
### 12.22  Exercise. Start with the conditions instead

**Problem.** Obtain a countable antichain of offering
conditions with a label function whose range is exactly
the set of offered labels. Use consistency and the ccc.

**Difficulty.** ★★★★

**Conceptual hint.** Work inside the family of
conditions making some offer. It may fail density.

**Strategy.** Use Section 12.9 with the empty seed.
Choose labels only after thinning. Compare a given
offer with a compatible retained one.

**Solution.** Thin the offering family to an antichain
W compatible with every member of that family. The ccc
counts W. For each of its members choose a label it
offers. Every value of this function is offered by its
input. Conversely, for a given offer at p take a
compatible member of W. Consistency equates its chosen
label with the given one. This proves range equality,
including the case of no offers. □
-/

theorem thin_offers (ccc : HasCCC P) {D : P → Y → Prop}
    (ok : ConsistentLabels D) :
    ∃ W : Set P, ApartFamily W ∧ Countable W ∧
      ∃ read : W → Y, (∀ a, D a.val (read a)) ∧ Set.range read = Offers D := by
  let U := {p | ∃ x, D p x}
  have vac : ApartFamily (∅ : Set P) := fun _ h => False.elim h
  obtain ⟨W, _, sub, apart, cover⟩ := extend_inside (Set.empty_subset U) vac
  have gives (a : W) : ∃ x, D a.val x := sub a.property
  let read (a : W) := Classical.choose (gives a)
  have spec (a : W) : D a.val (read a) := Classical.choose_spec (gives a)
  refine ⟨W, apart, ccc _ apart, read, spec, ?_⟩
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, spec a⟩
  · rintro ⟨p, hp⟩
    obtain ⟨a, ha, joint⟩ := cover p ⟨x, hp⟩
    exact ⟨⟨a, ha⟩, (ok p a x _ hp (spec ⟨a, ha⟩) joint).symm⟩

/-!
### 12.23  When a name is decided as a check value

Fix a greatest condition b and a name t in a family T
closed under children. Assume that through every
condition there is a filter generic for the atomic
tests of T. Say that q offers z if the check name
for z with guard b belongs to T and q forces t equal
to that check name.

**Proposition 12.23.** These labels are consistent.

**Proof.** Given offers of x and y at compatible
conditions p and q, choose a common strengthening r.
Choose an atomic generic filter through r. Weakening
puts p and q in it. The greatest condition b belongs
to it as well.

By atomic truth the value of t equals that of the
check name for x, and also that of the check name for
y. The admission clauses ensure that both comparisons
fall within the scope of the truth theorem. Evaluate
the check names using acceptance of b. The two
equalities with the same value of t give x equal to y.
□
-/

def checkDecision (T : Set (NameTree P)) (b : P) (t : NameTree P)
    (q : P) (z : ZFSet.{0}) : Prop :=
  checkName b z ∈ T ∧ ForcedEq q t (checkName b z)

theorem check_labels {b : P} (top : ∀ q, q ≤ b)
    (closed : ClosedNames T) (enough : EnoughFilters T) (ht : t ∈ T) :
    ConsistentLabels (checkDecision T b t) := by
  rintro p q x y ⟨hx, fx⟩ ⟨hy, fy⟩ ⟨r, rp, rq⟩
  obtain ⟨B, gen, hr⟩ := enough r
  have hp := gen.1.2.1 p r hr rp
  have hq := gen.1.2.1 q r hr rq
  have hb := greatest_active gen.1 top
  have ex := (atomic_truth closed gen ht hx).2.mp ⟨p, hp, fx⟩
  have ey := (atomic_truth closed gen ht hy).2.mp ⟨q, hq, fy⟩
  rw [check_eval hb] at ex ey
  exact ex.symm.trans ey

/-!
### 12.24  Exercise. Which values are being counted?

**Problem.** Under the hypotheses of Section 12.23,
characterize the offered labels exactly using values
of t in atomic generic filters. Track the admission
condition in both directions.

**Difficulty.** ★★★

**Conceptual hint.** Equality to a proposed check
value involves both the check name and the given name.

**Strategy.** Use existence of filters for the direction
starting at a condition and the truth lemma in reverse
for the direction starting at a filter.

**Solution.** A label z offered at p has its check
name admitted. Choose an atomic generic filter through
p. Atomic truth and the active greatest guard show
that the value of t is z. Conversely suppose the check
name is admitted and t takes value z at such a filter.
The check name also takes value z. The reverse direction
of atomic truth gives an accepted condition forcing
equality. With admission this supplies an offer, even
after forgetting acceptance. □
-/

theorem offered_iff_value {b : P} (top : ∀ q, q ≤ b)
    (closed : ClosedNames T) (enough : EnoughFilters T) (ht : t ∈ T)
    (z : ZFSet.{0}) :
    z ∈ Offers (checkDecision T b t) ↔
      checkName b z ∈ T ∧
        ∃ B, RelativeGeneric B (AtomicTests T) ∧ value B t = z := by
  constructor
  · rintro ⟨p, hz, eq⟩
    obtain ⟨B, gen, hp⟩ := enough p
    have e := (atomic_truth closed gen ht hz).2.mp ⟨p, hp, eq⟩
    exact ⟨hz, B, gen, e.trans (check_eval (greatest_active gen.1 top) z)⟩
  · rintro ⟨hz, B, gen, e⟩
    have c := check_eval (greatest_active gen.1 top) z
    obtain ⟨p, _, eq⟩ := (atomic_truth closed gen ht hz).2.mpr (e.trans c.symm)
    exact ⟨p, hz, eq⟩

/-!
### 12.25  Countably many admitted check values

Call z a *candidate value* of t when the check name
for z is admitted and some filter generic for the
atomic tests of T gives t the value z. This definition
mentions no particular deciding condition.

**Theorem 12.25.** Suppose b is greatest, T contains
t and is closed under children, and the order has the
ccc. Assume the supply of atomic generic filters through
each condition. Then the candidate values of t form
a countable set.

**Proof.** Test an arbitrary z for membership in the
set of offers of Section 12.23 and in the candidate
set. Section 12.24 identifies the two tests. By
extensionality the sets agree. Substitute the offer
description. The consistency theorem of Section 12.23
and the abstract counting lemma of Section 12.21 give
the result. □

It matters that the check name for the candidate is
present. Section 11.26 was concerned with a new real.
The present theorem gives no reason for the check name
of such a real to lie in the originally specified
family.
-/

def CandidateValues (T : Set (NameTree P)) (b : P) (t : NameTree P) :
    Set ZFSet.{0} :=
  {z | checkName b z ∈ T ∧
    ∃ B, RelativeGeneric B (AtomicTests T) ∧ value B t = z}

theorem count_candidates {b : P} (top : ∀ q, q ≤ b) (ccc : HasCCC P)
    (closed : ClosedNames T) (enough : EnoughFilters T) (ht : t ∈ T) :
    Countable (CandidateValues T b t) := by
  have eq : Offers (checkDecision T b t) = CandidateValues T b t := by
    ext z
    exact offered_iff_value top closed enough ht z
  rw [← eq]
  exact count_offers ccc (check_labels top closed enough ht)

/-!
### 12.26  Encoding a countable family of countable types

Suppose the type C at index i is countable for every
natural number i. We consider pairs consisting of i
and a member of its associated type. The type of the
second entry depends on the first.

**Lemma 12.26.** This dependent sum is countable.

**Proof.** For each i take the existence of an injection
from its type into the natural numbers. Use classical
choice to select such a code at every index. Encode
the pair by the natural number pairing function applied
to i and to the chosen code of its second component.

Suppose two resulting numbers are equal. The pairing
function test gives equality of the indices and equality
of the two component codes. Substitute the index equality
first. The two components now belong to the same type
and use the same injection. Cancel it to obtain equality
of the components and hence of the pairs. The resulting
injection proves countability. □

The dependency explains the order of the final two
cancellations. For separate indices the component types
might not even agree.
-/

theorem count_dependent_pairs (C : Nat → Type uF)
    (small : ∀ i, Countable (C i)) : Countable (Σ i, C i) := by
  have maps (i : Nat) : ∃ f : C i → Nat, Function.Injective f := by
    have h := small i
    exact Countable.exists_injective_nat (C i)
  let code (i : Nat) := Classical.choose (maps i)
  have one (i : Nat) : Function.Injective (code i) :=
    Classical.choose_spec (maps i)
  let send (d : Σ i, C i) := Nat.pair d.1 (code d.1 d.2)
  have inj : Function.Injective send := by
    rintro ⟨i, a⟩ ⟨j, b⟩ eq
    change Nat.pair i (code i a) = Nat.pair j (code j b) at eq
    obtain ⟨rfl, e⟩ := Nat.pair_eq_pair.mp eq
    rw [one i e]
  exact inj.countable

/-!
### 12.27  Exercise. Forgetting the index

**Problem.** Keep the assumptions of Section 12.25 and
replace t by a sequence s of admitted names. Show that
all their candidate values together form a countable
set.

**Difficulty.** ★★★

**Conceptual hint.** A set can be a candidate for more
than one index. It is harmless for a counting map to
list a value several times.

**Strategy.** Apply Section 12.26 to the candidate types
and map each pair to the underlying set.

**Solution.** For each i, Section 12.25 counts the
candidate values of the name at i. By Section 12.26 the
pairs of an index and a candidate at that index form
a countable type. Forget the index and retain the value.
It belongs to the combined set because the discarded
index is a witness. This map is surjective. A member of
the combined set comes with some index and candidate
membership, and these give a preimage. Surjectivity
from the countable type proves the assertion. □
-/

def AllCandidates (T : Set (NameTree P)) (b : P)
    (s : Nat → NameTree P) : Set ZFSet.{0} :=
  {z | ∃ i, z ∈ CandidateValues T b (s i)}

theorem count_all_candidates {b : P} (top : ∀ q, q ≤ b) (ccc : HasCCC P)
    (closed : ClosedNames T) (enough : EnoughFilters T)
    {s : Nat → NameTree P} (hs : OnDomain T s) :
    Countable (AllCandidates T b s) := by
  let C := fun i => ↥(CandidateValues T b (s i))
  have small : ∀ i, Countable (C i) :=
    fun i => count_candidates top ccc closed enough (hs i)
  have pairs := count_dependent_pairs C small
  let send : (Σ i, C i) → AllCandidates T b s :=
    fun d => ⟨d.2.val, d.1, d.2.property⟩
  have onto : Function.Surjective send := by
    rintro ⟨z, i, hz⟩
    exact ⟨⟨i, z, hz⟩, rfl⟩
  exact onto.countable

/-!
### 12.28  One cover before the filter is chosen

**Corollary 12.28.** Suppose b is greatest, T is closed
under children, the order has the ccc and the atomic
generic filters for T reach every condition. Given a
sequence s of admitted names, there exists a single
countable set C with the following property.

For every filter generic for the atomic tests and every
index i, the value of the name at i belongs to C
whenever the check name of that value is admitted.

**Proof.** Choose for C the combined candidate set
of Section 12.27. Its countability has already been
proved. Fix a filter and an index for which the stated
admission holds. Use that very index in the union of
candidate sets. To witness realizability use the
given filter, its genericity and the reflexive equation
for the value. This supplies all clauses of candidate
membership. □

The order of the quantifiers matters. The set C
comes before the filter and the coordinate. Its
definition already ranges over the relevant filters.
No claim of membership of C in a ground model has
been made.
-/

theorem candidate_cover {b : P} (top : ∀ q, q ≤ b) (ccc : HasCCC P)
    (closed : ClosedNames T) (enough : EnoughFilters T)
    {s : Nat → NameTree P} (hs : OnDomain T s) :
    ∃ C : Set ZFSet.{0}, Countable C ∧
      ∀ B, RelativeGeneric B (AtomicTests T) → ∀ i,
        checkName b (value B (s i)) ∈ T → value B (s i) ∈ C := by
  refine ⟨AllCandidates T b s, count_all_candidates top ccc closed enough hs, ?_⟩
  exact fun B gen i admitted => ⟨i, admitted, B, gen, rfl⟩

/-!
### 12.29  Exercise. A point missed in every filter

**Problem.** Under the hypotheses of Section 12.28
let Z be externally uncountable with all its check
names admitted. Find a single z in Z missed by every
entry of s in every relevant filter.

**Difficulty.** ★★★★

**Conceptual hint.** Choose z before introducing the
filter. Compare Z with the uniform cover.

**Strategy.** If no point lies outside C, inject Z into
C by the identity on underlying sets.

**Solution.** Take C from Section 12.28. If there is no
point in Z outside C, classical logic gives inclusion.
An element of Z can then be viewed in C. Equal images
have equal underlying sets, so this is injective.
Countability of C contradicts uncountability of Z.
Take z in the difference. If any entry in any relevant
filter equalled z, substitute this equality. Its check
name is admitted by hypothesis on Z. The cover would
put z in C, a contradiction. □
-/

theorem no_cover_of_uncountable {b : P} (top : ∀ q, q ≤ b) (ccc : HasCCC P)
    (closed : ClosedNames T) (enough : EnoughFilters T)
    {s : Nat → NameTree P} (hs : OnDomain T s)
    {Z : Set ZFSet.{0}} (large : ¬ Countable Z)
    (admitZ : ∀ z ∈ Z, checkName b z ∈ T) :
    ∃ z ∈ Z, ∀ B, RelativeGeneric B (AtomicTests T) →
      ∀ i, value B (s i) ≠ z := by
  obtain ⟨C, small, cover⟩ := candidate_cover top ccc closed enough hs
  have outside : ∃ z ∈ Z, z ∉ C := by
    by_contra miss
    have sub : Z ⊆ C := fun z hz => Classical.byContradiction
      (fun h => miss ⟨z, hz, h⟩)
    let incl : Z → C := fun z => ⟨z.val, sub z.property⟩
    have inj : Function.Injective incl :=
      fun _ _ e => Subtype.ext (congrArg (fun w : C => w.val) e)
    exact large inj.countable
  obtain ⟨z, hz, bad⟩ := outside
  refine ⟨z, hz, ?_⟩
  rintro B gen i rfl
  exact bad (cover B gen i (admitZ _ hz))

/-!
### 12.30  A uniform obstruction to cofinality

For a relation R on Z call a subset cofinal if every
z in Z is related by R to some member of the subset.
Assume each countable subset misses some z in this
test. We use this negative formulation directly.

**Theorem 12.30.** Keep the hypotheses of Section 12.28
and suppose all check names of elements of Z are admitted.
Then a single z in Z fails to be related to any value
in Z of any coordinate in any relevant filter.

**Proof.** Intersect the cover C with Z. Projection
to C is injective since it preserves the underlying
set, so this intersection is countable. It is a subset
of Z. Choose z by the assumed failure of cofinality.
Every evaluated entry in Z has its check name admitted.
Section 12.28 puts it in C as well. Hence the chosen z
fails the relation test against that entry. □

Both the sequence of names and the size assumption
are external. A proof for arbitrary internally named
sequences would also have to produce the coordinates
and carry out the counting argument inside the model.
-/

def NoSmallCofinal (Z : Set ZFSet.{0})
    (R : ZFSet.{0} → ZFSet.{0} → Prop) : Prop :=
  ∀ C : Set ZFSet.{0}, Countable C → C ⊆ Z →
    ∃ z ∈ Z, ∀ c ∈ C, ¬ R z c

theorem uniform_cofinal_gap {b : P} (top : ∀ q, q ≤ b) (ccc : HasCCC P)
    (closed : ClosedNames T) (enough : EnoughFilters T)
    {s : Nat → NameTree P} (hs : OnDomain T s)
    {Z : Set ZFSet.{0}} {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (large : NoSmallCofinal Z R)
    (admitZ : ∀ z ∈ Z, checkName b z ∈ T) :
    ∃ z ∈ Z, ∀ B, RelativeGeneric B (AtomicTests T) →
      ∀ i, value B (s i) ∈ Z → ¬ R z (value B (s i)) := by
  obtain ⟨C, small, cover⟩ := candidate_cover top ccc closed enough hs
  let incl : ↥(C ∩ Z) → C := fun a => ⟨a.val, a.property.1⟩
  have inj : Function.Injective incl :=
    fun _ _ e => Subtype.ext (congrArg (fun w : C => w.val) e)
  obtain ⟨z, hz, gap⟩ := large (C ∩ Z) inj.countable (fun _ h => h.2)
  exact ⟨z, hz, fun B gen i h =>
    gap _ ⟨cover B gen i (admitZ _ h), h⟩⟩

/-!
## 13. Closed forcing

### 13.1  Can all the decisions fit into one condition?

A filter can visit a different condition at each stage.
Sometimes the argument needs a single condition below all
of them. Think of one condition deciding the first bit of
a name, a stronger one deciding the next bit, and so on.
If a lower bound exists, can it speak for the entire sequence?

A sequence c in a preorder P is *descending* when each term
strengthens its predecessor. Repetitions are allowed. We call
P *countably closed* if every such sequence has a lower
bound in P. We ask for a bound, with no universal property
among the bounds. A set U of conditions is *open* in the
forcing sense if every strengthening of a member stays in U.

**Lemma 13.1.** If c descends and i is at most j, then
the term at j strengthens the term at i.

**Proof.** Induct on the evidence for the comparison.
Equality gives reflexivity. For a successor step, the
new term strengthens its predecessor by descent, and the
predecessor strengthens the term at i by induction.
Transitivity joins the two comparisons. □

We will use the filter convention from Section 3.10,
the atomic truth lemma in Section 8.31 and the antichain
argument from Chapter 12. Remember that smaller is stronger.
-/

def Falling (c : Nat → P) : Prop := ∀ n, c (n+1) ≤ c n

def OmegaClosed (P : Type) [Preorder P] : Prop :=
  ∀ c : Nat → P, Falling c → ∃ q, ∀ n, q ≤ c n

def Downward (U : Set P) : Prop :=
  ∀ p ∈ U, ∀ q, q ≤ p → q ∈ U

theorem falling_later {c : Nat → P} (d : Falling c) {i j : Nat}
    (h : i ≤ j) : c j ≤ c i := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans (d k) ih

/-!
### 13.2  Two orders on a familiar set

**Example 13.2.** A least condition supplies a lower bound
for every descending sequence. The same condition works
regardless of which terms appear. In particular zero works
for the natural numbers in their ordinary order.

Reverse that order. The sequence starting with zero and
continuing through the successive natural numbers now
descends. A proposed lower bound q would have to be at
least every term in the ordinary order. Take the term
whose index is the successor of q. We obtain the impossible
inequality that the successor of q is at most q. Thus
countable closure fails.

In Lean the map into the dual order and the map back
keep the underlying number. Their types tell the elaborator
which comparison to use. In the last line the bound is
instantiated at a particular index before it is read as
an inequality in the ordinary order.
-/

theorem bottom_closed (b : P) (least : ∀ p, b ≤ p) : OmegaClosed P :=
  fun _ _ => ⟨b, fun _ => least _⟩

theorem nat_order_contrast :
    OmegaClosed Nat ∧ ¬ OmegaClosed (OrderDual Nat) := by
  refine ⟨bottom_closed 0 Nat.zero_le, ?_⟩
  intro closed
  let c := fun n : Nat => OrderDual.toDual n
  have fall : Falling c := fun n => Nat.le_succ n
  obtain ⟨q, hq⟩ := closed c fall
  exact Nat.not_succ_le_self (OrderDual.ofDual q)
    (hq (OrderDual.ofDual q + 1))

/-!
### 13.3  Exercise. A sequence of shrinking tails

**Problem.** In the reverse order of Section 13.2 let
the nth request consist of the numbers at least n in the
usual order. Show that each request is open and dense.
Determine the intersection.

**Difficulty.** ★★

**Conceptual hint.** Larger numbers give stronger
conditions. A fixed request only puts a lower limit on size.

**Strategy.** To respond above two numerical thresholds,
take their maximum. To defeat a proposed common point,
choose the threshold after seeing the point.

**Solution.** If p is at least n and q strengthens p,
then q is at least p and hence at least n. For density,
the maximum of n and p belongs to the nth tail and
strengthens p. Finally, p misses the tail starting at
its successor. This excludes every point from the
intersection. □
-/

def tailRequest (n : Nat) : Set (OrderDual Nat) :=
  {p | n ≤ OrderDual.ofDual p}

theorem tail_properties (n : Nat) :
    Downward (tailRequest n) ∧ DenseBelow (tailRequest n) := by
  constructor
  · intro p hp q hq
    exact Nat.le_trans hp hq
  · intro p
    exact ⟨OrderDual.toDual (max n (OrderDual.ofDual p)),
      Nat.le_max_left n _, Nat.le_max_right n (OrderDual.ofDual p)⟩

theorem tail_empty : ¬ ∃ p, ∀ n, p ∈ tailRequest n := by
  rintro ⟨p, h⟩
  exact Nat.not_succ_le_self (OrderDual.ofDual p)
    (h (OrderDual.ofDual p + 1))

/-!
### 13.4  Two distinct obstructions

**Example 13.4.** By Section 3.10, starting at zero we
obtain a filter meeting every tail from Section 13.3.
No member meets all of them at once, since their
intersection is empty.

Can closure alone fix the problem? Give the two Boolean
values the preorder obtained by sending both to zero and
comparing the images. Every point lies below every point.
Thus false is a least element and the order is countably
closed. Each singleton is dense, since its member refines
any starting point. A point common to both singletons
would be equal to false and to true, a contradiction.

The first example has open requests. The second keeps
closure and drops the open-set hypothesis. We work with
preorders, so different points can refine one another.
-/

theorem filter_without_common :
    ∃ B, ForcingFilter B ∧ (∀ n, Meets B (tailRequest n)) ∧
      ¬ ∃ q, B q ∧ ∀ n, q ∈ tailRequest n := by
  obtain ⟨B, filter, _, hits⟩ :=
    rasiowa_sikorski (OrderDual.toDual 0) tailRequest
      (fun n => (tail_properties n).2)
  exact ⟨B, filter, hits, fun ⟨q, _, h⟩ => tail_empty ⟨q, h⟩⟩

theorem plateau :
    let _ : Preorder Bool := Preorder.lift (fun _ : Bool => (0 : Nat))
    OmegaClosed Bool ∧ (∀ b : Bool, DenseBelow {b}) ∧
      ¬ ∃ p : Bool, ∀ b : Bool, p ∈ ({b} : Set Bool) := by
  let ord : Preorder Bool := Preorder.lift (fun _ : Bool => (0 : Nat))
  change @OmegaClosed Bool ord ∧ _
  refine ⟨bottom_closed false (fun _ => Nat.le_refl 0),
    fun b _ => ⟨b, rfl, Nat.le_refl 0⟩, ?_⟩
  rintro ⟨p, h⟩
  have e : p = false := h false
  have f : p = true := h true
  exact Bool.false_ne_true (e.symm.trans f)

/-!
### 13.5  Constructing the responses

Fix a starting point p and a sequence of dense sets U.
We want to make the lower-bound hypothesis useful. To do
so we must arrange the responses in the right order.

**Construction 13.5.** Put p at stage zero. Given a term
at stage n, apply density of the nth request there and
choose a witness as the term at the next stage. The
choice depends on the entire current condition through
the density proof. We use classical choice, so this is
an existence construction.

**Verification.** Unfold the successor clause once.
The specification of the chosen witness is a conjunction.
Its first component places the next term in the nth
request. Its second says that the next term strengthens
the present one. This proves descent while preserving
a record of exactly when each request was met. □

The offset matters. The starting condition was given to
us before we considered even the first request.
-/

noncomputable def descendTo {U : Nat → Set P}
    (dense : ∀ n, DenseBelow (U n)) (p : P) : Nat → P
  | 0 => p
  | n+1 => Classical.choose (dense n (descendTo dense p n))

theorem descend_step {U : Nat → Set P}
    (dense : ∀ n, DenseBelow (U n)) (p : P) (n : Nat) :
    descendTo dense p (n+1) ∈ U n ∧
      descendTo dense p (n+1) ≤ descendTo dense p n := by
  rw [descendTo]
  exact Classical.choose_spec (dense n _)

/-!
### 13.6  The dense intersection theorem

**Theorem 13.6.** In a countably closed preorder, below
any p there is a simultaneous refinement of members of
all the prescribed dense sets. If each set is open,
their intersection is dense.

**Proof.** Run Section 13.5 from p. Its step inequality
allows us to take a lower bound q. The comparison at
zero puts q below p. For request n use the term at
stage n plus one. It is a member of that request above
q. Thus q belongs to the set of refinements defined in
Section 5.6 for every request.

If the requests are open, fix n and unpack the witness
just obtained. Openness propagates membership from
that witness down to q. The same q now belongs to every
request. Since we began at an arbitrary p, this proves
density of the intersection. □
-/

theorem meet_below (closed : OmegaClosed P) {U : Nat → Set P}
    (dense : ∀ n, DenseBelow (U n)) (p : P) :
    ∃ q, q ≤ p ∧ ∀ n, q ∈ Refinements (U n) := by
  have fall : Falling (descendTo dense p) :=
    fun n => (descend_step dense p n).2
  obtain ⟨q, hq⟩ := closed _ fall
  have qp := hq 0
  rw [descendTo] at qp
  exact ⟨q, qp, fun n =>
    ⟨_, (descend_step dense p n).1, hq (n+1)⟩⟩

theorem meet_open (closed : OmegaClosed P) {U : Nat → Set P}
    (dense : ∀ n, DenseBelow (U n)) (down : ∀ n, Downward (U n)) :
    DenseBelow {q | ∀ n, q ∈ U n} := by
  intro p
  obtain ⟨q, qp, h⟩ := meet_below closed dense p
  refine ⟨q, ?_, qp⟩
  intro n
  obtain ⟨r, hr, qr⟩ := h n
  exact down n r hr q qr

/-!
### 13.7  A filter generated by one condition

For a condition a, call the set of all conditions weaker
than or equal to a the *principal filter generated by a*.

**Proposition 13.7.** It is a forcing filter. In a
countably closed preorder one can choose its generator
below any given p so that the filter meets a prescribed
sequence of dense sets. The requests may be arbitrary
dense sets.

**Proof.** Reflexivity puts a in the set. Transitivity
gives closure under weakening. For any two members the
generator itself is a common strengthening in the set.

Now take a to be the bound in the first assertion of
Section 13.6. The comparison with p puts p in our
filter. For each request, unpack the refinement
witness. It is a member of the request and is weaker
than or equal to a, hence belongs to the filter. □

Notice how the witness may vary with the request even
though the generator stays fixed.
-/

def fixedAbove (a : P) (r : P) : Prop := a ≤ r

theorem principal_filter (a : P) : ForcingFilter (fixedAbove a) := by
  refine ⟨⟨a, le_rfl⟩, ?_, ?_⟩
  · exact fun _ _ h e => le_trans h e
  · exact fun _ _ h k => ⟨a, le_rfl, h, k⟩

theorem principal_schedule (closed : OmegaClosed P)
    {U : Nat → Set P} (d : ∀ i, DenseBelow (U i)) (p : P) :
    ∃ a, ForcingFilter (fixedAbove a) ∧ fixedAbove a p ∧
      ∀ i, Meets (fixedAbove a) (U i) := by
  obtain ⟨a, ap, cover⟩ := meet_below closed d p
  refine ⟨a, principal_filter a, ap, ?_⟩
  intro i
  obtain ⟨q, hq, aq⟩ := cover i
  exact ⟨q, aq, hq⟩

/-!
### 13.8  Exercise. Where the chain condition falls short

**Problem.** Prove that the reversed natural numbers
satisfy the countable chain condition but no principal
filter can meet every tail. Compare Section 13.4.

**Difficulty.** ★★★

**Conceptual hint.** A countable order already puts
a bound on the sizes of antichains.

**Strategy.** If a filter has a generator, move the
test from each witness to that generator using openness.

**Solution.** Countability of the underlying type
survives reversal. Apply the countable-order result of
Section 12.13. Suppose a generator a works. For each
n we get a point q of the nth tail above a in the
forcing order. Since this tail is open, a belongs to
it as well. This puts a in the empty intersection
from Section 13.3. The filter supplied in Section 13.4
therefore cannot be principal. □

A size restriction on incompatible families and a
bound for a descending sequence answer different questions.
-/

theorem principal_impossible :
    ¬ ∃ a, ∀ n, Meets (fixedAbove a) (tailRequest n) := by
  rintro ⟨a, h⟩
  apply tail_empty
  refine ⟨a, fun n => ?_⟩
  obtain ⟨q, aq, hq⟩ := h n
  exact (tail_properties n).1 q hq a aq

theorem reverse_ccc : HasCCC (OrderDual Nat) := by
  let : Countable (OrderDual Nat) := inferInstanceAs (Countable Nat)
  exact ccc_countable

/-!
### 13.9  Exercise. A whole sequence of yes or no answers

**Problem.** A test on conditions is *stable* if a
positive answer persists under strengthening. In a
countably closed preorder prove that conditions deciding
every test in a given sequence of stable tests are dense.
Use refutation in the sense of Section 9.6.

**Difficulty.** ★★★

**Conceptual hint.** Distinguish an answer of no from
the absence of a positive answer at the current stage.

**Strategy.** Section 9.8 gives density for each decision.
Show openness separately for the two possible outcomes.

**Solution.** Suppose q strengthens p. A positive test at
p remains positive at q by stability. If p refutes the
test, every r below q lies below p by transitivity.
Consequently such an r fails the test, so q refutes it.
The decision sets are open. Apply Section 13.6 to their
sequence to obtain a common decision below any base. □
-/

def StableTest (F : P → Prop) : Prop :=
  ∀ p q, F p → q ≤ p → F q

theorem decision_down {F : P → Prop} (stable : StableTest F) :
    Downward (decideTest F) := by
  rintro p (pos | neg) q qp
  · exact Or.inl (stable p q pos qp)
  · exact Or.inr (fun r rq => neg r (le_trans rq qp))

theorem simultaneous (closed : OmegaClosed P)
    {F : Nat → P → Prop} (stable : ∀ i, StableTest (F i)) :
    DenseBelow {q | ∀ i, F i q ∨ Refutes q (F i)} :=
  meet_open closed (U := fun i => decideTest (F i))
    (fun _ => decide_dense _) (fun i => decision_down (stable i))

/-!
### 13.10  The digits of a name

In Section 7.14 the decoder asked which finite ordinals
belong to a set. We can pose the corresponding questions
about a name t before choosing a filter.

Fix a condition b. At position n take the test that q
forces the check name of the nth finite ordinal, guarded
by b, to belong to t. Say that q *settles* t at b when
it decides every one of these membership tests. The
word concerns just the indicated digits. We are not
asking for equality of the whole name with a check name.

**Proposition 13.10.** In a countably closed preorder
the conditions settling t at b form a dense set.

**Proof.** Each test is stable by persistence of forced
membership. Apply Section 13.9 to the resulting sequence.
The simultaneous decision set is exactly the set in
the statement. □

So far b could be arbitrary. To turn the check names
into their intended values we will take b greatest.
-/

def bitQuery (b : P) (t : NameTree P) (n : Nat) (q : P) : Prop :=
  ForcedMem q (checkName b (numeral n)) t

def Settled (b : P) (t : NameTree P) : Set P :=
  {q | ∀ i, bitQuery b t i q ∨ Refutes q (bitQuery b t i)}

theorem settle_dense (closed : OmegaClosed P) (b : P) (t : NameTree P) :
    DenseBelow (Settled b t) :=
  simultaneous closed (F := bitQuery b t)
    (fun _ _ _ h e => mem_persistent h e)

/-!
### 13.11  Reading one answer in a filter

Let b be greatest. Take a collection T closed under
children, containing t and the check name for position
i. Let A be generic for the atomic tests of T and
accept q.

**Lemma 13.11.** If the test at i holds at q, ordinal
i belongs to the value of t. If q refutes the test,
the ordinal is absent.

**Proof.** The filter accepts b by weakening. Thus the
check name evaluates to the ordinal. In the positive
case q is the forcing witness needed by Section 8.31.

In the negative case suppose the ordinal belongs to
the value. Replace it by the equal check value. The
reverse implication in Section 8.31 supplies an accepted
r forcing the membership. Take a joint strengthening
of q and r by directedness. Membership persists from r
to this point, contradicting refutation at q. □
-/

theorem bit_positive {b q : P} (top : ∀ p, p ≤ b)
    (closed : ClosedNames T) (gen : RelativeGeneric A (AtomicTests T))
    (ht : t ∈ T) {i : Nat} (tag : checkName b (numeral i) ∈ T)
    (hq : A q) (yes : bitQuery b t i q) :
    numeral i ∈ value A t := by
  have mem := (atomic_truth closed gen tag ht).1.mp ⟨q, hq, yes⟩
  rwa [check_eval (greatest_active gen.1 top)] at mem

theorem bit_negative {b q : P} (top : ∀ p, p ≤ b)
    (closed : ClosedNames T) (gen : RelativeGeneric A (AtomicTests T))
    (ht : t ∈ T) {i : Nat} (tag : checkName b (numeral i) ∈ T)
    (hq : A q) (no : Refutes q (bitQuery b t i)) :
    numeral i ∉ value A t := by
  intro mem
  rw [← check_eval (greatest_active gen.1 top) (numeral i)] at mem
  obtain ⟨r, hr, yes⟩ := (atomic_truth closed gen tag ht).1.mpr mem
  obtain ⟨s, sq, sr⟩ := filter_joint gen.1 hq hr
  exact no s sq (mem_persistent yes sr)

/-!
### 13.12  Exercise. Reading an entire sequence

**Problem.** Assume the hypotheses of Section 13.11
for every i with the same b, t, T, A and q. If q
settles t, identify the decoded sequence with the bits
obtained by testing forced membership at q.

**Difficulty.** ★★★★

**Conceptual hint.** No recursion over names is needed
after the atomic truth lemma.

**Strategy.** Use function extensionality, then split
the decision at just one coordinate.

**Solution.** Define the answer at each i by the
classical Boolean decision of its positive test at q.
For a positive test the ordinal belongs to the value,
by Section 13.11, so both Booleans are true. For a
refutation it is absent. Also q itself fails the test,
by reflexivity in the refutation. Both Booleans are
false. The coordinate equalities give the result. □
-/

noncomputable def answerBits (b : P) (t : NameTree P) (q : P) :
    Branch := by
  classical
  exact fun n => decide (bitQuery b t n q)

theorem read_settled {b q : P} (top : ∀ p, p ≤ b)
    (closed : ClosedNames T) (gen : RelativeGeneric A (AtomicTests T))
    (ht : t ∈ T) (tags : ∀ i, checkName b (numeral i) ∈ T)
    (hq : A q) (all : q ∈ Settled b t) :
    decodeBits (value A t) = answerBits b t q := by
  funext i
  rcases all i with yes | no
  · have mem := bit_positive top closed gen ht (tags i) hq yes
    simp [decodeBits, answerBits, mem, yes]
  · have miss := bit_negative top closed gen ht (tags i) hq no
    have deny := no q le_rfl
    simp [decodeBits, answerBits, miss, deny]

/-!
### 13.13  One sequence before any filter is chosen

**Theorem 13.13.** Let b be greatest in a countably
closed preorder. Suppose T is closed under children
and contains t and the check names of all finite
ordinals guarded by b. Below every p there is a q and
a single sequence x such that every filter generic
for the atomic tests of T and accepting q decodes the
value of t as x.

**Proof.** Choose q settling t below p by Section 13.10.
Define x from the tests at q as in Section 13.12.
This choice uses no filter. Now take any eligible
filter that accepts q and apply Section 13.12. Its
reading equals the previously fixed x. □

Read the order of the quantifiers. The admissible
filters may vary after q and x have been fixed. This
conditional conclusion alone supplies neither a filter
through q nor a proof that x is an element of some
specified ground model. Both questions concern existence
outside the implication just proved.
-/

theorem uniform_bits_below {b : P} (top : ∀ p, p ≤ b)
    (fall : OmegaClosed P) (closed : ClosedNames T)
    (ht : t ∈ T) (tags : ∀ i, checkName b (numeral i) ∈ T)
    (p : P) :
    ∃ q, q ≤ p ∧ ∃ x : Branch, ∀ B,
      RelativeGeneric B (AtomicTests T) → B q →
        decodeBits (value B t) = x := by
  obtain ⟨q, all, qp⟩ := settle_dense fall b t p
  exact ⟨q, qp, answerBits b t q,
    fun _ gen hq => read_settled top closed gen ht tags hq all⟩

/-!
### 13.14  Exercise. The filter has already been chosen

**Problem.** Keep the assumptions on the order, b, T
and t from Section 13.13. Suppose A is generic for a
collection containing the atomic tests of T and the
set of conditions settling t. Find a q in A whose
answers equal the decoded sequence.

**Difficulty.** ★★★

**Conceptual hint.** Finding an extension of a member
of A gives no reason for A to accept that extension.

**Strategy.** Use the extra catalogue entry to find a
witness in the filter. Then restrict the catalogue.

**Solution.** The settling set is dense by Section 13.10.
Genericity supplies an accepted q in that set. Restrict
genericity to the atomic tests by Section 4.1.
Section 13.12 now applies to the actual q in A and
identifies the reading with the answers at q. □

In the rest of the chapter we add a chain condition.
The resulting structure will allow one choice of q
to work for all the names in T.
-/

theorem listed_decisions {b : P} (top : ∀ p, p ≤ b)
    (fall : OmegaClosed P) (closed : ClosedNames T)
    (ht : t ∈ T) (tags : ∀ i, checkName b (numeral i) ∈ T)
    {S : Set (Set P)} (sub : AtomicTests T ⊆ S)
    (entry : Settled b t ∈ S) (gen : RelativeGeneric A S) :
    ∃ q, A q ∧ decodeBits (value A t) = answerBits b t q := by
  obtain ⟨q, hq, all⟩ := gen.2 _ entry (settle_dense fall b t)
  have basic := shrink_family gen sub
  exact ⟨q, hq, read_settled top closed basic ht tags hq all⟩

/-!
### 13.15  An atom decides every membership test

Call a condition a a *forcing atom* if any two conditions
below a have a joint strengthening. This definition
allows still stronger conditions below the atom.

**Lemma 13.15.** Every strengthening of an atom is an
atom. If a strengthening q of an atom forces membership,
the atom itself forces that membership. Consequently an
atom settles every name at any guard.

**Proof.** Two extensions of q extend a by transitivity,
so they are compatible. For the second claim take any
r below a. Combine r with q and use persistence to force
membership at the common extension. Membership holds
densely below a. Section 8.10 brings it back to a.

At each digit either the positive test holds at a or it
fails there. In the latter case no extension can pass it,
by the second claim. This is precisely refutation. □
-/

def IsForcingAtom (a : P) : Prop :=
  ∀ q, q ≤ a → ∀ r, r ≤ a → Joint q r

theorem atom_below {a q : P} (atom : IsForcingAtom a) (qa : q ≤ a) :
    IsForcingAtom q :=
  fun _ h _ k => atom _ (le_trans h qa) _ (le_trans k qa)

theorem atom_mem {a q : P} (atom : IsForcingAtom a) (qa : q ≤ a)
    (h : ForcedMem q s t) : ForcedMem a s t := by
  apply (mem_dense_iff a s t).mp
  intro r ra
  obtain ⟨u, uq, ur⟩ := atom q qa r ra
  exact ⟨u, mem_persistent h uq, ur⟩

theorem atom_settles {a : P} (atom : IsForcingAtom a) (b : P)
    (t : NameTree P) : a ∈ Settled b t := by
  intro i
  by_cases h : bitQuery b t i a
  · exact Or.inl h
  · exact Or.inr (fun q qa yes => h (atom_mem atom qa yes))

/-!
### 13.16  The absence of atoms produces a fork

Fix p. The *cone below p* consists of conditions
strengthening p, including p itself. A splitting rule
assigns to each point of this cone two incompatible
strengthenings in the cone, one for each Boolean value.

**Lemma 13.16.** If the cone contains no atoms,
each point has such a pair.

**Proof.** At a in the cone, failure to find incompatible
extensions would make every pair of extensions compatible
by classical contradiction. Then a would be an atom.
Choose an incompatible pair and attach to each member
its comparison with p by transitivity through a. Use
false for the first member and true for the second.
Checking each input gives the required comparisons. □
-/

abbrev ConeBelow (p : P) := {q : P // q ≤ p}

def SplitFrom (p : P) (next : ConeBelow p → Bool → ConeBelow p) : Prop :=
  (∀ a b, (next a b).val ≤ a.val) ∧
  ∀ a, ¬ Joint (next a false).val (next a true).val

theorem fork_exists (p : P) (noneBelow : ∀ q, q ≤ p → ¬ IsForcingAtom q)
    (a : ConeBelow p) :
    ∃ f : Bool → ConeBelow p, (∀ b, (f b).val ≤ a.val) ∧
      ¬ Joint (f false).val (f true).val := by
  have split : ∃ q, q ≤ a.val ∧ ∃ r, r ≤ a.val ∧ ¬ Joint q r := by
    by_contra miss
    apply noneBelow a.val a.property
    intro q h r k
    exact Classical.byContradiction fun bad => miss ⟨q, h, r, k, bad⟩
  obtain ⟨q, h, r, k, bad⟩ := split
  let f : Bool → ConeBelow p
    | false => ⟨q, le_trans h a.property⟩
    | true => ⟨r, le_trans k a.property⟩
  refine ⟨f, ?_, bad⟩
  intro b
  cases b
  · exact h
  · exact k

/-!
### 13.17  Following the successive bits

**Construction 13.17.** Suppose there is no atom below p.
For each point of its cone choose a pair from Section 13.16.
The two clauses in the specification of the choice give
a splitting rule. We choose it once and use it for all
binary sequences.

For a sequence x begin at p. At stage n, take the child
of the current node indexed by the bit at n. The state
at depth n is therefore the state *before* using bit n.
Keeping this convention prevents a shift in the recovery
argument below.

**Lemma.** Each resulting path descends.

**Proof.** Unfold the state at the successor stage.
The first clause of the splitting rule says that the
selected child strengthens the previous state. This is
the required comparison at stage n. □

The choice of the splitting rule and the later choice of
bounds play different roles. Neither defines the input
sequence. We must allow every possible input.
-/

theorem split_exists (p : P) (noneBelow : ∀ q, q ≤ p → ¬ IsForcingAtom q) :
    ∃ next, SplitFrom p next := by
  let pair := fork_exists p noneBelow
  exact ⟨fun a => Classical.choose (pair a),
    fun a => (Classical.choose_spec (pair a)).1,
    fun a => (Classical.choose_spec (pair a)).2⟩

def splitPath (next : ConeBelow p → Bool → ConeBelow p)
    (x : Branch) : Nat → ConeBelow p
  | 0 => ⟨p, le_rfl⟩
  | n+1 => next (splitPath next x n) (x n)

theorem path_falls {next : ConeBelow p → Bool → ConeBelow p}
    (fork : SplitFrom p next) (x : Branch) :
    Falling (fun n => (splitPath next x n).val) := by
  intro n
  exact fork.1 (splitPath next x n) (x n)

/-!
### 13.18  Exercise. Recover one bit

**Problem.** At the same node choose two children,
possibly with repetition. Suppose that they are compatible.
Prove that the two input bits are equal.

**Difficulty.** ★★

**Conceptual hint.** Only the two mixed cases use
the incompatibility requirement.

**Strategy.** Consider both bits in turn. Keep track
of the order in which the joint witness lists its
two comparisons.

**Solution.** If both are false, or both are true,
reflexivity proves equality. If the first is false and
the second is true, the joint witness violates the
second clause of the splitting rule at this node.
In the remaining case we have a point below the true
child and the false child, in that order. Keep the
point and interchange the two comparisons. This
contradicts the very same clause. □

The hypothesis about the parent node will come from an
induction. A splitting rule separates siblings at one
node. It gives no direct comparison of children chosen
from two arbitrary nodes.
-/

theorem fork_recovers {next : ConeBelow p → Bool → ConeBelow p}
    (fork : SplitFrom p next) (a : ConeBelow p) (b c : Bool)
    (h : Joint (next a b).val (next a c).val) : b = c := by
  cases b <;> cases c
  · rfl
  · exact False.elim (fork.2 a h)
  · obtain ⟨r, u, v⟩ := h
    exact False.elim (fork.2 a ⟨r, v, u⟩)
  · rfl

/-!
### 13.19  Recovering a path from any lower bound

**Proposition 13.19.** For a fixed splitting rule, if a
single q lies below every state of two paths, their input
sequences coincide.

**Proof.** Suppose the two states at depth n agree.
Their successors have a common strengthening q. Rewrite
the first parent as the second. Section 13.18 now gives
equality of the bits at n.

To justify the supposition at every n, induct on the
depth. At zero both states are p. Given equal states,
the preceding argument gives equal bits, so applying
the same rule to the same parent and bit produces the
same successor. Finally use the first argument with
this induction result at each position. Function
extensionality gives equality of the sequences. □

No least or greatest bound was selected. Even a further
strengthening of two proposed bounds will suffice.
-/

theorem shared_path {next : ConeBelow p → Bool → ConeBelow p}
    (fork : SplitFrom p next) {x y : Branch} {q : P}
    (left : ∀ n, q ≤ (splitPath next x n).val)
    (right : ∀ n, q ≤ (splitPath next y n).val) : x = y := by
  have step (n : Nat) (e : splitPath next x n = splitPath next y n) :
      x n = y n := by
    have a := left (n+1)
    have b := right (n+1)
    rw [splitPath, e] at a
    rw [splitPath] at b
    exact fork_recovers fork _ _ _ ⟨q, a, b⟩
  have states (n : Nat) : splitPath next x n = splitPath next y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [splitPath, splitPath, step n ih, ih]
  exact funext fun n => step n (states n)

/-!
### 13.20  Exercise. Counting distinct bounds

**Problem.** Suppose a function assigns each sequence
a lower bound of its path. Prove that its range is an
antichain and that the function is injective.

**Difficulty.** ★★★★

**Conceptual hint.** The range could be small if the
assignment identified many sequences. Establish a
stronger form of recovery first.

**Strategy.** Start with compatibility of two assigned
bounds. Pass a common refinement down both paths.

**Solution.** A common refinement lies below every state
of both paths by transitivity. Section 13.19 identifies
the sequences. Thus compatible elements of the range,
written as outputs, are equal. For injectivity, equal
outputs have a common refinement given by their own
value. Apply recovery to obtain equal inputs. □
-/

theorem path_antichain {next : ConeBelow p → Bool → ConeBelow p}
    (fork : SplitFrom p next) (limit : Branch → P)
    (low : ∀ x n, limit x ≤ (splitPath next x n).val) :
    ApartFamily (Set.range limit) ∧ Function.Injective limit := by
  have recover (x y : Branch) (joint : Joint (limit x) (limit y)) :
      x = y := by
    obtain ⟨r, rx, ry⟩ := joint
    exact shared_path fork (q := r) (fun n => le_trans rx (low x n))
      (fun n => le_trans ry (low y n))
  constructor
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ joint
    exact congrArg limit (recover x y joint)
  · intro x y e
    apply recover
    rw [e]
    exact ⟨_, le_rfl, le_rfl⟩

/-!
### 13.21  A binary tree defeats the chain condition

**Theorem 13.21.** If a countably closed preorder
supports a splitting rule throughout the cone of
some p, it fails the countable chain condition.

**Proof.** Each input gives a descending path by
Section 13.17. Apply countable closure to that path.
Choose one bound for each input, with no coherence
requirement among the choices. By Section 13.20 their
range is an antichain, and the assignment is injective.

If the order satisfied the countable chain condition,
the subtype of points in this range would be countable.
Send each input to its assigned bound equipped with
its witness of range membership. Equality in the
subtype gives equality of the underlying bounds,
hence equality of inputs. This injection would make
binary sequences countable, contradicting Section 12.19. □

The argument counts a family of distinct conditions
inside the original preorder. It never needs a filter
to pass through a chosen path.
-/

theorem split_breaks_ccc {next : ConeBelow p → Bool → ConeBelow p}
    (fork : SplitFrom p next) (closed : OmegaClosed P) : ¬ HasCCC P := by
  intro ccc
  have existsLow (x : Branch) := closed _ (path_falls fork x)
  let bound := fun x => Classical.choose (existsLow x)
  have low (x : Branch) (n : Nat) : bound x ≤ (splitPath next x n).val :=
    Classical.choose_spec (existsLow x) n
  obtain ⟨apart, inj⟩ := path_antichain fork bound low
  have small := ccc _ apart
  let send : Branch → Set.range bound := fun x => ⟨_, x, rfl⟩
  have one : Function.Injective send := by
    intro x y e
    exact inj (show bound x = bound y from congrArg Subtype.val e)
  exact branches_not_countable one.countable

/-!
### 13.22  Exercise. Finding enough atoms

**Problem.** Show that in a countably closed preorder
with the countable chain condition the atoms are dense.
Extract a countable maximal antichain of atoms.

**Difficulty.** ★★★★

**Conceptual hint.** The negation of density concerns
one cone and everything below its base.

**Strategy.** First rule out a cone without atoms.
Then apply the thinning result in Section 12.13.

**Solution.** Fix p and suppose there were no atomic
extension. Every q below p would fail the atom test.
By Section 13.17 we could split throughout this cone.
Section 13.21 contradicts the chain condition. We have
an atom below each p. Thin the resulting dense family
to a maximal antichain using Section 12.13. Its members
remain atoms, and the chain condition makes the
antichain countable. □
-/

theorem atoms_dense (closed : OmegaClosed P) (ccc : HasCCC P) :
    DenseBelow {a : P | IsForcingAtom a} := by
  intro p
  by_contra miss
  have noneBelow : ∀ q, q ≤ p → ¬ IsForcingAtom q :=
    fun q qp atom => miss ⟨q, atom, qp⟩
  obtain ⟨next, fork⟩ := split_exists p noneBelow
  exact split_breaks_ccc fork closed ccc

theorem countable_atoms (closed : OmegaClosed P) (ccc : HasCCC P) :
    ∃ W : Set P, (∀ a ∈ W, IsForcingAtom a) ∧
      MaximalApart W ∧ Countable W := by
  obtain ⟨W, sub, maxi, small⟩ := ccc_thin ccc (atoms_dense closed ccc)
  exact ⟨W, fun _ ha => sub ha, maxi, small⟩

/-!
### 13.23  Exercise. A filter meeting every dense set

**Problem.** For an atom a, accept precisely the conditions
compatible with a. Prove that this is a filter containing
a and generic for any prescribed family of requests.

**Difficulty.** ★★★★

**Conceptual hint.** Each accepted condition has a
representative below a. That representative can itself
be accepted.

**Strategy.** Combine two representatives by atomicity.
To meet a dense set, apply density at a itself.

**Solution.** Reflexivity gives acceptance of a. A joint
witness remains a witness after weakening either argument.
For accepted p and q, choose representatives r and s below
a refining p and q respectively. The atom supplies a common
strengthening u of r and s. It lies below a, so u itself
witnesses its compatibility with a. It also refines p
and q. Finally, a member of a dense request below a
witnesses its own acceptance. This works for each dense
request regardless of the size of the family. □
-/

theorem atom_generic {a : P} (atom : IsForcingAtom a) (S : Set (Set P)) :
    RelativeGeneric (Joint a) S ∧ Joint a a := by
  have self : Joint a a := ⟨a, le_rfl, le_rfl⟩
  refine ⟨⟨⟨⟨a, self⟩, ?_, ?_⟩, ?_⟩, self⟩
  · rintro p q ⟨r, ra, rq⟩ qp
    exact ⟨r, ra, le_trans rq qp⟩
  · rintro p q ⟨r, ra, rp⟩ ⟨s, sa, sq⟩
    obtain ⟨u, ur, us⟩ := atom r ra s sa
    exact ⟨u, ⟨u, le_trans ur ra, le_rfl⟩, le_trans ur rp, le_trans us sq⟩
  · intro U _ dense
    obtain ⟨r, hr, ra⟩ := dense a
    exact ⟨r, ⟨r, ra, le_rfl⟩, hr⟩

/-!
### 13.24  One countable family of readings

**Theorem 13.24.** Assume both order hypotheses of
Section 13.22 and the guard and name hypotheses of
Section 13.13 for the whole collection T. There is a
countable maximal antichain W giving a table of answers,
one row per atom in W and one column per name in T.
Each row is realized by a filter generic for the atomic
tests. Every filter generic for a family containing those
tests and the refinements of W reads a single row across
all columns.

**Proof.** Take W from Section 13.22. Each member settles
every column by Section 13.15. Its filter in Section 13.23
accepts it, so Section 13.12 realizes each entry. Conversely
Section 12.4 selects an accepted member of W. Restrict
genericity to the atomic tests. Apply Section 13.12 to
that same member for each t. The columns need no
enumeration. □
-/

theorem countable_readings {b : P} (top : ∀ p, p ≤ b)
    (fall : OmegaClosed P) (ccc : HasCCC P)
    (closed : ClosedNames T) (tags : ∀ i, checkName b (numeral i) ∈ T) :
    ∃ W : Set P, Countable W ∧ MaximalApart W ∧ (∀ a ∈ W, IsForcingAtom a) ∧
      (∀ a ∈ W, RelativeGeneric (Joint a) (AtomicTests T) ∧
        ∀ t ∈ T, decodeBits (value (Joint a) t) = answerBits b t a) ∧
      ∀ S : Set (Set P), AtomicTests T ⊆ S → Refinements W ∈ S →
        ∀ B, RelativeGeneric B S → ∃ a ∈ W, B a ∧
          ∀ t ∈ T, decodeBits (value B t) = answerBits b t a := by
  obtain ⟨W, atoms, maxi, small⟩ := countable_atoms fall ccc
  refine ⟨W, small, maxi, atoms, ?_, ?_⟩
  · intro a ha
    obtain ⟨gen, self⟩ := atom_generic (atoms a ha) (AtomicTests T)
    exact ⟨gen, fun t ht => read_settled top closed gen ht tags self
      (atom_settles (atoms a ha) b t)⟩
  · intro S sub entry B gen
    obtain ⟨a, ⟨ha, hit⟩, _⟩ := maximal_hit maxi entry gen
    exact ⟨a, ha, hit, fun t ht =>
      read_settled top closed (shrink_family gen sub) ht tags hit
        (atom_settles (atoms a ha) b t)⟩

/-!
## 14. Products and iterations

### 14.1  Two observations at once

Suppose two observers refine their records independently.
A request can involve both records. Does meeting every
request on each side suffice to coordinate them? We begin
with what can be reconstructed before discussing genericity.

Use the product preorder. One pair strengthens another
when both coordinates do. The *product* of selectors F
and G accepts a pair precisely when F accepts the first
entry and G accepts the second.

**Proposition 14.1.** The product of two forcing filters
is a forcing filter.

**Proof.** Pair any accepted point of F with any accepted
point of G. For weakening, apply the corresponding rule
to the two coordinate comparisons. For directedness,
start from two accepted pairs. Obtain a common accepted
strengthening of their first entries in F and of their
second entries in G. The pair of these witnesses lies
in the product and refines both original pairs. □
-/

def boxFilter (F : P → Prop) (G : Q → Prop) (z : P × Q) : Prop :=
  F z.1 ∧ G z.2

theorem box_filter {F : P → Prop} {G : Q → Prop}
    (f : ForcingFilter F) (g : ForcingFilter G) :
    ForcingFilter (boxFilter F G) := by
  obtain ⟨p, hp⟩ := f.1
  obtain ⟨q, hq⟩ := g.1
  refine ⟨⟨(p,q), hp, hq⟩, ?_, ?_⟩
  · intro x y h e
    exact ⟨f.2.1 _ _ h.1 e.1, g.2.1 _ _ h.2 e.2⟩
  · intro x y h k
    obtain ⟨a, ha, ax, ay⟩ := f.2.2 _ _ h.1 k.1
    obtain ⟨b, hb, bx, by'⟩ := g.2.2 _ _ h.2 k.2
    exact ⟨(a,b), ⟨ha,hb⟩, ⟨ax,bx⟩, ⟨ay,by'⟩⟩

/-!
### 14.2  The left projection

The *left trace* of H accepts p if H accepts some pair
with first coordinate p. The *right trace* uses a
specified second coordinate. The omitted coordinate
can depend on the point under consideration.

**Proposition 14.2.** The left trace of a forcing filter
on the product is a filter on the first order.

**Proof.** An accepted pair supplies a first coordinate
and the witness to its acceptance. If b is accepted
with companion r, and b strengthens a, keep r unchanged.
Weakening in H gives the pair with entries a and r.

For directedness suppose a and b have companions r and
s. Directedness in H supplies an accepted z below the
two pairs. Its first coordinate strengthens a and b.
The second coordinate of z witnesses acceptance of its
first coordinate. We never needed the two original
companions to have been equal. □
-/

def leftTrace (H : P × Q → Prop) (p : P) : Prop := ∃ q, H (p,q)

def rightTrace (H : P × Q → Prop) (q : Q) : Prop := ∃ p, H (p,q)

theorem left_filter {H : P × Q → Prop} (h : ForcingFilter H) :
    ForcingFilter (leftTrace H) := by
  obtain ⟨⟨p,q⟩, hit⟩ := h.1
  refine ⟨⟨p, q, hit⟩, ?_, ?_⟩
  · rintro a b ⟨r, hr⟩ ba
    exact ⟨r, h.2.1 (a,r) (b,r) hr ⟨ba,le_rfl⟩⟩
  · rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    obtain ⟨z, hz, za, zb⟩ := h.2.2 _ _ hr hs
    exact ⟨z.1, ⟨z.2,hz⟩, za.1, zb.1⟩

/-!
### 14.3  Exercise. The other projection

**Problem.** Prove that the right trace of a product
order filter is a forcing filter. Give the witnesses
without choosing a preferred element of the first order.

**Difficulty.** ★★

**Conceptual hint.** Use the accepted pair already
supplied by nonemptiness. Its first coordinate can
witness membership for its second coordinate.

**Strategy.** In the weakening step hold the first
coordinate fixed. In the directedness step let that
coordinate change.

**Solution.** Project an accepted pair to its second
coordinate. If b has a companion r and strengthens a,
the pair with first coordinate r and second coordinate b
strengthens the one with entries r and a. The latter is
therefore accepted. Given two members with possibly
different companions, take a common accepted refinement
of the pairs. Its second coordinate refines the given
members. Its first witnesses that this new member
belongs to the trace. □
-/

theorem right_filter {H : P × Q → Prop} (h : ForcingFilter H) :
    ForcingFilter (rightTrace H) := by
  obtain ⟨⟨p,q⟩, hit⟩ := h.1
  refine ⟨⟨q, p, hit⟩, ?_, ?_⟩
  · rintro a b ⟨r, hr⟩ ba
    exact ⟨r, h.2.1 (r,a) (r,b) hr ⟨le_rfl,ba⟩⟩
  · rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    obtain ⟨z, hz, za, zb⟩ := h.2.2 _ _ hr hs
    exact ⟨z.2, ⟨z.1,hz⟩, za.2, zb.2⟩

/-!
### 14.4  Reassembling the rectangle

**Theorem 14.4.** Every forcing filter on a product
is exactly the product of its two traces.

**Proof.** Fix a pair z. If it is accepted, each of its
entries witnesses membership of the other in the
corresponding trace. Conversely suppose the first
entry has a companion q and the second has a companion p.
Directedness gives an accepted w below the two resulting
pairs. Take the first comparison from the refinement of
the pair with companion q, and the second comparison from
the refinement of the pair with companion p. They say
that w strengthens z. Weaken to z. □

It is tempting to conclude as soon as the two companions
are available. The step requiring directedness is where
we make their information coexist. The final weakening
is a separate step, since the common refinement may be
strictly stronger than the pair we wanted.

In Lean, function extensionality reduces equality of
the selectors to equality at an arbitrary z. Propositional
extensionality then leaves the two implications above.
-/

theorem box_recovery {H : P × Q → Prop} (h : ForcingFilter H) :
    H = boxFilter (leftTrace H) (rightTrace H) := by
  funext z
  apply propext
  constructor
  · exact fun hz => ⟨⟨z.2,hz⟩, ⟨z.1,hz⟩⟩
  · rintro ⟨⟨q, hq⟩, ⟨p, hp⟩⟩
    obtain ⟨w, hw, u, v⟩ := h.2.2 _ _ hq hp
    exact h.2.1 z w hw ⟨u.1,v.2⟩

/-!
### 14.5  Exercise. Uniqueness of the factors

**Problem.** Show that two products of forcing filters
are equal only if their respective factors are equal.

**Difficulty.** ★★★

**Conceptual hint.** Recover a factor by discarding
the other coordinate. Locate the use of nonemptiness.

**Strategy.** Compute both traces of a product before
using the proposed equality of products.

**Solution.** A witness to the left trace has its first
coordinate in F. Conversely combine any member of F
with one fixed member of G. This recovers F. For the
right trace take the second coordinate of a witness,
and in reverse pair any member of G with one fixed
member of F. This recovers G. Rewrite the first product
as the second in both computations. Each factor is now
equal to the same trace as its counterpart. □
-/

theorem box_traces {F : P → Prop} {G : Q → Prop}
    (f : ForcingFilter F) (g : ForcingFilter G) :
    leftTrace (boxFilter F G) = F ∧ rightTrace (boxFilter F G) = G := by
  obtain ⟨p, hp⟩ := f.1
  obtain ⟨q, hq⟩ := g.1
  constructor
  · funext a
    exact propext ⟨fun ⟨_,h⟩ => h.1, fun ha => ⟨q,ha,hq⟩⟩
  · funext b
    exact propext ⟨fun ⟨_,h⟩ => h.2, fun hb => ⟨p,hp,hb⟩⟩

theorem box_unique {F F' : P → Prop} {G G' : Q → Prop}
    (f : ForcingFilter F) (g : ForcingFilter G)
    (u : ForcingFilter F') (v : ForcingFilter G')
    (e : boxFilter F G = boxFilter F' G') : F = F' ∧ G = G' := by
  have a := box_traces f g
  rw [e] at a
  have b := box_traces u v
  exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

/-!
### 14.6  Lifting a request

A *left cylinder* over U contains all pairs whose first
coordinate belongs to U. A *right cylinder* over V
contains all pairs whose second coordinate belongs to V.
The free coordinate ranges over the entire other order.

**Lemma 14.6.** A dense request in either factor has
a dense cylinder.

**Proof.** Given a pair with coordinates p and q, apply
density of U at p and obtain a in U below p. The pair
with coordinates a and q belongs to the left cylinder.
Its first comparison comes from density and its second
from reflexivity. For V apply density at q to obtain b
below q, and take the pair with entries p and b. Now
reflexivity supplies the first comparison. □

The point at which density is tested already supplies
the free entry. There is no auxiliary assumption that
the other order has a greatest condition.
-/

def leftCylinder (Q : Type) (U : Set P) : Set (P × Q) :=
  {z | z.1 ∈ U}

def rightCylinder (P : Type) (V : Set Q) : Set (P × Q) :=
  {z | z.2 ∈ V}

theorem left_dense (Q : Type) [Preorder Q] {U : Set P}
    (d : DenseBelow U) : DenseBelow (leftCylinder Q U) := by
  rintro ⟨p,q⟩
  obtain ⟨a, ha, ap⟩ := d p
  exact ⟨(a,q), ha, ap, le_rfl⟩

theorem right_dense (P : Type) [Preorder P] {V : Set Q}
    (d : DenseBelow V) : DenseBelow (rightCylinder P V) := by
  rintro ⟨p,q⟩
  obtain ⟨b, hb, bq⟩ := d q
  exact ⟨(p,b), hb, le_rfl, bq⟩

/-!
### 14.7  Exercise. Projecting genericity

**Problem.** Suppose H is generic for a catalogue W
on the product. If W contains the left cylinders of
every request in S and the right cylinders of every
request in T, prove genericity of the traces for the
respective catalogues.

**Difficulty.** ★★★

**Conceptual hint.** A catalogue may contain requests
that are not dense. Only dense entries require hits.

**Strategy.** Take a dense entry on one side and invoke
Section 14.6 before projecting the witness.

**Solution.** The traces are filters by Section 14.2
and Section 14.3. For a dense member of S its left
cylinder is dense and listed, so H accepts a pair in
it. Its first entry belongs to the request and its
second witnesses acceptance in the left trace. For a
dense member of T use the right cylinder and project
to the second entry, retaining the first as witness. □
-/

theorem generic_traces {H : P × Q → Prop} {W : Set (Set (P × Q))}
    {S : Set (Set P)} {T : Set (Set Q)} (gen : RelativeGeneric H W)
    (l : ∀ U ∈ S, leftCylinder Q U ∈ W)
    (r : ∀ V ∈ T, rightCylinder P V ∈ W) :
    RelativeGeneric (leftTrace H) S ∧ RelativeGeneric (rightTrace H) T := by
  constructor
  · refine ⟨left_filter gen.1, ?_⟩
    intro U hu dense
    obtain ⟨⟨p,q⟩, h, k⟩ := gen.2 _ (l U hu) (left_dense Q dense)
    exact ⟨p, ⟨q,h⟩, k⟩
  · refine ⟨right_filter gen.1, ?_⟩
    intro V hv dense
    obtain ⟨⟨p,q⟩, h, k⟩ := gen.2 _ (r V hv) (right_dense P dense)
    exact ⟨q, ⟨p,h⟩, k⟩

/-!
### 14.8  The section left for the second observer

For a product request U and a selector F, collect every
q for which some p accepted by F forms a pair in U
with q. Call this set the *section after F*. The witness
p can vary with q.

**Lemma 14.8.** The product of F and G meets U exactly
when G meets this section. For a product filter H one
may use its two traces in this test.

**Proof.** A hit by the product supplies an accepted
second entry, with the accepted first entry as witness
in the section. Given a hit by G, unpack its witness
in the section and form the pair in U. Its coordinates
pass their respective tests. For H, rewrite the hit
using Section 14.4 before applying the equivalence. □

The first calculation uses no order. The second uses
the filter assumptions solely to reassemble H.
-/

def afterFirst (F : P → Prop) (U : Set (P × Q)) : Set Q :=
  {q | ∃ p, F p ∧ (p,q) ∈ U}

omit [Preorder P] [Preorder Q] in
theorem box_section (F : P → Prop) (G : Q → Prop) (U : Set (P × Q)) :
    Meets (boxFilter F G) U ↔ Meets G (afterFirst F U) := by
  constructor
  · rintro ⟨⟨p,q⟩, ⟨hp,hq⟩, hit⟩
    exact ⟨q, hq, p, hp, hit⟩
  · rintro ⟨q, hq, p, hp, hit⟩
    exact ⟨(p,q), ⟨hp,hq⟩, hit⟩

theorem trace_section {H : P × Q → Prop} (h : ForcingFilter H)
    (U : Set (P × Q)) :
    Meets H U ↔ Meets (rightTrace H) (afterFirst (leftTrace H) U) := by
  exact (congrArg (fun K => Meets K U) (box_recovery h)).to_iff.trans
    (box_section _ _ _)

/-!
### 14.9  What should the first observer arrange?

Fix a proposed starting point q on the right. Ask the
left side for a p such that some r below q pairs with p
in U. Denote the resulting request by `firstRequest U q`.
It makes sense before either filter has been chosen.

**Proposition 14.9.** U is dense in the product exactly
when all these first requests are dense on the left.

**Proof.** Fix q and then p. By product density choose
a pair with entries a and b in U refining the starting
pair. Its first entry a strengthens p. The entry b
strengthens q and puts a in the requested set.

Conversely, given the starting pair, apply density of
the first request for q at p. The witness a below p
comes with a suitable b below q. The two comparisons
are precisely those required of a product refinement,
and the pair belongs to U. □

This test has one parameter for every possible starting
point on the right. Section 14.14 will account for that
extra indexing cost.
-/

def firstRequest (U : Set (P × Q)) (q : Q) : Set P :=
  {p | ∃ r, r ≤ q ∧ (p,r) ∈ U}

theorem first_dense_iff (U : Set (P × Q)) :
    DenseBelow U ↔ ∀ q, DenseBelow (firstRequest U q) := by
  constructor
  · intro d q p
    obtain ⟨⟨a,b⟩, hit, ap, bq⟩ := d (p,q)
    exact ⟨a, ⟨b,bq,hit⟩, ap⟩
  · rintro d ⟨p,q⟩
    obtain ⟨a, ⟨b,bq,hit⟩, ap⟩ := d q p
    exact ⟨(a,b), hit, ap, bq⟩

/-!
### 14.10  Exercise. When the section is empty

**Problem.** Characterize density of the section after
F using the first requests. Exhibit a dense product set
whose section after a principal filter fails density.

**Difficulty.** ★★★★

**Conceptual hint.** In the definition of section density,
look first at the witness on the left.

**Strategy.** Use ordinary natural numbers. Force the
first entry to zero and choose a filter that omits it.

**Solution.** For each q a section point r below q
comes with an accepted p pairing with r in U. This is
a hit on the first request. Conversely such a hit supplies
r below q in the section. In the example replace the
first entry by zero and keep the second. This proves
density. A section witness above one would have to
equal zero. Already the density test at zero fails. □
-/

omit [Preorder P] in
theorem section_dense_iff (F : P → Prop) (U : Set (P × Q)) :
    DenseBelow (afterFirst F U) ↔ ∀ q, Meets F (firstRequest U q) := by
  constructor
  · intro d q
    obtain ⟨r, ⟨p, hp, hit⟩, rq⟩ := d q
    exact ⟨p, hp, r, rq, hit⟩
  · intro h q
    obtain ⟨p, hp, r, rq, hit⟩ := h q
    exact ⟨r, ⟨p,hp,hit⟩, rq⟩

theorem empty_section :
    ∃ U : Set (Nat × Nat), DenseBelow U ∧
      ¬ DenseBelow (afterFirst (fixedAbove 1) U) := by
  refine ⟨{z | z.1 = 0}, ?_, ?_⟩
  · rintro ⟨p,q⟩
    exact ⟨(0,q), rfl, Nat.zero_le _, le_rfl⟩
  · intro d
    obtain ⟨q, ⟨p, hp, hit⟩, _⟩ := d 0
    have e : p = 0 := hit
    have ge : 1 ≤ p := hp
    rw [e] at ge
    exact Nat.not_succ_le_zero 0 ge

/-!
### 14.11  Two successive catalogues

Given a family W on the product, form its *first
catalogue* by taking the requests in Section 14.9 for
each dense U in W and every starting point on the right.
After F has been chosen, its *second catalogue* consists
of the sections after F of the same dense entries of W.

**Lemma 14.11.** If F is generic for the first catalogue,
then the section after F of each dense U in W is dense
in the second order.

**Proof.** By Section 14.10 it suffices to hit the
first request for every q. Fix q. The witnesses U
and q put the request in the first catalogue. Its
density follows from Section 14.9. Apply the assumed
genericity to obtain a hit. □

The density test used to form either catalogue is
performed in the original product. In particular we
have proved a property of the members of the second
catalogue using information known before G is chosen.
-/

def firstFamily (W : Set (Set (P × Q))) : Set (Set P) :=
  {D | ∃ U ∈ W, DenseBelow U ∧ ∃ q, D = firstRequest U q}

def secondFamily (F : P → Prop) (W : Set (Set (P × Q))) : Set (Set Q) :=
  {D | ∃ U ∈ W, DenseBelow U ∧ D = afterFirst F U}

theorem prepared_section {W : Set (Set (P × Q))} {F : P → Prop}
    (gen : RelativeGeneric F (firstFamily W)) {U : Set (P × Q)}
    (hu : U ∈ W) (d : DenseBelow U) : DenseBelow (afterFirst F U) := by
  refine (section_dense_iff F U).mpr ?_
  intro q
  exact gen.2 _ ⟨U,hu,d,q,rfl⟩ ((first_dense_iff U).mp d q)

/-!
### 14.12  From staged choices to joint genericity

**Theorem 14.12.** Suppose F is generic for the first
catalogue and G for the second catalogue after F.
Their product is generic for W. Conversely a filter
generic for W has right trace generic for the second
catalogue after its left trace.

**Proof.** Use Section 14.1 for the filter property.
Given a dense U in W, its section belongs to the second
catalogue and is dense by Section 14.11. A hit by G
gives a product hit by Section 14.8.

Conversely, an entry of the second catalogue comes from
a dense U in W. A hit on U already yields a hit by
the right trace on that entry by Section 14.8. The
right trace is a filter by Section 14.3. We needed no
new density argument for the section in this direction. □
-/

theorem two_stage {W : Set (Set (P × Q))} {F : P → Prop} {G : Q → Prop}
    (first : RelativeGeneric F (firstFamily W))
    (second : RelativeGeneric G (secondFamily F W)) :
    RelativeGeneric (boxFilter F G) W := by
  refine ⟨box_filter first.1 second.1, ?_⟩
  intro U hu d
  have dense := prepared_section first hu d
  exact (box_section F G U).mpr (second.2 _ ⟨U,hu,d,rfl⟩ dense)

theorem second_of_product {W : Set (Set (P × Q))}
    {H : P × Q → Prop} (h : RelativeGeneric H W) :
    RelativeGeneric (rightTrace H) (secondFamily (leftTrace H) W) := by
  refine ⟨right_filter h.1, ?_⟩
  rintro _ ⟨U,hu,d,rfl⟩ _
  exact (trace_section h.1 U).mp (h.2 _ hu d)

/-!
### 14.13  An exact factorization criterion

Enlarge W by the left cylinders of its first catalogue.

**Theorem 14.13.** For a product order filter H,
genericity for the enlargement is equivalent to first
and second catalogue genericity of the traces in order.

**Proof.** Project the hits on dense left cylinders as
in Section 14.7. Restrict to W and use Section 14.12
for the second trace. Conversely reconstruct H by
Section 14.4. Theorem 14.12 handles W. A new cylinder
comes from a dense product request and a right starting
point. Its base is dense by Section 14.9. Pair a left
hit on that base with any right trace member. □
-/

def expandedFamily (W : Set (Set (P × Q))) : Set (Set (P × Q)) :=
  {U | U ∈ W ∨ ∃ D ∈ firstFamily W, U = leftCylinder Q D}

theorem factor_generic (W : Set (Set (P × Q))) (H : P × Q → Prop)
    (h : ForcingFilter H) :
    RelativeGeneric H (expandedFamily W) ↔
      RelativeGeneric (leftTrace H) (firstFamily W) ∧
      RelativeGeneric (rightTrace H) (secondFamily (leftTrace H) W) := by
  constructor
  · intro gen
    refine ⟨⟨left_filter h, ?_⟩, second_of_product
      (shrink_family gen (fun _ hu => Or.inl hu))⟩
    intro D hd d
    obtain ⟨⟨p,q⟩, hit, k⟩ :=
      gen.2 _ (Or.inr ⟨D,hd,rfl⟩) (left_dense Q d)
    exact ⟨p, ⟨q,hit⟩, k⟩
  · rintro ⟨f,g⟩
    refine ⟨h, ?_⟩
    rw [box_recovery h]
    rintro U (hu | ⟨D,hd,rfl⟩) d
    · exact (two_stage f g).2 U hu d
    · obtain ⟨q,hq⟩ := g.1.1
      obtain ⟨V,hv,dv,b,rfl⟩ := hd
      obtain ⟨p,hp,hD⟩ :=
        f.2 _ ⟨V,hv,dv,b,rfl⟩ ((first_dense_iff V).mp dv b)
      exact ⟨(p,q), ⟨hp,hq⟩, hD⟩

/-!
### 14.14  Exercise. Building both factors

**Problem.** Let V be a family of product requests with
encodable indices. Assume the right order is encodable.
Construct the two filters of Section 14.12 through any
prescribed starting pair.

**Difficulty.** ★★★★★

**Conceptual hint.** Only the first schedule has to
anticipate all possible right starting points.

**Strategy.** Apply Section 4.8 twice. Encode pairs
for the first pass, and reuse the indices for the second.

**Solution.** For each index and right point request
the set in Section 14.9. Section 4.8 gives F through p
meeting all dense entries, hence generic for the first
catalogue. Now request the sections after F of all
indexed sets. The same construction through q gives
G meeting every dense entry of the second catalogue.
Apply Section 14.12. □
-/

theorem staged_supply [Encodable I] [Encodable Q]
    (V : I → Set (P × Q)) (p : P) (q : Q) :
    ∃ F G, F p ∧ G q ∧ RelativeGeneric F (firstFamily (holdings V)) ∧
      RelativeGeneric G (secondFamily F (holdings V)) ∧
      RelativeGeneric (boxFilter F G) (holdings V) := by
  let R := fun z : I × Q => firstRequest (V z.1) z.2
  obtain ⟨F, f, hp, hits⟩ := generic_for_codes R p
  have left : RelativeGeneric F (firstFamily (holdings V)) := by
    refine ⟨f, ?_⟩
    rintro D ⟨_, ⟨i,rfl⟩, _, r, rfl⟩ d
    exact hits (i,r) d
  obtain ⟨G, g, hq, meets⟩ :=
    generic_for_codes (fun i => afterFirst F (V i)) q
  have right : RelativeGeneric G (secondFamily F (holdings V)) := by
    refine ⟨g, ?_⟩
    rintro _ ⟨_, ⟨i,rfl⟩, _, rfl⟩ d
    exact meets i d
  exact ⟨F,G,hp,hq,left,right,two_stage left right⟩

/-!
### 14.15  Testing whether the coordinates disagree

Take the same preorder on both sides. Consider the
request consisting of pairs with no joint strengthening
in the original order.

**Proposition 14.15.** This request is dense in the
product exactly when the original order has no atoms.

**Proof.** At the pair with both entries a, density
would give incompatible extensions of a. This contradicts
atomicity of a.

Conversely take a pair with entries p and q. If they
are incompatible the pair already works. Otherwise
choose a common refinement r. By assumption there
is no atom below r. At the root of that cone use
Section 13.16 to choose incompatible children. The
first strengthens p through r and the second strengthens
q through r. They form a valid response. □

Incompatibility here concerns two points of one order.
The request asks whether they could have arisen in
the same filter.
-/

def apartPairs (P : Type) [Preorder P] : Set (P × P) :=
  {z | ¬ Joint z.1 z.2}

theorem apart_dense_iff : DenseBelow (apartPairs P) ↔
    ∀ a : P, ¬ IsForcingAtom a := by
  constructor
  · intro dense a atom
    obtain ⟨⟨u,v⟩, bad, ua, va⟩ := dense (a,a)
    exact bad (atom u ua v va)
  · rintro noneBelow ⟨p,q⟩
    by_cases h : Joint p q
    · obtain ⟨r,rp,rq⟩ := h
      obtain ⟨f, low, bad⟩ :=
        fork_exists r (fun a _ => noneBelow a) ⟨r,le_rfl⟩
      exact ⟨((f false).val,(f true).val), bad,
        le_trans (low false) rp, le_trans (low true) rq⟩
    · exact ⟨(p,q), h, le_rfl⟩

/-!
### 14.16  Exercise. Reusing the first filter

**Problem.** In an order without atoms, start from p
and any externally coded family with encodable index
type. Find a filter through p generic for that family
whose product with itself fails genericity for the
single request of Section 14.15.

**Difficulty.** ★★★★

**Conceptual hint.** Two accepted members of the same
filter have a common refinement.

**Strategy.** First rule out a hit by any repeated
filter. Then construct one with the prescribed
individual genericity.

**Solution.** If a pair in the product met the request,
its two entries would be incompatible, contradicting
directedness in the common filter. Section 4.8 supplies
the filter through p and makes it generic for the
specified family. The extra product request is dense
by Section 14.15. Genericity for its singleton family
would give the impossible hit. □
-/

theorem diagonal_misses {F : P → Prop} (f : ForcingFilter F) :
    ¬ Meets (boxFilter F F) (apartPairs P) := by
  rintro ⟨⟨p,q⟩, ⟨hp,hq⟩, bad⟩
  exact bad (filter_joint f hp hq)

theorem diagonal_counterexample [Encodable I] (V : I → Set P)
    (p : P) (noneBelow : ∀ a : P, ¬ IsForcingAtom a) :
    ∃ F, F p ∧ RelativeGeneric F (holdings V) ∧
      ¬ RelativeGeneric (boxFilter F F) {apartPairs P} := by
  obtain ⟨F,f,hp,hits⟩ := generic_for_codes V p
  refine ⟨F,hp,⟨f,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩ d
    exact hits i d
  · intro g
    exact diagonal_misses f
      (g.2 _ (Set.mem_singleton _) (apart_dense_iff.mpr noneBelow))

/-!
### 14.17  A concrete failure for binary strings

**Example 14.17.** Give the finite Boolean lists their
extension preorder. For any prescribed starting string
and sequence of requests on strings, the failure in
Section 14.16 occurs.

**Proof.** Use the reflexivity and transitivity proofs
of Section 1.3. In the preorder record we also specify
the strict comparison as extension without reverse
extension. This keeps the list comparison convention
local to the construction.

For each string s, its children obtained by adjoining
false and true both extend it. If s were an atom they
would have a common extension. This contradicts the
splitting theorem of Section 1.7. We can therefore apply
Section 14.16 with the natural numbers as indices. □

The obstruction uses the same filter on the two sides.
It leaves intact the construction of suitable coordinated
filters in Section 14.14.
-/

abbrev stemPreorder : Preorder Condition where
  le := Extends
  lt := fun s t => Extends s t ∧ ¬ Extends t s
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_refl := extends_self
  le_trans := fun _ _ _ a b => extends_trans a b

theorem stems_diagonal (V : Nat → Set Condition) (p : Condition) :
    let _ := stemPreorder
    ∃ F, F p ∧ RelativeGeneric F (holdings V) ∧
      ¬ RelativeGeneric (boxFilter F F) {apartPairs Condition} := by
  let ord := stemPreorder
  apply diagonal_counterexample V p
  intro s atom
  exact split s (atom _ (child s false).1 _ (child s true).1)

/-!
### 14.18  Turning a product name into a name on the right

A product name is a tree as in Section 6.3 with a pair
on each edge. Given the first selector F, can we do
part of the work before we know the second selector?

**Construction 14.18.** At a node with slots indexed by
I, keep the slots whose first labels pass F. The new
index is a pair consisting of the old index and proof
of that test. Label its edge with the old second label.
For the child use the recursively transformed old child.
This defines a name for the second order.

**Verification.** Apply the recursion to a guarded node.
Its label gives the original slot type and the pairs of
conditions. The recursive results supply its new children.
The displayed node equation follows by unfolding that
single step. □

An edge surviving this operation still has to pass the
second selector. We have made no attempt to choose a
representative for an eventual set value.
-/

def freezeFirst (F : P → Prop) : NameTree (P × Q) → NameTree Q :=
  WType.elim (NameTree Q) fun u =>
    guarded (S := {i : u.1.1 // F (u.1.2 i).1})
      (fun i => (u.1.2 i.val).2) (fun i => u.2 i.val)

omit [Preorder P] [Preorder Q] in
theorem freeze_node (F : P → Prop) (g : I → P × Q)
    (f : I → NameTree (P × Q)) :
    freezeFirst F (guarded g f) =
      guarded (S := {i : I // F (g i).1})
        (fun i => (g i.val).2) (fun i => freezeFirst F (f i.val)) := by
  rfl

/-!
### 14.19  Two readings of the same name

**Theorem 14.19.** Reading the transformed name with
G yields a display equivalent to reading the original
name with the product selector. F and G can be arbitrary.

**Proof.** Use name induction from Section 6.10 and test
membership of an arbitrary display x. By Section 6.5,
a witness on the transformed side supplies an old slot
i, proof that its first label passes F, and proof that
its second label passes G. Combine the two tests and
compose the equivalence for x with the child induction
hypothesis. This gives membership on the product side.

Conversely split a successful product test. The first
part promotes i to a retained slot and the second
passes its guard. Compose with the reverse equivalence
on the child. Extensionality of displays finishes the
induction. □
-/

omit [Preorder P] [Preorder Q] in
theorem read_in_stages (F : P → Prop) (G : Q → Prop)
    (t : NameTree (P × Q)) :
    PSet.Equiv (readName G (freezeFirst F t))
      (readName (boxFilter F G) t) := by
  induction t using name_induction with
  | step I g f ih =>
    rw [freeze_node]
    apply PSet.Mem.ext
    intro x
    rw [mem_read, mem_read]
    constructor
    · rintro ⟨⟨i,hp⟩, hq, e⟩
      exact ⟨i, ⟨hp,hq⟩, e.trans (ih i)⟩
    · rintro ⟨i, ⟨hp,hq⟩, e⟩
      exact ⟨⟨i,hp⟩, hq, e.trans (ih i).symm⟩

/-!
### 14.20  Exercise. Values and a fixed companion

**Problem.** For a product filter H express a name's
value by successive evaluation. Then lift a first-coordinate
name by pairing every label with one fixed member of the
right trace. Identify the resulting value.

**Difficulty.** ★★★★

**Conceptual hint.** Equivalent displays give equal sets.

**Strategy.** Use Section 14.4 twice, first on the
selector and then at a single pair.

**Solution.** Apply the quotient map to Section 14.19
for the traces. Their product equals H. For the lift,
acceptance of the pair implies left acceptance. Conversely
left acceptance combines with the fixed right hit by
Section 14.4. The pulled-back selector is therefore the
left trace. Section 6.15 and quotient soundness give
the value under that trace. □
-/

theorem value_in_stages {H : P × Q → Prop} (h : ForcingFilter H)
    (t : NameTree (P × Q)) :
    value (rightTrace H) (freezeFirst (leftTrace H) t) = value H t := by
  calc
    _ = value (boxFilter (leftTrace H) (rightTrace H)) t :=
      ZFSet.sound (read_in_stages _ _ t)
    _ = value H t := congrArg (fun K => value K t) (box_recovery h).symm

theorem trace_lift_left {H : P × Q → Prop} (h : ForcingFilter H)
    {q : Q} (hq : rightTrace H q) (t : NameTree P) :
    value H (relabelName (fun p => (p,q)) t) = value (leftTrace H) t := by
  have eq : H ∘ (fun p => (p,q)) = leftTrace H := by
    funext p
    apply propext
    refine ⟨fun hp => ⟨q,hp⟩, fun hp => ?_⟩
    change H (p,q)
    exact (congrFun (box_recovery h) (p,q)).mpr ⟨hp,hq⟩
  apply ZFSet.sound
  have e := read_relabel (fun p : P => (p,q)) H t
  rw [eq] at e
  exact e

/-!
### 14.21  When the first choice changes the second order

We now study a restricted two-step iteration. The first
order is P. Each p makes available a subset K of the
fixed order Q, with comparisons inherited from Q. A
stronger p must preserve all previously available choices.
It may make more choices available. A legal condition
is a pair whose second entry is available at its first.
Use the inherited product order on legal pairs.

After selecting F the *live order* consists of choices
available at some accepted point. Its elements carry
proofs of availability.

**Lemma 14.21.** If F is a filter, a live choice can be
made available at an accepted refinement of any accepted p.

**Proof.** Take an accepted a witnessing availability.
Refine p and a jointly in F. The comparison with a
preserves the choice there. The comparison with p
gives the required refinement. □

This construction keeps the comparisons in Q fixed.
Theories in which even the comparison relation depends
on a name require further arguments.
-/

def OpensMore (K : P → Set Q) : Prop :=
  ∀ p r, r ≤ p → K p ⊆ K r

abbrev StepOrder (K : P → Set Q) := {z : P × Q // z.2 ∈ K z.1}

abbrev Live (K : P → Set Q) (F : P → Prop) :=
  {q : Q // ∃ p, F p ∧ q ∈ K p}

omit [Preorder Q] in
theorem sync_live {K : P → Set Q} {F : P → Prop}
    (mono : OpensMore K) (f : ForcingFilter F)
    (q : Live K F) {p : P} (hp : F p) :
    ∃ r, F r ∧ r ≤ p ∧ q.val ∈ K r := by
  obtain ⟨a, ha, on⟩ := q.property
  obtain ⟨r, hr, rp, ra⟩ := f.2.2 _ _ hp ha
  exact ⟨r, hr, rp, mono a r ra on⟩

/-!
### 14.22  Binding the two filters

For F on P and G on its live order, accept a legal
pair when F accepts its first entry and some member
of G has its second value. Denote the result by
`bindStage F G`.

**Lemma 14.22.** Nonemptiness of the second filter gives
an accepted pair. If both selectors are filters, the
bound selector respects weakening.

**Proof.** Take an accepted live point and unpack its
witness of availability to form the pair. For weakening
from v to u, weaken the first hit to the first coordinate
of u. Legality of u now makes its second coordinate live.
The old second hit refines that coordinate by the
comparison of the pairs. Weaken within G. □
-/

def bindStage {K : P → Set Q} (F : P → Prop) (G : Live K F → Prop)
    (z : StepOrder K) : Prop :=
  F z.val.1 ∧ ∃ q, G q ∧ q.val = z.val.2

omit [Preorder P] in
theorem bind_inhabited {K : P → Set Q} {F : P → Prop}
    {G : Live K F → Prop} (g : ForcingFilter G) :
    ∃ z, bindStage F G z := by
  obtain ⟨q,hq⟩ := g.1
  obtain ⟨p,hp,on⟩ := q.property
  exact ⟨⟨(p,q.val),on⟩,hp,q,hq,rfl⟩

theorem bind_weaken {K : P → Set Q} {F : P → Prop}
    {G : Live K F → Prop} (f : ForcingFilter F) (g : ForcingFilter G)
    (u v : StepOrder K) (hit : bindStage F G v) (vu : v ≤ u) :
    bindStage F G u := by
  obtain ⟨h,q,hq,e⟩ := hit
  have hp := f.2.1 _ _ h vu.1
  let r : Live K F := ⟨u.val.2, u.val.1, hp, u.property⟩
  have qr : q ≤ r := by
    change q.val ≤ u.val.2
    rw [e]
    exact vu.2
  exact ⟨hp,r,g.2.1 r q hq qr,rfl⟩

/-!
### 14.23  Exercise. The missing comparison

**Problem.** Prove that binding the two filters under
the assumption of Section 14.21 produces a filter.

**Difficulty.** ★★★★

**Conceptual hint.** Two independently chosen common
refinements may fail to give evidence of legality.

**Strategy.** Keep the refined second choice fixed
and improve the first condition a second time.

**Solution.** Section 14.22 supplies nonemptiness and
weakening. For two accepted pairs refine their first
entries jointly to a in F, and their live witnesses
jointly to b in G. Apply Section 14.21 to a and b.
The resulting first entry p makes b available. Thus the
pair is legal and accepted. Its first comparisons follow
through a. Its second comparisons follow by replacing
the original entries with their equal live witnesses. □
-/

theorem bind_filter {K : P → Set Q} {F : P → Prop}
    {G : Live K F → Prop} (mono : OpensMore K)
    (f : ForcingFilter F) (g : ForcingFilter G) :
    ForcingFilter (bindStage F G) := by
  refine ⟨bind_inhabited g, bind_weaken f g, ?_⟩
  rintro u v ⟨hu,q,hq,eq⟩ ⟨hv,r,hr,er⟩
  obtain ⟨a,ha,au,av⟩ := f.2.2 _ _ hu hv
  obtain ⟨b,hb,bq,br⟩ := g.2.2 _ _ hq hr
  obtain ⟨p,hp,pa,on⟩ := sync_live mono f b ha
  have bu : b.val ≤ u.val.2 := by rw [← eq]; exact bq
  have bv : b.val ≤ v.val.2 := by rw [← er]; exact br
  exact ⟨⟨(p,b.val),on⟩, ⟨hp,b,hb,rfl⟩,
    ⟨le_trans pa au,bu⟩, ⟨le_trans pa av,bv⟩⟩

/-!
### 14.24  Preparing a request near a legal pair

For a request U on legal pairs and a second value q,
ask for first coordinates of members of U whose second
entries strengthen q. We must account for where q
became available.

**Lemma 14.24.** If U is dense and x is legal, this
first request for the second entry of x is dense below
the first entry of x. Its escape set at that first
entry is dense everywhere.

**Proof.** Take r below the first entry. The second
entry of x remains available at r. Refine the legal
pair so obtained into U. Its new first entry strengthens
r, and the same member of U certifies the request
because its second entry strengthens the original one.
This proves local density. Apply Section 5.2 to get
the global claim. □

By adding the escape alternative we can prepare a test
even for a point the first filter might never accept.
-/

def priorRequest {K : P → Set Q} (U : Set (StepOrder K)) (q : Q) :
    Set P := {p | ∃ z ∈ U, z.val.1 = p ∧ z.val.2 ≤ q}

theorem prior_local {K : P → Set Q} (mono : OpensMore K)
    {U : Set (StepOrder K)} (d : DenseBelow U) (x : StepOrder K) :
    LocalDense x.val.1 (priorRequest U x.val.2) := by
  intro r rx
  let y : StepOrder K := ⟨(r,x.val.2), mono _ _ rx x.property⟩
  obtain ⟨z,hz,zy⟩ := d y
  exact ⟨z.val.1, ⟨z,hz,rfl,zy.2⟩, zy.1⟩

theorem prior_global {K : P → Set Q} (mono : OpensMore K)
    {U : Set (StepOrder K)} (d : DenseBelow U) (x : StepOrder K) :
    DenseBelow (EscapeSet x.val.1 (priorRequest U x.val.2)) :=
  (escape_test _ _).mpr (prior_local mono d x)

/-!
### 14.25  Exercise. Density in the live order

**Problem.** A live point belongs to the section of U
when its value occurs in a member of U with accepted
first coordinate. Prove density of this section if F
is a filter meeting all the escape requests in
Section 14.24 for U.

**Difficulty.** ★★★★

**Conceptual hint.** Being live supplies a place where
the escape alternative is impossible.

**Strategy.** Form the legal pair at that place and
use Section 5.3. Rebuild a live point from the response.

**Solution.** For live q choose an accepted a making
its value available. The escape request at that pair
gives a hit on the original first request by Section 5.3.
It supplies z in U whose first coordinate equals the
accepted hit and whose second strengthens q. Legality
of z and acceptance of its first coordinate certify
that its second is live. This point belongs to the
section with witness z. □
-/

def liveSection {K : P → Set Q} (F : P → Prop)
    (U : Set (StepOrder K)) : Set (Live K F) :=
  {q | ∃ z ∈ U, F z.val.1 ∧ z.val.2 = q.val}

theorem live_dense {K : P → Set Q} {F : P → Prop}
    (f : ForcingFilter F) (U : Set (StepOrder K))
    (hits : ∀ x : StepOrder K,
      Meets F (EscapeSet x.val.1 (priorRequest U x.val.2))) :
    DenseBelow (liveSection F U) := by
  intro q
  obtain ⟨a,ha,on⟩ := q.property
  let x : StepOrder K := ⟨(a,q.val),on⟩
  obtain ⟨p,hp,z,hz,e,zq⟩ :=
    (no_escape f ha (priorRequest U q.val)).mp (hits x)
  have active : F z.val.1 := e.symm ▸ hp
  let r : Live K F := ⟨z.val.2, z.val.1, active, z.property⟩
  exact ⟨r, ⟨z,hz,active,rfl⟩, zq⟩

/-!
### 14.26  What can be recovered after binding?

**Proposition 14.26.** The bound selector hits U exactly
when G hits its live section. For filters under the
availability hypothesis, F accepts p exactly when an
accepted legal pair has first coordinate below p.

**Proof.** In a bound hit, retain the accepted live point
and the legal pair. Reverse the equality of second
values to witness section membership. A section hit
supplies the same data in reverse.

For the other test, given an accepted p take any member
of G. Section 14.21 finds an accepted first entry
below p making that member available. Bind the two.
Conversely weaken the first hit of the accepted pair
to p. □

The last recovery formula explicitly permits a first
entry strictly below the requested one.
-/

omit [Preorder P] [Preorder Q] in
theorem live_hit {K : P → Set Q} (F : P → Prop) (G : Live K F → Prop)
    (U : Set (StepOrder K)) :
    Meets (bindStage F G) U ↔ Meets G (liveSection F U) := by
  constructor
  · rintro ⟨z,⟨hp,q,hq,e⟩,hz⟩
    exact ⟨q,hq,z,hz,hp,e.symm⟩
  · rintro ⟨q,hq,z,hz,hp,e⟩
    exact ⟨z,⟨hp,q,hq,e.symm⟩,hz⟩

theorem bind_cofinal {K : P → Set Q} {F : P → Prop}
    {G : Live K F → Prop} (mono : OpensMore K)
    (f : ForcingFilter F) (g : ForcingFilter G) (p : P) :
    F p ↔ ∃ z, bindStage F G z ∧ z.val.1 ≤ p := by
  constructor
  · intro hp
    obtain ⟨q,hq⟩ := g.1
    obtain ⟨r,hr,rp,on⟩ := sync_live mono f q hp
    exact ⟨⟨(r,q.val),on⟩, ⟨hr,q,hq,rfl⟩, rp⟩
  · rintro ⟨z,hz,hp⟩
    exact f.2.1 _ _ hz.1 hp

/-!
### 14.27  A first filter that prepares every section

**Theorem 14.27.** Suppose availability persists under
strengthening. Let the legal pairs and the indices of
the requests V be encodable. Given any p there is a
first filter through p such that every dense indexed
request has dense live section.

**Proof.** Use a pair of codes, one for an index i and
one for a legal pair x. Its interpretation is the
escape request of Section 14.24 at x for the ith set.
Apply Section 4.8 to obtain one F through p meeting
the dense interpretations.

Now fix i with a dense request. To apply Section 14.25
we must supply a hit for each x. Its interpretation is
dense by Section 14.24, so the pair of codes supplies
the hit. This proves the claim without choosing any
live elements in advance. □

No enumeration of the resulting filter occurs in this
construction. We schedule the tests while only the
original legal pairs are known.
-/

theorem prepare_live {K : P → Set Q} [Encodable I]
    [Encodable (StepOrder K)] (mono : OpensMore K)
    (V : I → Set (StepOrder K)) (p : P) :
    ∃ F, ForcingFilter F ∧ F p ∧
      ∀ i, DenseBelow (V i) → DenseBelow (liveSection F (V i)) := by
  let R := fun z : I × StepOrder K =>
    EscapeSet z.2.val.1 (priorRequest (V z.1) z.2.val.2)
  obtain ⟨F, f, hp, hits⟩ := generic_for_codes R p
  refine ⟨F,f,hp,?_⟩
  intro i d
  apply live_dense f
  intro x
  exact hits (i,x) (prior_global mono d x)

/-!
### 14.28  Exercise. A full two-step construction

**Problem.** Assume the hypotheses of Section 14.27
and prescribe a legal pair x. Produce a first filter
and a filter on its live order whose binding contains
x and is generic for the indexed requests.

**Difficulty.** ★★★★★

**Conceptual hint.** The starting point of the second
construction depends on a fact about the first filter.

**Strategy.** Use Section 14.27 at the first entry of
x. Then reinterpret the original indices on the live
order and invoke Section 4.8.

**Solution.** Choose the prepared F. Its first hit makes
the second entry of x live by legality. Start G there
using the live sections as requests. The two starting
hits give acceptance of x. Section 14.23 gives a filter.
Each dense indexed request has dense live section, so G
hits it. Section 14.26 converts this to the required
bound hit. □
-/

theorem staged_iteration {K : P → Set Q} [Encodable I]
    [Encodable (StepOrder K)] (mono : OpensMore K)
    (V : I → Set (StepOrder K)) (x : StepOrder K) :
    ∃ F, ForcingFilter F ∧ ∃ G : Live K F → Prop, ForcingFilter G ∧
      bindStage F G x ∧ RelativeGeneric (bindStage F G) (holdings V) := by
  obtain ⟨F,f,hp,dense⟩ := prepare_live mono V x.val.1
  let q : Live K F := ⟨x.val.2,x.val.1,hp,x.property⟩
  obtain ⟨G,g,hq,hits⟩ :=
    generic_for_codes (fun i => liveSection F (V i)) q
  refine ⟨F,f,G,g,⟨hp,q,hq,rfl⟩,bind_filter mono f g,?_⟩
  rintro _ ⟨i,rfl⟩ d
  exact (live_hit F G _).mpr (hits i (dense i d))

/-!
### 14.29  A choice revealed by a Boolean cell

Return to the nonempty sets of Boolean values from
Section 9.46. Allow the whole cell as a second choice
everywhere. Also allow a singleton when the first
cell lies inside that singleton.

**Example 14.29.** This rule persists, and for the
principal filter generated by the singleton of b,
the singleton of c is live exactly when b equals c.

**Proof.** Under refinement the whole cell stays
available and containment persists by transitivity.
A singleton cannot equal the whole cell since the
opposite bit would belong to it. In the remaining
case an accepted p lies inside a singleton of a
and contains b. Hence b equals a. Equality of the
second singleton with that of a gives c equal to a.
Conversely use the singleton of b itself at equality. □
-/

def cellChoices (p : Cell) : Set Cell :=
  {q | q = whole ∨ ∃ b, p ≤ point b ∧ q = point b}

theorem cell_opens : OpensMore cellChoices := by
  rintro p r rp q (e | ⟨b,h,e⟩)
  · exact Or.inl e
  · exact Or.inr ⟨b,le_trans rp h,e⟩

theorem live_points (b c : Bool) :
    (∃ p, fixedAbove (point b) p ∧ point c ∈ cellChoices p) ↔ b = c := by
  constructor
  · rintro ⟨p,hp,e | ⟨a,pa,eq⟩⟩
    · have h : (!c) ∈ (point c).val := by
        rw [e]
        exact Set.mem_univ _
      have bad : (!c) = c := h
      cases c <;> contradiction
    · have u : b = a := pa (hp (show b ∈ (point b).val from rfl))
      have v : c ∈ (point a).val := by rw [← eq]; exact rfl
      exact u.trans (show c = a from v).symm
  · rintro rfl
    exact ⟨point b, le_rfl, Or.inr ⟨b,le_rfl,rfl⟩⟩

/-!
### 14.30  Exercise. Which pairs can be forced together?

**Problem.** In Section 14.29 show that equal singleton
pairs form a dense family of legal pairs. Can false
on the left occur with true on the right as singletons?

**Difficulty.** ★★★★

**Conceptual hint.** Pick a point of the first cell.

**Strategy.** Use the two alternatives for the second
cell to check that the same point belongs there.

**Solution.** Choose b in the first cell. Its singleton
refines that cell. If the second cell is whole it
also contains b. Otherwise the first cell lies inside
the second, so the comparison follows by transitivity.
The equal singleton pair is legal by reflexivity.
For the crossed pair, the first singleton would make
the opposite singleton live in its principal filter.
Section 14.29 would identify false and true. □
-/

def chosenPairs : Set (StepOrder cellChoices) :=
  {x | ∃ b, x.val = (point b,point b)}

theorem chosen_dense : DenseBelow chosenPairs := by
  rintro ⟨⟨p,q⟩, allowed⟩
  obtain ⟨b,hb⟩ := p.property
  have bp : point b ≤ p := by
    intro c hc
    rwa [show c = b from hc]
  have bq : point b ≤ q := by
    rcases allowed with e | ⟨a,pa,e⟩
    · change q = whole at e
      rw [e]
      exact Set.subset_univ _
    · change q = point a at e
      rw [e]
      exact le_trans bp pa
  exact ⟨⟨(point b,point b), Or.inr ⟨b,le_rfl,rfl⟩⟩,
    ⟨b,rfl⟩, bp,bq⟩

theorem crossed_pair (x : StepOrder cellChoices)
    (e : x.val.1 = point false) : x.val.2 ≠ point true := by
  intro k
  have bad := (live_points false true).mp ⟨x.val.1,
    (show point false ≤ x.val.1 by rw [e]), k ▸ x.property⟩
  exact Bool.false_ne_true bad

/-!
## 15. Boolean completions

### 15.1  A value for an assertion

The assertion that a name has a given digit may remain
undecided at some conditions. Instead of assigning one
Boolean answer immediately, collect the conditions
where the assertion is forced. Which sets can serve
as values in this way?

Recall downward closure from Section 13.1. For a set U
write H of U for the conditions p at which U is dense
below p. Call U *regular open* when it is downward
closed and contains every point at which it is dense
below. Inclusion will be the order on such values.

**Lemma 15.1.** H of any set is open. If U is open,
it is contained in H of U.

**Proof.** Density below p restricts to density below
a stronger condition by Section 5.1. For the other
assertion take p in U. Each q below p remains in U
and witnesses a response to itself. This is precisely
local density at p. □

Our construction uses the order directly. In particular
the definition does not require a separate topological
space or any separation assumption on P.
-/

def hullOpen (U : Set P) : Set P := {p | LocalDense p U}

def RegularOpen (U : Set P) : Prop :=
  Downward U ∧ ∀ p, LocalDense p U → p ∈ U

theorem hull_open (U : Set P) : Downward (hullOpen U) :=
  fun _ d _ h => local_strengthen_base d h

theorem inside_hull {U : Set P} (d : Downward U) : U ⊆ hullOpen U :=
  fun p hp q qp => ⟨q,d p hp q qp,le_rfl⟩

/-!
### 15.2  Two successive density tests

**Proposition 15.2.** The operation H preserves
inclusion, and its output is always regular open.

**Proof.** If U is contained in V, a witness in U below
any requested refinement also belongs to V. Keep that
witness and its order comparison. This proves monotonicity.

We already have openness from Section 15.1. Suppose
H of U is dense below p. Given q below p, find r
in H of U below q. By definition U is dense below r.
Test this at r itself to find an s in U below r.
By transitivity s lies below q, as required. □

The two witnesses have different jobs. The first
moves us to a place where U is dense. The second
meets U there. Simply returning the first witness
would leave us without evidence of membership in U.
-/

theorem hull_mono {U V : Set P} (sub : U ⊆ V) :
    hullOpen U ⊆ hullOpen V := by
  intro p h q qp
  obtain ⟨r, hr, rq⟩ := h q qp
  exact ⟨r,sub hr,rq⟩

theorem hull_regular (U : Set P) : RegularOpen (hullOpen U) := by
  refine ⟨hull_open U, ?_⟩
  intro p d q qp
  obtain ⟨r, hr, rq⟩ := d q qp
  obtain ⟨s, hs, sr⟩ := hr r le_rfl
  exact ⟨s,hs,le_trans sr rq⟩

/-!
### 15.3  Exercise. A least regular extension

**Problem.** Prove that the regular open sets are
exactly the fixed points of H. For open U show that H
of U is the least regular open set containing U.

**Difficulty.** ★★★

**Conceptual hint.** Separate the inclusion of U in
its image from the minimality of that image.

**Strategy.** Use regularity for one inclusion in the
fixed-point equation and openness for the other. Apply
monotonicity to a proposed upper bound.

**Solution.** For regular U, local density implies
membership. Thus H of U is contained in U. Section 15.1
gives the reverse inclusion. Conversely a fixed point
is regular by Section 15.2. If a regular V contains U,
monotonicity places H of U inside H of V, which is V.
This last implication holds even for arbitrary U.
For an open input Section 15.1 supplies the remaining
containment. □
-/

theorem regular_iff_fixed (U : Set P) : RegularOpen U ↔ hullOpen U = U := by
  constructor
  · intro h
    exact Set.Subset.antisymm (fun p hp => h.2 p hp) (inside_hull h.1)
  · intro e
    rw [← e]
    exact hull_regular U

theorem least_hull {U V : Set P} (v : RegularOpen V) (sub : U ⊆ V) :
    hullOpen U ⊆ V :=
  fun p hp => v.2 p (hull_mono sub hp)

/-!
### 15.4  Two singleton calculations

**Example 15.4.** In the ordinary natural order the
image under H of the singleton of zero is the entire
order. The image of the singleton of one is empty.

**Proof.** Fix p. Below each q below p there is zero.
Thus the first singleton is dense below every p.
Now suppose the second singleton were dense below p.
We can test density at zero, since zero is below p.
The response would be equal to one and at most zero.
This is impossible. □

In the second calculation the input contains one
and its image contains nothing. This is why the
openness hypothesis was needed when calling H an
extension in Section 15.3.

Think of a density test as a demand to answer every
challenge below the current point. A point of a set
can still fail the test if some stronger point cuts
off every future visit to that set.
-/

theorem singleton_zero_hull : hullOpen ({0} : Set Nat) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p q _
  exact ⟨0,rfl,Nat.zero_le q⟩

theorem singleton_one_hull : hullOpen ({1} : Set Nat) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p h
  obtain ⟨q, hq, q0⟩ := h 0 (Nat.zero_le p)
  have e : q = 1 := hq
  rw [e] at q0
  exact Nat.not_succ_le_zero 0 q0

/-!
### 15.5  Avoidance as a complement

Define the *avoidance* of U to consist of conditions
with no extension in U, counting themselves as extensions.

**Lemma 15.5.** The avoidance of an open set U is regular
open. For arbitrary U this assertion can fail.

**Proof.** Avoidance persists under strengthening by
transitivity. Suppose it holds densely below p but
some q below p belongs to U. Take r below q in the
avoidance set. Openness puts r in U. Then r itself
violates its avoidance test.

For the counterexample take U to be the singleton of
one in the ordinary natural order. One fails avoidance
at itself. Yet below every challenge at one, zero is
available and avoids U, since one cannot be below
zero. Thus avoidance holds densely below one without
holding there. □
-/

def avoidOpen (U : Set P) : Set P := {p | ∀ q, q ≤ p → q ∉ U}

theorem avoid_regular {U : Set P} (down : Downward U) :
    RegularOpen (avoidOpen U) := by
  constructor
  · intro p h q qp r rq
    exact h r (le_trans rq qp)
  · intro p d q qp hit
    obtain ⟨r,hr,rq⟩ := d q qp
    exact hr r le_rfl (down q hit r rq)

theorem avoid_one :
    1 ∉ avoidOpen ({1} : Set Nat) ∧
      1 ∈ hullOpen (avoidOpen ({1} : Set Nat)) := by
  refine ⟨fun h => h 1 le_rfl rfl, ?_⟩
  intro q _
  refine ⟨0, ?_, Nat.zero_le _⟩
  intro r hr eq
  have one : r = 1 := eq
  rw [one] at hr
  exact Nat.not_succ_le_zero 0 hr

/-!
### 15.6  Exercise. Avoiding avoidance

**Problem.** Compute double avoidance for an arbitrary
subset U. Deduce the involution law for regular open sets.

**Difficulty.** ★★★

**Conceptual hint.** The assertion that q avoids U is
the obstruction to finding a response in U below q.

**Strategy.** Start with a point p in the double avoidance
set. Challenge it with q below p and suppose every
possible response fails.

**Solution.** If there were no member of U below q,
then q would avoid U. This contradicts double avoidance
at p. By classical contradiction a response exists,
giving local density below p. Conversely if U is dense
below p, any q below p has an extension in U, excluding
avoidance at q. Hence double avoidance equals H of U.
For regular U the fixed-point equation of Section 15.3
reduces this to U. □

Only the last step uses regularity. The first equality
makes precise how negation is linked to density.
-/

theorem avoid_twice (U : Set P) : avoidOpen (avoidOpen U) = hullOpen U := by
  ext p
  constructor
  · intro h q qp
    by_contra miss
    exact h q qp (fun r rq hr => miss ⟨r,hr,rq⟩)
  · intro d q qp h
    obtain ⟨r,hr,rq⟩ := d q qp
    exact h r rq hr

theorem avoid_involution {U : Set P} (u : RegularOpen U) :
    avoidOpen (avoidOpen U) = U :=
  (avoid_twice U).trans ((regular_iff_fixed U).mp u)

/-!
### 15.7  Conjunction and exclusion

**Proposition 15.7.** Two regular open sets have regular
open intersection. The intersection of any set with its
avoidance is empty.

**Proof.** Downward closure of the intersection follows by
applying the respective rules to a shared point and its
strengthening. If the intersection is dense below p, its
inclusion in the first factor and the least-bound argument
of Section 15.3 put p in that factor. Apply the same
argument to the second factor.

For exclusion, a point common to a set and its avoidance
would witness a forbidden extension of itself. □

Thus intersection can be used without any correction
by H. For the other lattice operation the analogous
claim about ordinary union would be premature. We will
construct the operation first and see a strict example
in Section 15.19.
-/

theorem regular_inter {U V : Set P} (u : RegularOpen U) (v : RegularOpen V) :
    RegularOpen (U ∩ V) := by
  refine ⟨fun p h q e => ⟨u.1 p h.1 q e, v.1 p h.2 q e⟩, ?_⟩
  intro p d
  exact ⟨least_hull u Set.inter_subset_left d,
    least_hull v Set.inter_subset_right d⟩

theorem avoid_meet (U : Set P) : U ∩ avoidOpen U = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro p ⟨h,k⟩
  exact k p le_rfl h

/-!
### 15.8  Exercise. Finding the right join

**Problem.** Define the join of U and V by applying H
to their union. Show that for regular open inputs it is
a regular open least upper bound.

**Difficulty.** ★★★

**Conceptual hint.** An upper bound for both factors
contains their union.

**Strategy.** For each lower comparison first embed the
factor into its own H image. Then use monotonicity.

**Solution.** Regularity follows from Section 15.2.
Each factor lies in its own H image by openness. That
image lies inside the H image of the union by inclusion
of the factor in the union. Conversely, let W be a
regular upper bound. By the two given comparisons it
contains the union. Section 15.3 puts the H image of the
union inside W, as needed. □

Here the leastness comparison is made among regular
open sets. A proposed upper bound in a larger collection
need not satisfy the fixed-point equation used in the proof.
-/

def regJoin (U V : Set P) : Set P := hullOpen (U ∪ V)

theorem join_bounds {U V : Set P} (u : RegularOpen U) (v : RegularOpen V) :
    RegularOpen (regJoin U V) ∧ U ⊆ regJoin U V ∧ V ⊆ regJoin U V := by
  refine ⟨hull_regular _, ?_, ?_⟩
  · exact fun _ hp => hull_mono Set.subset_union_left (inside_hull u.1 hp)
  · exact fun _ hp => hull_mono Set.subset_union_right (inside_hull v.1 hp)

theorem join_least {U V W : Set P} (w : RegularOpen W) (u : U ⊆ W)
    (v : V ⊆ W) : regJoin U V ⊆ W :=
  least_hull w (Set.union_subset u v)

/-!
### 15.9  The bounds and the complement law

**Proposition 15.9.** The join of U with its avoidance
is the whole order. Both the empty set and the whole
order are regular open.

**Proof.** Test density of the union below any p.
At q below p there are two cases. If some r in U lies
below q, use r. Otherwise q avoids U and serves as its
own witness. This proves the join equation.

For the empty set downward closure has no cases. Local
density would give a member by testing at p itself,
which is impossible. For the whole order the required
membership claims hold at every point. □

For regular U, Section 15.5 keeps avoidance in the
same collection, and Section 15.7 supplies the empty
intersection. We have now verified both complement
equations. The union used to compute a join can be
dense without covering every point before applying H.
-/

theorem avoid_join (U : Set P) : regJoin U (avoidOpen U) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p q _
  by_cases h : ∃ r ∈ U, r ≤ q
  · obtain ⟨r,hr,rq⟩ := h
    exact ⟨r,Or.inl hr,rq⟩
  · exact ⟨q, Or.inr (fun r rq hr => h ⟨r,hr,rq⟩), le_rfl⟩

theorem regular_extremes :
    RegularOpen (∅ : Set P) ∧ RegularOpen (Set.univ : Set P) := by
  constructor
  · refine ⟨fun _ h => False.elim h, ?_⟩
    intro p d
    obtain ⟨_,bad,_⟩ := d p le_rfl
    exact False.elim bad
  · exact ⟨fun _ _ _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩

/-!
### 15.10  Distributing a meet over a join

**Theorem 15.10.** For regular open U, intersecting with
U commutes with H. Consequently intersection with U
distributes over binary joins.

**Proof.** Suppose p belongs to U and V is dense below p.
A response r in V below any q below p also belongs to
U by downward closure and transitivity. Thus the
intersection is dense below p.

Conversely, local density of the intersection gives
membership in U by regularity, and local density of V
by monotonicity. This proves the commutation rule.
Apply it to the union of V and W, then distribute
ordinary intersection over ordinary union inside H.
The result is the join of the two intersections. □

This is the distributive law needed for a complemented
bounded distributive lattice. What remains for
completeness is the ability to form bounds of arbitrary
families, including empty ones.
-/

theorem inter_hull {U : Set P} (u : RegularOpen U) (V : Set P) :
    U ∩ hullOpen V = hullOpen (U ∩ V) := by
  apply Set.Subset.antisymm
  · rintro p ⟨h,d⟩ q qp
    obtain ⟨r,hr,rq⟩ := d q qp
    exact ⟨r, ⟨u.1 p h r (le_trans rq qp),hr⟩, rq⟩
  · intro p d
    exact ⟨least_hull u Set.inter_subset_left d,
      hull_mono Set.inter_subset_right d⟩

theorem join_distrib {U : Set P} (u : RegularOpen U) (V W : Set P) :
    U ∩ regJoin V W = regJoin (U ∩ V) (U ∩ W) := by
  unfold regJoin
  rw [inter_hull u, Set.inter_union_distrib_left]

/-!
### 15.11  Exercise. Infima without a size restriction

**Problem.** For a family C of regular opens define
its meet to consist of the points belonging to every
member of C. Prove regularity and the greatest lower
bound property.

**Difficulty.** ★★★

**Conceptual hint.** Given a particular U in C, the
intersection is contained in U.

**Strategy.** Use this one inclusion each time you
need to infer membership in a selected U.

**Solution.** Downward closure follows component by
component. If the intersection is dense below p, its
inclusion in any chosen U and regularity of U imply
that p belongs to U. This holds for every U in C.
Finally, containment of V in the intersection says that
each point of V belongs to every U in C. Changing the
order of these universal tests says exactly that V
is contained in every U in C. □
-/

def regMeetAll (C : Set (Set P)) : Set P := {p | ∀ U ∈ C, p ∈ U}

theorem meet_all_regular {C : Set (Set P)}
    (family : ∀ U ∈ C, RegularOpen U) : RegularOpen (regMeetAll C) := by
  constructor
  · intro p h q qp U hu
    exact (family U hu).1 p (h U hu) q qp
  · intro p d U hu
    exact least_hull (family U hu)
      (show regMeetAll C ⊆ U from fun _ h => h U hu) d

omit [Preorder P] in
theorem meet_all_bound (C : Set (Set P)) (V : Set P) :
    V ⊆ regMeetAll C ↔ ∀ U ∈ C, V ⊆ U :=
  ⟨fun sub U hu _ hp => sub hp U hu, fun sub _ hp U hu => sub U hu hp⟩

/-!
### 15.12  Arbitrary suprema and the empty cases

**Theorem 15.12.** The join of a family of regular opens
is H applied to their union. It lies below a regular V
exactly when each member lies below V. The empty meet is
the whole order. The empty join is empty.

**Proof.** The output is regular by Section 15.2.
Each point of a member U witnesses local density of
the union because every stronger point remains in U.
Thus any upper bound of the proposed join bounds U.
Conversely V containing all members contains their
union, so Section 15.3 gives the comparison.

Membership in an empty intersection requires no tests.
Density of an empty union would yield an index in
the empty family by testing at the base itself. □

Under inclusion these bounds, distributivity and
complements give a complete Boolean algebra.
-/

def regJoinAll (C : Set (Set P)) : Set P :=
  hullOpen {p | ∃ U ∈ C, p ∈ U}

theorem join_all_bound {C : Set (Set P)}
    (family : ∀ U ∈ C, RegularOpen U) {V : Set P} (v : RegularOpen V) :
    regJoinAll C ⊆ V ↔ ∀ U ∈ C, U ⊆ V := by
  constructor
  · intro sub U hu p hp
    apply sub
    intro q qp
    exact ⟨q, ⟨U,hu,(family U hu).1 p hp q qp⟩, le_rfl⟩
  · intro upper
    apply least_hull v
    rintro p ⟨U,hu,hp⟩
    exact upper U hu hp

theorem empty_bounds : regMeetAll (∅ : Set (Set P)) = Set.univ ∧
    regJoinAll (∅ : Set (Set P)) = ∅ := by
  constructor
  · exact Set.eq_univ_of_forall (fun _ _ h => False.elim h)
  · apply Set.eq_empty_of_forall_notMem
    intro p d
    obtain ⟨_,⟨_,bad,_⟩,_⟩ := d p le_rfl
    exact False.elim bad

/-!
### 15.13  How a condition enters the algebra

Associate to p the regularization of the cone of
conditions below p. Call this the *cone value* of p.
Simply taking the cone would leave us with the task of
checking regularity in every preorder.

**Lemma 15.13.** A condition q belongs to the cone
value of p exactly when every r below q is compatible
with p. The cone value is regular and contains p.

**Proof.** At r below q a density witness s belongs to
the cone, so it lies below p, and it also lies below r.
This is the desired compatibility. Conversely a common
strengthening of r and p belongs to the cone and answers
the challenge at r. The proofs use the same point with
the two comparisons in reverse order.

Regularity follows from Section 15.2. For p itself,
any r below p lies in the cone and is a response to
itself. □

The universal quantifier over refinements is essential
to this description of the value. Compatibility at the
base is just one of the tests.
-/

def coneValue (p : P) : Set P := hullOpen {r | r ≤ p}

theorem cone_test (p q : P) :
    q ∈ coneValue p ↔ ∀ r, r ≤ q → Joint r p := by
  constructor
  · intro d r rq
    obtain ⟨s,sp,sr⟩ := d r rq
    exact ⟨s,sr,sp⟩
  · intro h r rq
    obtain ⟨s,sr,sp⟩ := h r rq
    exact ⟨s,sp,sr⟩

theorem cone_basic (p : P) :
    RegularOpen (coneValue p) ∧ p ∈ coneValue p :=
  ⟨hull_regular _, fun r rp => ⟨r,rp,le_rfl⟩⟩

/-!
### 15.14  Exercise. Density of the cone values

**Problem.** Show that a cone value lies inside a
regular open U exactly when its generating point is in
U. Deduce monotonicity of the assignment and density of
its image among nonempty regular open sets.

**Difficulty.** ★★★★

**Conceptual hint.** The generating point belongs to
its own value.

**Strategy.** To prove containment, first check the
unregularized cone. For density start with a member
of the given nonempty U.

**Solution.** Containment gives membership by
Section 15.13. Conversely if p belongs to U, so does
its whole cone by openness. Section 15.3 gives the
inclusion for the cone value. For q below p, openness
puts q in the value of p. Apply the criterion to get
monotonicity. Finally choose p in U. Its cone value
is contained in U and contains p, as required. □
-/

theorem cone_le_iff {U : Set P} (u : RegularOpen U) (p : P) :
    coneValue p ⊆ U ↔ p ∈ U :=
  ⟨fun sub => sub (cone_basic p).2,
    fun hp => least_hull u (fun q qp => u.1 p hp q qp)⟩

theorem cone_mono {p q : P} (qp : q ≤ p) : coneValue q ⊆ coneValue p :=
  (cone_le_iff (cone_basic p).1 q).mpr
    ((cone_basic p).1.1 p (cone_basic p).2 q qp)

theorem cone_dense {U : Set P} (u : RegularOpen U) (ne : U.Nonempty) :
    ∃ p, (coneValue p).Nonempty ∧ coneValue p ⊆ U := by
  obtain ⟨p,hp⟩ := ne
  exact ⟨p, ⟨p,(cone_basic p).2⟩, (cone_le_iff u p).mpr hp⟩

/-!
### 15.15  Compatibility without order reflection

**Theorem 15.15.** Two cone values have a nonempty
intersection exactly when their generators are compatible.

**Proof.** Suppose r lies in both values. The first
cone is dense below r. At r itself choose a response
s below the first generator p. It lies below r, so
we may now challenge the second density statement at
s. Take t below s and below the second generator q.
Transitivity through s puts t below p, giving
compatibility.

Conversely, let r strengthen both generators. It
belongs to its own cone value. By monotonicity
that value is contained in both given values.
Thus r witnesses the nonempty intersection. □

The order of these choices is worth noting. Choosing
one response in each cone independently at r would
give two points below r. The second density test lets
us instead make the later response strengthen the
earlier one.
-/

theorem cone_compatible (p q : P) :
    (coneValue p ∩ coneValue q).Nonempty ↔ Joint p q := by
  constructor
  · rintro ⟨r,h,k⟩
    obtain ⟨s,sp,sr⟩ := h r le_rfl
    obtain ⟨t,tq,ts⟩ := k s sr
    exact ⟨t,le_trans ts sp,tq⟩
  · rintro ⟨r,rp,rq⟩
    exact ⟨r,cone_mono rp (cone_basic r).2,
      cone_mono rq (cone_basic r).2⟩

/-!
### 15.16  Exercise. When is the order reflected?

**Problem.** Call P *separative* if whenever q fails
to strengthen p, some r below q is incompatible with p.
Prove that this is equivalent to reflection of order
by the cone value assignment.

**Difficulty.** ★★★★

**Conceptual hint.** Compare separativity to the
universal compatibility test of Section 15.13.

**Strategy.** For the reverse implication, negate the
existence of the separating witness and derive the
forbidden comparison.

**Solution.** Suppose the value of q lies inside that
of p. Then q is in the value of p. No extension of q
can separate it from p, so separativity gives the
comparison. Conversely, if separation fails for q and p,
every extension of q is compatible with p. This places
q in the value of p. Section 15.14 now gives inclusion
of values, so order reflection gives the original
comparison, a contradiction. □
-/

def SeparativeOrder (P : Type) [Preorder P] : Prop :=
  ∀ p q : P, ¬ q ≤ p → ∃ r, r ≤ q ∧ ¬ Joint r p

theorem cone_reflects : SeparativeOrder P ↔
    ∀ p q : P, coneValue q ⊆ coneValue p → q ≤ p := by
  constructor
  · intro sep p q sub
    by_contra miss
    obtain ⟨r,rq,bad⟩ := sep p q miss
    exact bad ((cone_test p q).mp (sub (cone_basic q).2) r rq)
  · intro reflect p q miss
    by_contra no
    apply miss
    apply reflect
    apply (cone_le_iff (cone_basic p).1 q).mpr
    apply (cone_test p q).mpr
    intro r rq
    exact Classical.byContradiction fun bad => no ⟨r,rq,bad⟩

/-!
### 15.17  What can collapse

**Example 15.17.** In the ordinary natural order every
cone value is the whole order. This preorder fails
separativity.

**Proof.** Fix p and challenge the cone below p with
any refinement of any starting point. Zero lies below
both p and the challenge. This proves membership at
every starting point. Now the value of one is contained
in the value of zero. If the order were separative,
Section 15.16 would imply that one is below zero. □

The distinction between two preservation statements
is now visible. Section 15.15 concerns compatibility,
while Section 15.16 concerns the order relation itself.
Checking only the former would fail to detect the loss
of order information in this example.

When using the phrase *Boolean completion* here, we
retain the map of conditions along with its regular
open algebra. We will not assume that distinct
conditions have distinct images.
-/

theorem natural_collapse (p : Nat) : coneValue p = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q r _
  exact ⟨0,Nat.zero_le _,Nat.zero_le _⟩

theorem natural_not_separative : ¬ SeparativeOrder Nat := by
  intro sep
  apply Nat.not_succ_le_zero 0
  apply cone_reflects.mp sep
  rw [natural_collapse, natural_collapse]

/-!
### 15.18  Generating every regular open value

**Proposition 15.18.** Each regular open U is the join
of the cone values of its members.

**Proof.** A cone value belonging to this family lies
inside U by Section 15.14. Thus the union is contained
in U. Since U is regular, its containment of the
regularized union follows from Section 15.3.

Conversely fix p in U. For any q below p, openness
puts q in U. Its cone value is therefore among those
being joined. This value contains q by Section 15.13.
The point q itself answers the challenge, so p belongs
to the regularized union. □

For clarity, the final declaration states regularity
of an arbitrary family join directly by applying
Section 15.2. This observation also applies when some
inputs are not regular. The least upper bound argument
of Section 15.12 was for regular inputs.
-/

theorem regular_generated {U : Set P} (u : RegularOpen U) :
    regJoinAll {V | ∃ p ∈ U, V = coneValue p} = U := by
  apply Set.Subset.antisymm
  · apply least_hull u
    rintro r ⟨_, ⟨p,hp,rfl⟩, hr⟩
    exact (cone_le_iff u p).mpr hp hr
  · intro p hp q qp
    have hq := u.1 p hp q qp
    exact ⟨q, ⟨coneValue q, ⟨q,hq,rfl⟩, (cone_basic q).2⟩, le_rfl⟩

theorem join_all_regular (C : Set (Set P)) : RegularOpen (regJoinAll C) :=
  hull_regular _

/-!
### 15.19  A join larger than the union

**Example 15.19.** In the cell order of Section 9.46
the whole cell is in the join of the cone values of the
two points, yet in neither value.

**Proof.** Membership in a point value forces every bit
c in the cell to equal that point. Indeed the singleton
of c refines the cell. By Section 15.13 it has a common
refinement with the given point. A bit in that nonempty
refinement must equal both bits. The converse follows
from monotonicity and self-membership.

Thus the whole cell misses each value by its opposite
bit. But below any cell choose a bit it contains.
The singleton of that bit refines the cell and belongs
to one of the two values. This proves local density of
the union at the whole cell. □
-/

theorem cell_cone (b : Bool) (x : Cell) :
    x ∈ coneValue (point b) ↔ x ≤ point b := by
  constructor
  · intro h c hc
    have cx : point c ≤ x := by
      intro d hd
      rwa [show d = c from hd]
    obtain ⟨y,yc,yb⟩ := (cone_test _ _).mp h _ cx
    obtain ⟨d,hd⟩ := y.property
    have e : d = c := yc hd
    exact e ▸ (show d ∈ (point b).val from yb hd)
  · exact fun h => cone_mono h (cone_basic x).2

theorem union_gap :
    whole ∉ coneValue (point false) ∪ coneValue (point true) ∧
    whole ∈ regJoin (coneValue (point false)) (coneValue (point true)) := by
  constructor
  · rintro (l | r)
    · exact Bool.false_ne_true
        (show true = false from (cell_cone _ _).mp l (Set.mem_univ true)).symm
    · exact Bool.false_ne_true ((cell_cone _ _).mp r (Set.mem_univ false))
  · intro x _
    obtain ⟨b,hb⟩ := x.property
    have bx : point b ≤ x := by
      intro c hc
      rwa [show c = b from hc]
    refine ⟨point b, ?_, bx⟩
    cases b
    · exact Or.inl (cone_basic _).2
    · exact Or.inr (cone_basic _).2

/-!
### 15.20  From formulas to values

Fix a collection T of names and an assignment v. The
*Boolean value* of a formula is the set of conditions
forcing it with these parameters. In particular the
atomic cases use the membership and equality relations
of Chapter 8. This construction keeps track of the
domain of quantification.

**Theorem 15.20.** Each Boolean value is regular open.
A condition forces the formula precisely when its cone
value is contained in the Boolean value.

**Proof.** Section 9.7 gives downward closure of the
forcing set. Section 9.21
gives membership of every point below which the set
is dense. These are the two parts of regularity. Apply
Section 15.14 to this regular set and reverse the
equivalence. □

Neither enumerability nor existence of a generic filter
enters this calculation. Those hypotheses will return
when we compare values with truth after evaluation.
-/

def truthOpen (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) : Set P := {p | forcesFormula T f v p}

theorem truth_regular (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) : RegularOpen (truthOpen T f v) :=
  ⟨fun _ h _ e => formula_persistent T f v h e, formula_closure T f v⟩

theorem boolean_test (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T f v p ↔ coneValue p ⊆ truthOpen T f v :=
  (cone_le_iff (truth_regular T f v) p).symm

/-!
### 15.21  Exercise. Three connective laws

**Problem.** Identify the Boolean values of conjunction,
negation and disjunction in terms of the component
values. Use the derived disjunction of Chapter 9.

**Difficulty.** ★★★

**Conceptual hint.** At a single condition, the test
for negation excludes every positive refinement.

**Strategy.** Use set extensionality, the recursive
equations and the density criterion for disjunction.

**Solution.** At p, forcing a conjunction requires
both forcing tests, giving intersection. Negation
requires refutation of the inner formula, so the set
is its avoidance. Finally Section 9.44
says that below p the refinements forcing one of the
two formulas are dense. This is H applied to the
union of the two values, exactly their join. □

The correction from union to join is the operation
examined in Section 15.19.
-/

theorem truth_connectives (T : Set (NameTree P)) (f g : Formula)
    (v : Nat → NameTree P) :
    truthOpen T (.both f g) v = truthOpen T f v ∩ truthOpen T g v ∧
    truthOpen T (.neg f) v = avoidOpen (truthOpen T f v) ∧
    truthOpen T (eitherF f g) v = regJoin (truthOpen T f v)
      (truthOpen T g v) := by
  refine ⟨?_, ?_, ?_⟩
  · ext p
    change forcesFormula T (.both f g) v p ↔ _
    rw [forcesFormula]
    rfl
  · ext p
    change forcesFormula T (.neg f) v p ↔ _
    rw [forcesFormula]
    rfl
  · exact Set.ext (force_either T f g v)

/-!
### 15.22  The existential quantifier is a join

Use the family of Boolean values of the body obtained
by assigning each name in T to the bound index. Other
indices retain their previous assignments.

**Theorem 15.22.** The Boolean value of the existential
formula equals the join of the instance family.

**Proof.** Test the equality at p. The forcing clause
asks for a refinement r and a witnessing name after
each challenge q below p. Put the value of the body
at that name into the instance family. It contains r,
so r witnesses local density of the union.

Conversely, an answer in the union gives a member of
the family containing r. Unpack its representation by
a name in T. That name and r are just the witnesses
required by the forcing clause. □

The witness name is chosen after the challenge. This
proof never interchanges those quantifiers.
-/

def instanceFamily (T : Set (NameTree P)) (i : Nat)
    (f : Formula) (v : Nat → NameTree P) : Set (Set P) :=
  {U | ∃ t ∈ T, U = truthOpen T f (assign v i t)}

theorem truth_existential (T : Set (NameTree P)) (i : Nat)
    (f : Formula) (v : Nat → NameTree P) :
    truthOpen T (.someAt i f) v = regJoinAll (instanceFamily T i f v) := by
  ext p
  change forcesFormula T (.someAt i f) v p ↔ _
  rw [forcesFormula]
  constructor
  · intro d q qp
    obtain ⟨r,⟨t,ht,h⟩,rq⟩ := d q qp
    exact ⟨r,⟨_,⟨t,ht,rfl⟩,h⟩,rq⟩
  · intro d q qp
    obtain ⟨r,⟨_,⟨t,ht,rfl⟩,h⟩,rq⟩ := d q qp
    exact ⟨r,⟨t,ht,h⟩,rq⟩

/-!
### 15.23  Exercise. The universal and the empty family

**Problem.** Identify the value of a universal formula.
Compute both quantified values when T is empty.

**Difficulty.** ★★★

**Conceptual hint.** Membership in a family meet
requires membership in every represented value.

**Strategy.** Translate the universal forcing
criterion in both directions. Check what it takes
to belong to the instance family for empty T.

**Solution.** Forcing the universal gives each instance,
hence membership in any family member by unpacking its
witness. Conversely, for a given name use the member
it represents. This supplies every instance and so the
universal formula. For empty T a member of the family
would give a name in the empty collection. Thus the
family is empty. The universal value is the whole order
and the existential value is empty by Section 15.12. □

These are statements about the forcing recursion with
an assignment in the ambient type.
-/

theorem truth_universal (T : Set (NameTree P)) (i : Nat)
    (f : Formula) (v : Nat → NameTree P) :
    truthOpen T (everyF i f) v = regMeetAll (instanceFamily T i f v) := by
  ext p
  change forcesFormula T (everyF i f) v p ↔ _
  rw [force_every]
  constructor
  · rintro h _ ⟨t,ht,rfl⟩
    exact h t ht
  · exact fun h t ht => h _ ⟨t,ht,rfl⟩

theorem empty_quantifiers (i : Nat) (f : Formula) (v : Nat → NameTree P) :
    truthOpen ∅ (everyF i f) v = Set.univ ∧
    truthOpen ∅ (.someAt i f) v = ∅ := by
  have e : instanceFamily ∅ i f v = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro U ⟨_,bad,_⟩
    exact False.elim bad
  rw [truth_universal,truth_existential,e]
  exact empty_bounds

/-!
### 15.24  What a filter can detect

**Proposition 15.24.** A filter meets the intersection
of two open sets exactly when it meets each one. If it
meets the union of an open set and its avoidance, then
it meets the avoidance exactly when it misses the set.

**Proof.** A common hit gives two hits. Conversely
refine the two accepted witnesses jointly in the filter.
Openness on both sides puts the result in the intersection.

Hits on the set and its avoidance would yield a common
strengthening. It stays in the set by openness, contrary
to avoidance at the other witness. Conversely a hit on
the given union must be on the avoidance side if the
filter misses the set. □

The last implication has a hypothesis about the actual
filter. The join equation alone is a statement inside
the algebra.
-/

theorem hit_inter (filter : ForcingFilter A) {U V : Set P}
    (u : Downward U) (v : Downward V) :
    Meets A (U ∩ V) ↔ Meets A U ∧ Meets A V := by
  constructor
  · rintro ⟨p,hp,x,y⟩
    exact ⟨⟨p,hp,x⟩,⟨p,hp,y⟩⟩
  · rintro ⟨⟨p,hp,x⟩,⟨q,hq,y⟩⟩
    obtain ⟨r,hr,rp,rq⟩ := filter.2.2 _ _ hp hq
    exact ⟨r,hr,u p x r rp,v q y r rq⟩

theorem hit_avoid {U : Set P} (d : Downward U)
    (filter : ForcingFilter A) (hit : Meets A (U ∪ avoidOpen U)) :
    Meets A (avoidOpen U) ↔ ¬ Meets A U := by
  constructor
  · rintro ⟨p,hp,h⟩ ⟨q,hq,k⟩
    obtain ⟨r,rp,rq⟩ := filter_joint filter hp hq
    exact h r rp (d q k r rq)
  · intro no
    obtain ⟨p,hp,left | right⟩ := hit
    · exact False.elim (no ⟨p,hp,left⟩)
    · exact ⟨p,hp,right⟩

/-!
### 15.25  Exercise. Reading an arbitrary join

**Problem.** Let C consist of regular opens and A be
generic for a catalogue containing, for each p in their
join, the escape set at p of their union. Show that A
meets the join exactly when it meets a member of C.

**Difficulty.** ★★★★★

**Conceptual hint.** At an accepted point of the join
the union is locally dense.

**Strategy.** Use Section 5.2 to invoke genericity,
then Section 5.3 to remove the escape alternative.

**Solution.** Given an accepted p in the join, the
local density of the union there makes its listed
escape set dense. Obtain a hit. Since A contains p
it must meet the union. Unpack that hit to obtain a
member of C and a hit on it. Conversely the join is
regular and contains itself. The bound criterion in
Section 15.12 therefore puts every member inside it.
Keep the given hit on that member. □
-/

theorem hit_join_all {C : Set (Set P)} (family : ∀ U ∈ C, RegularOpen U)
    {S : Set (Set P)} (gen : RelativeGeneric A S)
    (tests : ∀ p ∈ regJoinAll C,
      EscapeSet p {q | ∃ U ∈ C, q ∈ U} ∈ S) :
    Meets A (regJoinAll C) ↔ ∃ U ∈ C, Meets A U := by
  constructor
  · rintro ⟨p,hp,d⟩
    let V := {q | ∃ U ∈ C, q ∈ U}
    have visit := gen.2 _ (tests p d) ((escape_test p V).mpr d)
    obtain ⟨q,hq,U,hu,h⟩ := (no_escape gen.1 hp V).mp visit
    exact ⟨U,hu,q,hq,h⟩
  · rintro ⟨U,hu,p,hp,h⟩
    have le := (join_all_bound family (join_all_regular C)).mp
      (Set.Subset.refl _)
    exact ⟨p,hp,le U hu h⟩

/-!
### 15.26  Top value and truth in every prepared reading

**Theorem 15.26.** Assume uniform supply as in
Section 9.37 and an assignment in T. Containment of
the cone value of p in the value of a formula is
equivalent to truth in every reading through p with
atomic genericity and uniform truth. The value is the
whole order exactly when the formula holds in every
such reading without prescribing p.

**Proof.** Combine Section 15.20 with Section 9.38
for the first assertion. For the second, given a
reading choose an accepted p by nonemptiness. Its
cone value lies inside the whole order. Apply the
first assertion. Conversely, validity in every reading
in particular gives validity in those through any
fixed p. Section 9.38 puts p in the value. This holds
for every p. □
-/

theorem boolean_semantics (supply : UniformSupply T)
    {v : Nat → NameTree P} (hv : OnDomain T v) (f : Formula) (p : P) :
    coneValue p ⊆ truthOpen T f v ↔
      ∀ B, RelativeGeneric B (AtomicTests T) →
        UniformTruth T B → B p → TrueAt T B f v :=
  (boolean_test T f v p).symm.trans (uniform_semantics supply hv f p)

theorem boolean_validity (supply : UniformSupply T)
    {v : Nat → NameTree P} (hv : OnDomain T v) (f : Formula) :
    truthOpen T f v = Set.univ ↔
      ∀ B, RelativeGeneric B (AtomicTests T) →
        UniformTruth T B → TrueAt T B f v := by
  constructor
  · intro all B gen truth
    obtain ⟨p,hp⟩ := gen.1.1
    have sub : coneValue p ⊆ truthOpen T f v := by
      rw [all]
      exact Set.subset_univ _
    exact (boolean_semantics supply hv f p).mp sub B gen truth hp
  · intro valid
    apply Set.eq_univ_of_forall
    intro p
    exact (uniform_semantics supply hv f p).mpr
      (fun B gen truth _ => valid B gen truth)

/-!
## 16. Relative consistency

### 16.1  What exactly would count as a model?

A condition can force many formulas. Turning this fact
into a statement about consistency requires a language,
a class of interpretations and a choice of proof rules.
We will keep these three ingredients separate.

Use the formulas of Chapter 9. A *theory* is a set of
formulas. We allow free indices. An assignment ranges
in M when every entry belongs to M, as in Section 10.29.
A theory holds at an assignment if each member evaluates
to true there. A *reading* of a theory is a nonempty
domain M of sets realizing it at every assignment ranging
in M. Equality and membership have their actual meanings
on M. Transitivity is a further property when specified.

**Lemma 16.1.** A reading of a theory also realizes
every subtheory.

**Proof.** Keep the same domain and nonemptiness witness.
Given an assignment and a required formula of the smaller
theory, transport membership along the inclusion and
apply the original realization. □

The restriction to domains of actual sets matters.
Satisfiability here is an existence claim in the
mathematics in which we carry out the construction.
-/

def HoldsAll (M : Domain) (a : Nat → ZFSet.{0}) (Γ : Set Formula) : Prop :=
  ∀ f ∈ Γ, evaluateFormula M f a

def Realizes (M : Domain) (Γ : Set Formula) : Prop :=
  M.Nonempty ∧ ∀ a, ParametersIn M a → HoldsAll M a Γ

def HasReading (Γ : Set Formula) : Prop := ∃ M, Realizes M Γ

theorem realized_smaller {M : Domain} {Γ Δ : Set Formula}
    (model : Realizes M Γ) (sub : Δ ⊆ Γ) : Realizes M Δ :=
  ⟨model.1, fun a ha f hf => model.2 a ha f (sub hf)⟩

/-!
### 16.2  An impossible conclusion

Take as a contradiction the formula denying equality
of register zero with itself. Say that a theory
*semantically entails* f when in every domain and at
every assignment ranging there, truth of the theory
at that assignment implies truth of f there.

In testing entailment we fix one assignment at a time.
In testing realization we ask that a domain satisfy
its theory under all its assignments.

**Lemma 16.2.** A theory with a reading cannot
semantically entail the chosen contradiction.

**Proof.** The contradiction evaluates to the denial
of a reflexive equality and hence fails at any assignment.
Choose x from the nonempty reading and use the constant
assignment with value x. It ranges in the domain, so
every hypothesis holds there by realization. An entailment
of the contradiction would now give the impossible
denial at that very assignment. □

The constant assignment is the place to look for the
use of nonemptiness. Merely quantifying over all
assignments would not supply one for the final test.
-/

def crashF : Formula := .neg (.equal 0 0)

def SemEntails (Γ : Set Formula) (f : Formula) : Prop :=
  ∀ M a, ParametersIn M a → HoldsAll M a Γ → evaluateFormula M f a

theorem crash_false (M : Domain) (a : Nat → ZFSet.{0}) :
    ¬ evaluateFormula M crashF a := fun h => h rfl

theorem no_false_reading {Γ : Set Formula} (h : HasReading Γ) :
    ¬ SemEntails Γ crashF := by
  obtain ⟨M,ne,all⟩ := h
  obtain ⟨x,hx⟩ := ne
  let a := fun _ : Nat => x
  have ha : ParametersIn M a := fun _ => hx
  exact fun bad => crash_false M a (bad M a ha (all a ha))

/-!
### 16.3  Exercise. Soundness is a hypothesis

**Problem.** A proof system relates theories to formulas.
Call it sound for these readings if each derivable
formula is semantically entailed. Define consistency
as absence of a derivation of the contradiction.
Prove consistency from a reading under soundness, and
test what happens if every formula is declared derivable.

**Difficulty.** ★★★

**Conceptual hint.** Use the constant assignment of
Section 16.2 through its conclusion.

**Strategy.** For the negative test keep the theory
empty. Use one object as the entire domain.

**Solution.** A derivation of contradiction in a sound
system would give semantic entailment, excluded by
Section 16.2. For the other system the singleton of
the empty set realizes the empty theory, since there
are no hypotheses to test. Nonetheless contradiction
is derivable by the definition of this system. □
-/

abbrev ProofSystem := Set Formula → Formula → Prop

def SoundRules (R : ProofSystem) : Prop :=
  ∀ Γ f, R Γ f → SemEntails Γ f

def ConsistentFor (R : ProofSystem) (Γ : Set Formula) : Prop :=
  ¬ R Γ crashF

theorem model_consistent {R : ProofSystem} (sound : SoundRules R)
    {Γ : Set Formula} (h : HasReading Γ) : ConsistentFor R Γ :=
  fun proof => no_false_reading h (sound Γ crashF proof)

theorem unsound_example :
    HasReading ∅ ∧ ¬ ConsistentFor (fun _ _ => True) ∅ := by
  refine ⟨⟨{∅}, ⟨∅,rfl⟩, ?_⟩, fun h => h trivial⟩
  intro a ha f hf
  exact False.elim hf

/-!
### 16.4  Discharging a denial

Before applying the general result we build a concrete
sound calculus. We will use contexts that are sets of
hypotheses and record the semantic facts required by
its rules.

**Lemma 16.4.** Truth of a context with f inserted
amounts to truth of f together with truth of the old
context. If adding the denial of f semantically entails
contradiction, the original context entails f.

**Proof.** Apply truth of the enlarged context to its
new member, then separately to every old member. In
reverse, handle a given member by the two alternatives
for belonging to an insertion.

Now fix a domain and a ranging assignment satisfying
the old context. If f failed, the insertion criterion
would give truth of the enlarged context. Its supposed
consequence contradicts Section 16.2. Conclude f by
classical contradiction. □
-/

theorem context_insert (M : Domain) (a : Nat → ZFSet.{0})
    (Γ : Set Formula) (f : Formula) :
    HoldsAll M a (insert f Γ) ↔ evaluateFormula M f a ∧ HoldsAll M a Γ := by
  constructor
  · intro h
    exact ⟨h f (Or.inl rfl), fun g hg => h g (Or.inr hg)⟩
  · rintro ⟨h,all⟩ g (rfl | hg)
    · exact h
    · exact all g hg

theorem discharge_denial {Γ : Set Formula} {f : Formula}
    (d : SemEntails (insert (.neg f) Γ) crashF) : SemEntails Γ f := by
  intro M a ha all
  by_contra miss
  exact crash_false M a
    (d M a ha ((context_insert _ _ _ _).mpr ⟨miss,all⟩))

/-!
### 16.5  Exercise. Changing an unused register

**Problem.** Show that reassigning a register to an
element of M preserves the range condition. Show also
that evaluation of a formula is unchanged if the
register is not free in it.

**Difficulty.** ★★★

**Conceptual hint.** The first result concerns every
entry. The second requires agreement only on free ones.

**Strategy.** Apply Section 9.2 at each lookup and
Section 9.25 to the formula.

**Solution.** At the updated index the value is the
chosen member of M. Every different index retains its
previous value in M. For evaluation, each free index
differs from the updated index, since equality would
contradict the freshness assumption. Thus all required
lookups agree and locality gives the equivalence.
The evaluation argument itself uses no range assumption
on the new value. □
-/

theorem update_range {M : Domain} {a : Nat → ZFSet.{0}}
    (ha : ParametersIn M a) {x : ZFSet.{0}} (hx : x ∈ M) (i : Nat) :
    ParametersIn M (assign a i x) := by
  intro j
  by_cases e : j = i
  · subst j
    rw [assigned]
    exact hx
  · rw [unassigned _ _ e]
    exact ha j

theorem unused_register (M : Domain) (a : Nat → ZFSet.{0})
    {i : Nat} {f : Formula} (fresh : ¬ Free i f) (x : ZFSet.{0}) :
    evaluateFormula M f (assign a i x) ↔ evaluateFormula M f a := by
  apply evaluation_agrees
  intro k hk
  apply unassigned
  rintro rfl
  exact fresh hk

/-!
### 16.6  A witness and a local assumption

**Lemma 16.6.** From entailment of f infer its
existential binding at i. To use an existential, suppose
its body as an extra hypothesis and derive g, requiring
i to be free in neither g nor any original hypothesis.

**Proof.** For introduction choose the current entry.
Updating it to itself preserves every lookup by
Section 9.2. For elimination, evaluate the existential
to obtain a witness x. Assign it at i. Section 16.5
keeps the assignment in range and preserves each old
hypothesis. Use the body at this assignment, add it
by Section 16.4 and infer g. Freshness transports the
result back to the original assignment. □
-/

theorem witness_here {Γ : Set Formula} {f : Formula}
    (i : Nat) (d : SemEntails Γ f) : SemEntails Γ (.someAt i f) := by
  intro M a ha h
  refine ⟨a i, ha i, ?_⟩
  have e : assign a i (a i) = a := by
    funext j
    by_cases b : j = i
    · subst j
      exact assigned _ _ _
    · exact unassigned _ _ b
  rw [e]
  exact d M a ha h

theorem witness_cases {Γ : Set Formula} {i : Nat} {f g : Formula}
    (side : ∀ t ∈ Γ, ¬ Free i t) (fresh : ¬ Free i g)
    (d : SemEntails Γ (.someAt i f)) (branch : SemEntails (insert f Γ) g) :
    SemEntails Γ g := by
  intro M a ha h
  obtain ⟨x,hx,body⟩ := d M a ha h
  apply (unused_register M a fresh x).mp
  apply branch M _ (update_range ha hx i)
  apply (context_insert _ _ _ _).mpr
  exact ⟨body, fun t ht => (unused_register M a (side t ht) x).mpr (h t ht)⟩

/-!
### 16.7  The proof rules as finite trees

**Definition 16.7.** A derivation is built by the
following constructors. A hypothesis may be cited,
and equality of a register to itself needs no premises.
We can pair two derivations in one context and project
either component of a conjunction. A formula and its
denial give the chosen contradiction. We can conclude
a formula by deriving contradiction after inserting
its denial.

The final two rules are the witness rules of
Section 16.6. Introduction binds the register as it
stands. Elimination has two premises, one proving
existence and one using the body. The restrictions on
free registers are part of the rule itself.

This small calculus is useful for checking the passage
from a semantic calculation to a claim about actual
derivations. We do not assume completeness of the
calculus for arbitrary theories.
-/

inductive ReadingProof : ProofSystem where
  | given {Γ f} : f ∈ Γ → ReadingProof Γ f
  | same {Γ} (i : Nat) : ReadingProof Γ (.equal i i)
  | pair {Γ f g} : ReadingProof Γ f → ReadingProof Γ g →
      ReadingProof Γ (.both f g)
  | takeL {Γ f g} : ReadingProof Γ (.both f g) → ReadingProof Γ f
  | takeR {Γ f g} : ReadingProof Γ (.both f g) → ReadingProof Γ g
  | clash {Γ f} : ReadingProof Γ f → ReadingProof Γ (.neg f) →
      ReadingProof Γ crashF
  | classicalStep {Γ f} : ReadingProof (insert (.neg f) Γ) crashF →
      ReadingProof Γ f
  | introduce {Γ f} (i : Nat) : ReadingProof Γ f →
      ReadingProof Γ (.someAt i f)
  | useWitness {Γ i f g} : (∀ t ∈ Γ, ¬ Free i t) → (¬ Free i g) →
      ReadingProof Γ (.someAt i f) → ReadingProof (insert f Γ) g →
      ReadingProof Γ g

/-!
### 16.8  Soundness by induction on a derivation

**Theorem 16.8.** Every derivation in Section 16.7
gives semantic entailment.

**Proof.** Induct on the final rule. A hypothesis
is true by the context assumption. Register equality
uses reflexivity. For a conjunction combine the
two inductive conclusions at the same domain and assignment.
For either projection select the requested component
of the conjunction obtained by induction.

In a clash, the two inductive conclusions give an
assertion and its denial at the same assignment.
Eliminate the contradiction. For the classical rule
use Section 16.4 on the induction result for the
enlarged context.

Introduction applies the first argument of Section 16.6.
For elimination, the two induction results have different
contexts. Pass both, together with the freshness proofs,
to the second argument of Section 16.6. This exhausts
the constructors. □
-/

theorem reading_sound : SoundRules ReadingProof := by
  intro Γ f d
  induction d with
  | given h => exact fun _ _ _ all => all _ h
  | same _ => exact fun _ _ _ _ => rfl
  | pair _ _ l r => exact fun M a h t => ⟨l M a h t,r M a h t⟩
  | takeL _ ih => exact fun M a h t => (ih M a h t).1
  | takeR _ ih => exact fun M a h t => (ih M a h t).2
  | clash _ _ yes no =>
    exact fun M a h t => False.elim (no M a h t (yes M a h t))
  | classicalStep _ ih => exact discharge_denial ih
  | introduce i _ ih => exact witness_here i ih
  | useWitness side fresh _ _ existsIH branchIH =>
    exact witness_cases side fresh existsIH branchIH

/-!
### 16.9  Exercise. Test the calculus

**Problem.** Derive an existential binding at i of the
conjunction of two reflexive equalities at i and j
from no assumptions. Show that a context containing
a formula and its denial is inconsistent. Finally,
prove consistency of the empty context.

**Difficulty.** ★★★

**Conceptual hint.** The first two questions ask for
proof objects. The last asks for an obstruction to one.

**Strategy.** Build from the constructors for equality
and hypotheses. For consistency use the model already
constructed in Section 16.3.

**Solution.** Pair the two reflexivity derivations,
then introduce the existential at i. No index
inequality is needed. Given opposite hypotheses, cite
each by the assumption rule and apply the clash rule.
The resulting proof contradicts consistency. Finally
the singleton domain in Section 16.3 realizes the empty
context. Apply its soundness criterion using Section 16.8. □
-/

theorem proof_example (i j : Nat) :
    ReadingProof ∅ (.someAt i (.both (.equal i i) (.equal j j))) :=
  .introduce i (.pair (.same i) (.same j))

theorem proof_contradiction {Γ : Set Formula} {f : Formula}
    (yes : f ∈ Γ) (no : Formula.neg f ∈ Γ) :
    ¬ ConsistentFor ReadingProof Γ :=
  fun consistent => consistent (.clash (.given yes) (.given no))

theorem empty_consistent : ConsistentFor ReadingProof ∅ :=
  model_consistent reading_sound unsound_example.1

/-!
### 16.10  Two ways to quantify over assignments

For a selector B and collection T, we want to test
all assignments with entries in the value domain.
Forcing takes assignments of names instead.

**Lemma 16.10.** A theory holds at all assignments
ranging in the value domain exactly when, for all
assignments of names in T, every member is true after
evaluation under B.

**Proof.** Each evaluated assignment ranges in the
value domain. At index i the original name at i and
its membership in T supply the witnesses. Thus a test
on all value assignments applies in particular to
these assignments.

Conversely, given an assignment of values, use the
parameter lifting lemma of Section 10.29 to obtain
a name in T for each entry. The evaluated assignment
equals the given one. Apply the test on name assignments
to the chosen representatives. □

We require neither uniqueness of representatives nor
a selector meeting a particular dense set in this step.
-/

omit [Preorder P] in
theorem values_in_range {v : Nat → NameTree P} (hv : OnDomain T v)
    (B : P → Prop) : ParametersIn (valueDomain B T) (value B ∘ v) :=
  fun i => ⟨v i,hv i,rfl⟩

omit [Preorder P] in
theorem read_all_iff (B : P → Prop) (Γ : Set Formula) :
    (∀ a, ParametersIn (valueDomain B T) a →
      HoldsAll (valueDomain B T) a Γ) ↔
    ∀ v, OnDomain T v → ∀ f ∈ Γ, TrueAt T B f v := by
  constructor
  · exact fun h _ hv => h _ (values_in_range hv B)
  · intro h a ha
    obtain ⟨v,hv,rfl⟩ := lift_parameters ha
    exact h v hv

/-!
### 16.11  A reading from a single accepted condition

Say that p *forces a theory* over T when it forces
each member for every assignment of names in T.
This definition requires the same p throughout.

**Theorem 16.11.** Suppose T is nonempty, p forces the
theory, and a selector A accepts p and satisfies uniform
truth for T. Then the value domain realizes the theory.

**Proof.** A name in T gives a value in the domain,
proving nonemptiness. Apply Section 16.10. Fix a name
assignment in T and a formula in the theory. The
condition p forces that formula at this assignment
and A accepts p. Together these data witness the
forcing side of the uniform truth equivalence. Its
forward implication proves the required evaluation. □

The filter and genericity requirements in earlier
constructions explain how to obtain selectors with
the necessary truth property. The present implication
uses only the property and acceptance of p.
-/

def ForcesTheory (T : Set (NameTree P)) (p : P) (Γ : Set Formula) : Prop :=
  ∀ f ∈ Γ, ∀ v, OnDomain T v → forcesFormula T f v p

theorem realized_at {Γ : Set Formula} (ne : T.Nonempty)
    (d : ForcesTheory T p Γ) (truth : UniformTruth T A) (hp : A p) :
    Realizes (valueDomain A T) Γ := by
  obtain ⟨t,ht⟩ := ne
  refine ⟨⟨value A t,t,ht,rfl⟩, (read_all_iff A Γ).mpr ?_⟩
  intro v hv f hf
  exact (truth f v hv).mp ⟨p,hp,d f hf v hv⟩

/-!
### 16.12  Exercise. One reading or all readings

**Problem.** Assume T is nonempty and has uniform
supply. Characterize forcing a theory at p by realization
in all the prepared readings through p. Deduce consistency
for any sound proof system.

**Difficulty.** ★★★★

**Conceptual hint.** Uniform supply includes a filter
through p. Keep it fixed for the consistency step.

**Strategy.** Use Section 16.11 forward. To reverse
the implication apply Section 9.38 formula by formula.

**Solution.** In any indicated reading, acceptance of p
and uniform truth give realization. Conversely fix a
member and a name assignment. Its evaluated assignment
ranges in each reading by Section 16.10. Realization
gives truth there, so Section 9.38 gives forcing.
For consistency select one filter through p by supply,
obtain its reading and use Section 16.3. □
-/

theorem theory_criterion {Γ : Set Formula} (ne : T.Nonempty)
    (supply : UniformSupply T) :
    ForcesTheory T p Γ ↔
      ∀ B, RelativeGeneric B (AtomicTests T) → UniformTruth T B →
        B p → Realizes (valueDomain B T) Γ := by
  constructor
  · exact fun d _ _ truth hp => realized_at ne d truth hp
  · intro models f hf v hv
    apply (uniform_semantics supply hv f p).mpr
    intro B gen truth hp
    exact (models B gen truth hp).2 _ (values_in_range hv B) f hf

theorem theory_consistent {R : ProofSystem} (sound : SoundRules R)
    {Γ : Set Formula} (ne : T.Nonempty) (supply : UniformSupply T)
    (d : ForcesTheory T p Γ) : ConsistentFor R Γ := by
  obtain ⟨B,_,truth,hp⟩ := supply p
  exact model_consistent sound ⟨_,realized_at ne d truth hp⟩

/-!
### 16.13  Proofs inherit the forcing bound

**Proposition 16.13.** If p forces a theory in the
setting of Section 16.12 then it forces every consequence
derivable in a sound system at every assignment in T.
For a closed range of names with encodable indices, an
index in hand and encodable conditions, forcing the
theory already yields consistency for such a system.

**Proof.** Fix a prepared filter accepting p. Its value
domain realizes the theory by Section 16.11. Apply
soundness of the derivation to the evaluated assignment
and use realization to discharge all hypotheses at once.
Section 9.38 now gives the claimed forcing.

For the second assertion the supplied index witnesses
nonemptiness of the range. Closure and both encodings give
uniform supply by Section 9.37. Apply Section 16.12. □

This accounts separately for the logical input, the
supply of readings and the mathematical work needed
to force the hypotheses.
-/

theorem consequence_transfer {R : ProofSystem} (sound : SoundRules R)
    {Γ : Set Formula} {f : Formula} (ne : T.Nonempty)
    (supply : UniformSupply T) (d : ForcesTheory T p Γ)
    (proof : R Γ f) {v : Nat → NameTree P} (hv : OnDomain T v) :
    forcesFormula T f v p := by
  apply (uniform_semantics supply hv f p).mpr
  intro B _ truth hp
  have model := realized_at ne d truth hp
  have h := values_in_range hv B
  exact sound Γ f proof _ _ h (model.2 _ h)

theorem encoded_consistency [Encodable I] [Encodable P]
    {R : ProofSystem} (sound : SoundRules R) (L : I → NameTree P)
    (d : I) (closed : ClosedNames (Set.range L)) {Γ : Set Formula}
    (h : ForcesTheory (Set.range L) p Γ) : ConsistentFor R Γ :=
  theory_consistent (T := Set.range L) sound ⟨L d,d,rfl⟩
    (uniform_supply L d closed) h

/-!
### 16.14  A theory small enough to test

Let the *core theory* consist of extensionality, the
empty set sentence and foundation in the language
of Chapter 10. We will examine what this limited choice
of assumptions leaves undecided.

**Proposition 16.14.** For T closed under children with
uniform supply, every p forces the core. If T is nonempty
one obtains a transitive reading through any p.

**Proof.** Split a member of the theory into the three
alternatives. At any assignment in T apply Section 10.6
to extensionality, Section 10.9 to the empty set and
Section 10.12 to foundation. The hypotheses on T and
the assignment are the same in all three applications.

Take a supplied filter through p. Closure under children
makes the value domain transitive. Section 16.11
applied to the three conclusions gives realization in
that same domain. □
-/

def CoreTheory : Set Formula :=
  {f | f = extensionalityF ∨ f = emptyF ∨ f = foundationF}

theorem core_forced (closed : ClosedNames T)
    (supply : UniformSupply T) (p : P) : ForcesTheory T p CoreTheory := by
  rintro f (rfl | rfl | rfl) v hv
  · exact forced_extensionality closed supply hv p
  · exact forced_empty_set closed supply hv p
  · exact forced_foundation closed supply hv p

theorem core_realized (closed : ClosedNames T) (ne : T.Nonempty)
    (supply : UniformSupply T) (p : P) :
    ∃ B, B p ∧ TransitiveDomain (valueDomain B T) ∧
      Realizes (valueDomain B T) CoreTheory := by
  obtain ⟨B,_,truth,hp⟩ := supply p
  exact ⟨B,hp,domain_transitive closed B,
    realized_at ne (core_forced closed supply p) truth hp⟩

/-!
### 16.15  Exercise. Asking for an edge

**Problem.** Write a closed sentence asking whether
there are x and y in the domain with x a member of y.
Verify its interpretation and absence of free variables.

**Difficulty.** ★★

**Conceptual hint.** Use different registers for the
two witnesses. Both quantifiers range over the domain.

**Strategy.** Expand the two existential clauses.
For the free-index test compare a candidate with
both bound indices.

**Solution.** Bind register zero to x and then one
to y. The second update leaves zero unchanged. Reading
the membership atom therefore returns exactly membership
of x in y. Conversely any such witnesses supply both
updates. A free index would have to differ from zero
and from one while equalling one of the two indices
mentioned by the atom. Each alternative contradicts
one of those inequalities. □

The sentence asks for a membership edge between
objects of the domain. No parameter for a particular
object is required.
-/

def edgeF : Formula := .someAt 0 (.someAt 1 (.member 0 1))

theorem edge_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M edgeF a ↔ ∃ x ∈ M, ∃ y ∈ M, x ∈ y := by
  simp only [edgeF, evaluateFormula, unassigned _ _ (by decide : 0 ≠ 1),
    assigned]

theorem edge_closed (i : Nat) : ¬ Free i edgeF := by
  rintro ⟨h0,h1,e | e⟩
  · exact h0 e
  · exact h1 e

/-!
### 16.16  The range of two names

Take the two names from Section 8.40, a leaf and a
single gate labelled a with the leaf as child.

**Lemma 16.16.** For any selector B the value domain
of this family consists exactly of the empty set and
the evaluated gate, allowing these values to coincide.

**Proof.** Membership gives a name in the range of
the Boolean indexing function. In the false case
the chosen name is the leaf, whose value is empty.
In the true case the chosen name is the gate itself.
This gives the disjunction of equalities.

In the reverse direction, for the empty set supply
the leaf, the false index and the calculation of
its value. For the gate value supply the gate and
the true index. The equality of values is reflexive. □

This use of two indices does not require the evaluation
map to be injective. The distinction between indices
and values will decide the sentence.
-/

omit [Preorder P] in
theorem gate_range (B : P → Prop) (a : P) (z : ZFSet.{0}) :
    z ∈ valueDomain B (Set.range (twoNames a)) ↔
      z = ∅ ∨ z = value B (gate a (leaf P)) := by
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    cases b
    · exact Or.inl (blank_value B)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨leaf P, ⟨false,rfl⟩, blank_value B⟩
    · exact ⟨gate a (leaf P), ⟨true,rfl⟩, rfl⟩

/-!
### 16.17  Exercise. The gate controls the sentence

**Problem.** In the domain of Section 16.16 show
that the edge sentence holds exactly when B accepts a.

**Difficulty.** ★★★

**Conceptual hint.** In a membership edge the receiving
object cannot be empty.

**Strategy.** Use the range description on the second
witness and the gate membership calculation on the
resulting value. For the converse use the leaf value.

**Solution.** If x belongs to y, the empty alternative
for y contradicts absence of members of the empty set.
Thus y is the gate value. The gate membership criterion
gives acceptance of a. Conversely take x empty and y the
gate value. Both are in the domain by Section 16.16.
Acceptance of a and the equality of the leaf value
with the empty set give the required membership. □
-/

omit [Preorder P] in
theorem edge_gate (B : P → Prop) (a : P) (v : Nat → NameTree P) :
    TrueAt (Set.range (twoNames a)) B edgeF v ↔ B a := by
  unfold TrueAt
  rw [edge_read]
  constructor
  · rintro ⟨x,_,y,hy,hxy⟩
    rcases (gate_range B a y).mp hy with e | e
    · rw [e] at hxy
      exact False.elim (ZFSet.notMem_empty _ hxy)
    · rw [e] at hxy
      exact ((gate_mem B a _ x).mp hxy).1
  · intro h
    let y := value B (gate a (leaf P))
    exact ⟨∅, (gate_range B a _).mpr (Or.inl rfl),
      y, (gate_range B a _).mpr (Or.inr rfl),
      (gate_mem B a _ _).mpr ⟨h,blank_value B⟩⟩

/-!
### 16.18  Opposite answers from incompatible conditions

**Theorem 16.18.** In an encodable order let a and b
be incompatible. In the two-name family with guard a,
condition a forces the core with the edge sentence.
Condition b forces the core with its denial.

**Proof.** The Boolean index has an encoding and
the family is closed by Section 8.40. Section 9.37
therefore supplies the readings needed in Section 9.38.
The core follows at either base from Section 16.14.

For a, every prepared filter through it accepts the
guard. Apply Section 16.17. For b, if the sentence
held in a prepared reading through b, Section 16.17
would give acceptance of a. Directedness would then
give a joint strengthening, contrary to incompatibility.
Thus the denial holds in each such reading. Apply
Section 9.38 in each case. □
-/

theorem gate_extension [Encodable P] (a b : P) (apart : ¬ Joint a b) :
    let U := Set.range (twoNames a)
    ForcesTheory U a (insert edgeF CoreTheory) ∧
    ForcesTheory U b (insert (.neg edgeF) CoreTheory) := by
  let supply := uniform_supply (twoNames a) false (two_closed a)
  have base := core_forced (two_closed a) supply
  constructor
  · rintro f (rfl | hf) v hv
    · apply (uniform_semantics supply hv _ a).mpr
      exact fun B _ _ ha => (edge_gate B a v).mpr ha
    · exact base a f hf v hv
  · rintro f (rfl | hf) v hv
    · apply (uniform_semantics supply hv _ b).mpr
      intro B gen _ hb yes
      have ha := (edge_gate B a v).mp yes
      exact apart (filter_joint gen.1 ha hb)
    · exact base b f hf v hv

/-!
### 16.19  Realizing both alternatives

**Construction 16.19.** In the setting of Section 16.18,
select one supplied filter through a and another through
b. The leaf supplies a name in the range. Apply
Section 16.11 separately at each condition to realize
the corresponding extended theory.

For an unconditional example take Boolean conditions
ordered by equality. Reflexivity and transitivity are
the corresponding properties of equality. Define strict
comparison from comparison and failure of the reverse
comparison. This installs the intended preorder locally.

A joint strengthening of false and true would be
equal to both. Reversing the first equality and
composing it with the second would identify the two
distinct bits. They are therefore incompatible.
Apply the construction with false as guard and true
as the other base. □
-/

theorem gate_readings [Encodable P] (a b : P) (apart : ¬ Joint a b) :
    HasReading (insert edgeF CoreTheory) ∧
      HasReading (insert (.neg edgeF) CoreTheory) := by
  have supply := uniform_supply (twoNames a) false (two_closed a)
  have ne : (Set.range (twoNames a)).Nonempty :=
    ⟨leaf P,false,rfl⟩
  obtain ⟨yes,no⟩ := gate_extension a b apart
  obtain ⟨B,_,tb,ha⟩ := supply a
  obtain ⟨C,_,tc,hb⟩ := supply b
  exact ⟨⟨_, realized_at ne yes tb ha⟩, ⟨_, realized_at ne no tc hb⟩⟩

abbrev separatedBits : Preorder Bool where
  le := Eq
  lt := fun a b => a = b ∧ ¬ b = a
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ a b => a.trans b

theorem two_readings :
    HasReading (insert edgeF CoreTheory) ∧
      HasReading (insert (.neg edgeF) CoreTheory) := by
  let ord := separatedBits
  apply gate_readings false true
  rintro ⟨r,h,k⟩
  exact Bool.false_ne_true ((show r = false from h).symm.trans k)

/-!
### 16.20  Exercise. Refuting semantic entailment

**Problem.** If the theory with the denial of f has
a reading, show that the original theory fails to
entail f. Prove the corresponding claim with the
two alternatives interchanged.

**Difficulty.** ★★★

**Conceptual hint.** An entailment must work at one
particular assignment of your choosing.

**Strategy.** Choose a point of the reading, repeat
it at every index and split the enlarged context
using Section 16.4.

**Solution.** In the first reading the constant
assignment satisfies the original theory and the
denial. An entailment of f would yield f there,
contradicting the denial. In the second reading the
same choice supplies truth of f and of the old theory.
An entailment of the denial would contradict that truth.
Both arguments use a member of the given domain and
require no translation between the two readings. □
-/

theorem blocks_proof {Γ : Set Formula} {f : Formula}
    (model : HasReading (insert (.neg f) Γ)) : ¬ SemEntails Γ f := by
  obtain ⟨M,⟨x,hx⟩,valid⟩ := model
  let a := fun _ : Nat => x
  have ha : ParametersIn M a := fun _ => hx
  obtain ⟨no,all⟩ := (context_insert _ _ _ _).mp (valid a ha)
  exact fun proof => no (proof M a ha all)

theorem blocks_denial {Γ : Set Formula} {f : Formula}
    (model : HasReading (insert f Γ)) : ¬ SemEntails Γ (.neg f) := by
  obtain ⟨M,⟨x,hx⟩,valid⟩ := model
  let a := fun _ : Nat => x
  have ha : ParametersIn M a := fun _ => hx
  obtain ⟨yes,all⟩ := (context_insert _ _ _ _).mp (valid a ha)
  exact fun proof => proof M a ha all yes

/-!
### 16.21  An independence result with its exact base

**Theorem 16.21.** In any system sound for the readings
of Section 16.1, the core proves neither the edge
sentence nor its denial. Adding either alternative gives
a consistent theory for that system.

**Proof.** Section 16.19 supplies the two readings.
By Section 16.20 the reading with the denial excludes
semantic entailment of the sentence, and the reading
with the sentence excludes entailment of its denial.
Any derivation on either side would give precisely
the excluded entailment by soundness.

Apply Section 16.3 to each enlarged theory using
its own reading. This gives both consistency claims.
Finally instantiate the nonderivability assertions
with the proved soundness of Section 16.8. □

The three formulas of Section 16.14 are the entire
base theory. Changing that base changes the question.
The next exercise tests a single additional principle.
-/

theorem core_independence {R : ProofSystem} (sound : SoundRules R) :
    (¬ R CoreTheory edgeF) ∧ (¬ R CoreTheory (.neg edgeF)) ∧
    ConsistentFor R (insert edgeF CoreTheory) ∧
    ConsistentFor R (insert (.neg edgeF) CoreTheory) := by
  obtain ⟨yes,no⟩ := two_readings
  exact ⟨fun d => blocks_proof no (sound _ _ d),
    fun d => blocks_denial yes (sound _ _ d),
    model_consistent sound yes, model_consistent sound no⟩

theorem core_undecided :
    ¬ ReadingProof CoreTheory edgeF ∧
      ¬ ReadingProof CoreTheory (.neg edgeF) := by
  obtain ⟨h,k,_⟩ := core_independence reading_sound
  exact ⟨h,k⟩

/-!
### 16.22  Exercise. What pairing changes

**Problem.** Add pairing to the core. Does the extended
theory with the denial of the edge sentence still have
a reading? Give the obstruction for any theory including
pairing.

**Difficulty.** ★★★

**Conceptual hint.** Pairing allows its two inputs
to coincide.

**Strategy.** Use any x in a nonempty domain, and
test the resulting pair at x itself.

**Solution.** The internal pair of x and x gives z
in the domain. Its defining equivalence at x has
a true right side by reflexivity. Hence x belongs
to z and the edge sentence follows by Section 16.15.
At a ranging assignment the entry at zero supplies x.
The pairing formula supplies internal pairing, so this
argument proves semantic entailment from any context
containing pairing. Section 16.20 excludes the proposed
reading with the denial. □
-/

theorem pairs_give_edge {M : Domain} (ne : M.Nonempty)
    (pairs : PairsInside M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M edgeF a := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z,hz,h⟩ := pairs x hx x hx
  exact (edge_read _ _).mpr ⟨x,hx,z,hz,(h x hx).mpr (Or.inl rfl)⟩

theorem edge_required {Γ : Set Formula} (pair : pairingF ∈ Γ) :
    SemEntails Γ edgeF := by
  intro M a ha all
  exact pairs_give_edge ⟨a 0,ha 0⟩
    ((pairing_read M a).mp (all _ pair)) a

theorem negative_obstruction :
    ¬ HasReading (insert (.neg edgeF) (insert pairingF CoreTheory)) :=
  fun h => blocks_proof h (edge_required (Or.inl rfl))

/-!
### 16.23  A small completeness result

Consider only theories contained in the core together
with the two opposite edge formulas.

**Theorem 16.23.** For these theories consistency in
the calculus of Section 16.7 is equivalent to having
a reading.

**Proof.** A reading gives consistency by Section 16.8
and Section 16.3. Conversely assume consistency. If the
edge sentence belongs to the theory, its denial cannot
belong as well by Section 16.9. Every member is then
either in the core or the edge sentence. Restrict the
positive reading of Section 16.19 using Section 16.1.

If the edge sentence is absent, each member is in the
core or is its negative alternative. Restrict the
negative reading. This case also covers contexts with
neither extra formula. □

The finite list of possible assumptions makes this
argument work. It would be a different theorem to infer
a transitive set model from syntactic consistency of an
arbitrary theory.
-/

def SmallFragment (Γ : Set Formula) : Prop :=
  ∀ f ∈ Γ, f ∈ CoreTheory ∨ f = edgeF ∨ f = .neg edgeF

theorem finite_completeness {Γ : Set Formula} (bound : SmallFragment Γ) :
    ConsistentFor ReadingProof Γ ↔ HasReading Γ := by
  refine ⟨?_,model_consistent reading_sound⟩
  intro consistent
  by_cases yes : edgeF ∈ Γ
  · obtain ⟨M,model⟩ := two_readings.1
    refine ⟨M, realized_smaller model ?_⟩
    intro f hf
    rcases bound f hf with base | rfl | rfl
    · exact Or.inr base
    · exact Or.inl rfl
    · exact False.elim (proof_contradiction yes hf consistent)
  · obtain ⟨M,model⟩ := two_readings.2
    refine ⟨M, realized_smaller model ?_⟩
    intro f hf
    rcases bound f hf with base | rfl | rfl
    · exact Or.inr base
    · exact False.elim (yes hf)
    · exact Or.inl rfl

/-!
### 16.24  Reassembling the fixed sentences

Let L enumerate names by natural numbers. The fixed
part consists of the core, pairing, union, relative
power set, infinity and the disjoint-family form of
Choice. Require closure under children, pair trees,
union trees, the power construction using L, the name
collecting the finite ordinals at every guard and the
search construction using L.

**Theorem 16.24.** If the conditions are encodable and
these closure requirements hold, every condition forces
the fixed part over the range of L.

**Proof.** Index zero and closure under children give
uniform supply. Use Section 16.14 for the core. For
each remaining case pass the corresponding closure
proof to the result for that sentence in Chapter 10.
The last case uses the same enumeration for search.
All cases have the same assignment and base. □
-/

def FixedPart : Set Formula := {f | f ∈ CoreTheory ∨
  f = pairingF ∨ f = unionF ∨ f = powerF ∨ f = infinityF ∨ f = choiceF}

def FixedClosure (L : Nat → NameTree P) : Prop :=
  ClosedNames (Set.range L) ∧ PairClosed (Set.range L) ∧
  (∀ t ∈ Set.range L, unionTree t ∈ Set.range L) ∧ PowerClosed L ∧
  (∀ b, collectOrd b ∈ Set.range L) ∧ SearchClosed L

theorem fixed_transfer [Encodable P] {L : Nat → NameTree P}
    (build : FixedClosure L) (p : P) :
    ForcesTheory (Set.range L) p FixedPart := by
  obtain ⟨closed,pairs,unions,powers,ordinals,search⟩ := build
  have supply := uniform_supply L 0 closed
  rintro f (base | rfl | rfl | rfl | rfl | rfl) v hv
  · exact core_forced closed supply p f base v hv
  · exact forced_pairing pairs supply hv p
  · exact forced_union closed unions supply hv p
  · exact forced_power L closed powers supply hv p
  · exact forces_infinity closed ordinals supply hv p
  · exact forced_choice closed search hv p

/-!
### 16.25  Exercise. Joining two schemes to a theory

**Problem.** Collect the separation and replacement
instances of Chapter 10 with their chosen fresh indices.
Under closure under children, cuts and outputs, and
uniform supply, force all these instances. Prove a
union rule for theories.

**Difficulty.** ★★★★

**Conceptual hint.** Membership in a scheme gives the
formula from which the instance was constructed.

**Strategy.** Unpack the two alternatives and retain
the same assignment. For union, split on membership.

**Solution.** In separation use the supplied index i and
formula with Section 10.35. In replacement use the formula
with Section 10.88, whose output register is one.
Both statements use the same fresh-index choices as
the scheme. A proof for the union restricts along both
inclusions. Conversely each member comes from one side,
so use its corresponding forcing hypothesis. □
-/

def SchemaPart : Set Formula := {g |
  (∃ i f, g = separationF i (firstFresh f i) (firstFresh f i + 1) f) ∨
  ∃ f, g = replaceF (firstFresh f 1) (firstFresh f 1 + 1) f}

theorem schema_transfer (closed : ClosedNames T) (supply : UniformSupply T)
    (cuts : CutClosed T) (outputs : OutputClosed T) (p : P) :
    ForcesTheory T p SchemaPart := by
  rintro g (⟨i,f,rfl⟩ | ⟨f,rfl⟩) v hv
  · exact forced_separation closed cuts supply hv p i f
  · exact forced_replacement closed outputs supply hv p f

theorem theory_union (Γ Δ : Set Formula) (p : P) :
    ForcesTheory T p (Γ ∪ Δ) ↔ ForcesTheory T p Γ ∧ ForcesTheory T p Δ := by
  constructor
  · intro h
    exact ⟨fun f hf => h f (Or.inl hf),fun f hf => h f (Or.inr hf)⟩
  · rintro ⟨h,k⟩ f (hf | hf)
    · exact h f hf
    · exact k f hf

/-!
### 16.26  One domain for all the instances

**Theorem 16.26.** In the setting of Section 16.24 add
closure of the range under cuts and output trees.
Through every p there is an atomically generic filter
whose value domain is transitive and realizes the union
of the fixed part and both schemes.

**Proof.** Use the enumeration, its index zero and
closure under children to obtain uniform supply. Choose
a filter through p with the supplied genericity and
truth. Section 16.24 and Section 16.25 give forcing
of the two parts at that same p. Apply the union rule.

Closure under children gives transitivity of the
value domain. Index zero exhibits a name. Section 16.11
now gives realization of the union. Neither the filter
nor the domain has been chosen anew for an individual
instance. □

This conditional theorem has yet to supply the
enumeration with all the stated closure properties.
Those properties are about names before evaluation.
-/

theorem combined_transfer [Encodable P] {L : Nat → NameTree P}
    (build : FixedClosure L) (cuts : CutClosed (Set.range L))
    (outputs : OutputClosed (Set.range L)) (p : P) :
    ∃ B, RelativeGeneric B (AtomicTests (Set.range L)) ∧ B p ∧
      TransitiveDomain (valueDomain B (Set.range L)) ∧
      Realizes (valueDomain B (Set.range L)) (FixedPart ∪ SchemaPart) := by
  have supply := uniform_supply L 0 build.1
  obtain ⟨B,gen,truth,hp⟩ := supply p
  have d : ForcesTheory (Set.range L) p (FixedPart ∪ SchemaPart) :=
    (theory_union _ _ _).mpr ⟨fixed_transfer build p,
      schema_transfer build.1 supply cuts outputs p⟩
  exact ⟨B,gen,hp,domain_transitive build.1 B,
    realized_at ⟨L 0,0,rfl⟩ d truth hp⟩

/-!
### 16.26a  What does a closure test see?

A list L has at most countable range. The assignments of
parameters to registers need not be countable. Even two
distinct names permit one assignment for each infinite
binary sequence. How much of an assignment is needed to
check that the tree it defines occurs in the list?

Equality after evaluation would be too weak. The range of
L consists of literal trees. We must show that changing
irrelevant parameters preserves the tree itself.

**Lemma 16.26a.** Writing the same object in the same
register preserves agreement on the free registers of f.

**Proof.** At that register both assignments read the
inserted object. At any other free register the original
agreement applies. □
-/

theorem agrees_write {Y : Type*} {a b : Nat → Y}
    {f : Formula} (h : Agrees f a b) (i : Nat) (x : Y) :
    Agrees f (assign a i x) (assign b i x) := by
  intro k hk
  by_cases e : k = i
  · subst k
    rw [assigned, assigned]
  · rw [unassigned _ _ e, unassigned _ _ e]
    exact h k hk

/-!
### 16.26b  Equality before evaluating a cut

Fix the input name t and the collection T. A table C
takes a slot j of t and a condition q to a proposition.
From this table build a name by retaining the pairs
(j,q) for which q strengthens the label at j and
C(j,q) holds. The label is q. The child is the original
child at j.

**Proposition 16.26b.** A cut has the same tree for
any two assignments agreeing on the free registers
of its formula.

**Proof.** Use as table entry the forcing test obtained
by writing child j at the designated register. After
this insertion, Section 16.26a still gives agreement.
Section 9.26 makes the two tests equivalent at q.
Propositional extensionality makes the entries equal.
Functional extensionality makes the tables equal.
Building a tree from equal tables gives equal trees,
including the types of their retained slots. □
-/

def cutFromTable {P : Type} [Preorder P] (t : NameTree P)
    (C : slots t → P → Prop) : NameTree P :=
  guarded (fun d : Σ j : slots t,
      {q : P // q ≤ labelAt t j ∧ C j q} => d.2.val)
    (fun d => childAt t d.1)

theorem cut_tree_local {P : Type} [Preorder P]
    (T : Set (NameTree P)) (t : NameTree P) (i : Nat)
    {f : Formula} {a b : Nat → NameTree P} (h : Agrees f a b) :
    cutTree T t i f a = cutTree T t i f b := by
  let C := fun (v : Nat → NameTree P) (j : slots t) (q : P) =>
    forcesFormula T f (assign v i (childAt t j)) q
  have eq : C a = C b := by
    funext j q
    exact propext (forcing_agrees T (agrees_write h i (childAt t j)) q)
  exact congrArg (cutFromTable t) eq

/-!
### 16.26c  Exercise. Does a chosen witness remember unused parameters?

**Problem.** Establish the same locality for the output
tree in Section 10.63. Explain why comparing only the
eligibility of slots does not suffice.

**Difficulty.** ★★★★★

**Conceptual hint.** At a slot, knowing that some output
exists gives less information than knowing the predicate
from which it is chosen.

**Strategy.** Keep the proposed output name s as a
third argument of the table. Perform both register
writes before applying Section 9.26.

**Solution.** Two nonempty sets of possible outputs can
be disjoint. Both pass the existence test, but no choice
from one can be a choice from the other. Accordingly
use the full table R(j,q,s) of forcing tests. Eligibility
of (j,q) asks that q strengthen the guard and that
some s in T pass the test. The child is the chosen s.

For fixed j, q and s write child j at zero, then s at
one. Section 16.26a preserves agreement twice. Section
9.26 identifies the test on the two assignments. As in
Section 16.26b, extensionality gives equality of the
entire tables. The tree builder is one fixed function
of this table, including its use of choice. Congruence
gives equal trees. Nothing requires uniqueness of the
witness to an existential statement. □
-/

noncomputable def outputFromTable {P : Type} [Preorder P]
    (T : Set (NameTree P)) (t : NameTree P)
    (R : slots t → P → NameTree P → Prop) : NameTree P :=
  let D := Σ j : slots t,
    {q : P // q ≤ labelAt t j ∧ ∃ s ∈ T, R j q s}
  guarded (fun d : D => d.2.val)
    (fun d => Classical.choose d.2.property.2)

theorem output_tree_local {P : Type} [Preorder P]
    (T : Set (NameTree P)) (t : NameTree P)
    {f : Formula} {a b : Nat → NameTree P} (h : Agrees f a b) :
    outputTree T t f a = outputTree T t f b := by
  let R := fun (v : Nat → NameTree P) (j : slots t) (q : P)
      (s : NameTree P) =>
    forcesFormula T f (assign (assign v 0 (childAt t j)) 1 s) q
  have eq : R a = R b := by
    funext j q s
    exact propext (forcing_agrees T
      (agrees_write (agrees_write h 0 (childAt t j)) 1 s) q)
  exact congrArg (outputFromTable T t) eq

/-!
### 16.26d  One row of the closure requirements

Fix a list L of names. A row is indexed by a condition
p, two natural numbers m and n, a finite script, a
finite list of parameter indices and a register i.
Decode the script as in Section 9.33. Pad the list with
index zero as in Section 9.31. Put t = L m.

The row requires membership in the range of L for the
following names. Take all children of t, the pair of
t and L n guarded by p, the union of t, its power tree
guarded by p, the collection of finite ordinals guarded
by p and the search tree for t. Finally include the cut
at i and the output tree for the decoded formula with
the padded parameters. Both use t as input.

**Lemma 16.26d.** The three closure hypotheses in
Section 16.26 imply every row.

**Proof.** Each padded parameter is an entry of L,
even beyond the end of the list. The input t and
the second name are also entries. Apply the six
components of fixed closure, then cut closure and
output closure, to precisely these data. □
-/

abbrev ClosureRow (P : Type) := P × Nat × Nat × Query Nat

def rowHolds {P : Type} [Preorder P] (L : Nat → NameTree P)
    (r : ClosureRow P) : Prop :=
  let t := L r.2.1
  let q := r.2.2.2
  let T := Set.range L
  let f := parseScript q.1
  let v := L ∘ pad 0 q.2.1
  (∀ j : slots t, childAt t j ∈ T) ∧
  pairTree r.1 t (L r.2.2.1) ∈ T ∧ unionTree t ∈ T ∧
  powerTree L r.1 t ∈ T ∧ collectOrd r.1 ∈ T ∧
  selectTree L t ∈ T ∧ cutTree T t q.2.2 f v ∈ T ∧
  outputTree T t f v ∈ T

theorem closed_row {P : Type} [Preorder P] {L : Nat → NameTree P}
    (fixed : FixedClosure L) (cuts : CutClosed (Set.range L))
    (outputs : OutputClosed (Set.range L)) (r : ClosureRow P) :
    rowHolds L r := by
  rcases r with ⟨p,m,n,ts,xs,i⟩
  obtain ⟨closed,pairs,unions,powers,ordinals,search⟩ := fixed
  have hm : L m ∈ Set.range L := ⟨m,rfl⟩
  have hv : OnDomain (Set.range L) (L ∘ pad 0 xs) :=
    fun j => ⟨pad 0 xs j,rfl⟩
  exact ⟨closed _ hm, pairs p _ hm _ ⟨n,rfl⟩, unions _ hm,
    powers p _ hm, ordinals p, search _ hm,
    cuts (parseScript ts) i _ hv _ hm,
    outputs _ hm (parseScript ts) _ hv⟩

/-!
### 16.26e  Exercise. Recover every parameter assignment

**Problem.** Suppose a condition p exists. Recover all
three closure hypotheses from the validity of every row.
Why is it permissible for only the parameters to be
replaced by finite data?

**Difficulty.** ★★★★

**Conceptual hint.** Use a separate row for each formula.
The collection over which its quantifiers range is fixed.

**Strategy.** First use empty lists and zero as dummy
fields. Next use the script of the desired formula and
choose a list representing its assignment at the free
registers.

**Solution.** Select an index m of the input and, for
pairing, an index n of the second name. With arbitrary
dummy fields the first six parts of the corresponding
rows give fixed closure. For cuts and outputs take the
script and list just described. Parsing recovers the
formula. The list from Section 9.31 gives agreement
on the free registers. Sections 16.26b and 16.26c
therefore return the very trees we wanted. Throughout
this reduction the collection of names is the original
range of L. Replacing it by a finite prefix would
change the domain of the quantifiers. □
-/

theorem rows_closed {P : Type} [Preorder P] (p : P)
    {L : Nat → NameTree P} (all : ∀ r, rowHolds L r) :
    FixedClosure L ∧ CutClosed (Set.range L) ∧
      OutputClosed (Set.range L) := by
  have basic (b : P) (m n : Nat) :=
    all (b,m,n,[],[],0)
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rintro _ ⟨m,rfl⟩
    exact (basic p m 0).1
  · rintro b _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
    exact (basic b m n).2.1
  · rintro _ ⟨m,rfl⟩
    exact (basic p m 0).2.2.1
  · rintro b _ ⟨m,rfl⟩
    exact (basic b m 0).2.2.2.1
  · intro b
    exact (basic b 0 0).2.2.2.2.1
  · rintro _ ⟨m,rfl⟩
    exact (basic p m 0).2.2.2.2.2.1
  · rintro f i v hv _ ⟨m,rfl⟩
    obtain ⟨xs,agree⟩ := represent_assignment L 0 f hv
    have test := (all (p,m,0,script f,xs,i)).2.2.2.2.2.2.1
    rw [cut_tree_local _ _ _ agree]
    simpa only [parse_script] using test
  · rintro _ ⟨m,rfl⟩ f v hv
    obtain ⟨xs,agree⟩ := represent_assignment L 0 f hv
    have test := (all (p,m,0,script f,xs,0)).2.2.2.2.2.2.2
    rw [output_tree_local _ _ agree]
    simpa only [parse_script] using test

/-!
### 16.26f  A countable family of obligations

**Theorem 16.26f.** For an encodable nonempty preorder
and a proposed list L, there is a family of propositions
indexed by natural numbers whose simultaneous truth is
equivalent to all the closure requirements of Section
16.26.

**Proof.** A row uses finite lists of natural numbers
and triples of natural numbers, some individual natural
numbers and one condition. These data have a natural
number encoding. At a code that decodes to a row ask
for that row. At an invalid code impose no requirement.
The forward implication follows from Section 16.26d.
Conversely use the code of each desired row, whose
decoding returns that row. Apply Section 16.26e. □

Countably many propositions can still be hard to
satisfy. A single row can quantify over all children,
and the power and search constructions consult the
entire proposed list. This theorem neither decides a
row nor asserts that any one list passes them all.
-/

def closureAt {P : Type} [Preorder P] [Encodable P]
    (L : Nat → NameTree P) (n : Nat) : Prop :=
  ∀ r : ClosureRow P, Encodable.decode n = some r → rowHolds L r

theorem countable_closure {P : Type} [Preorder P] [Encodable P]
    (p : P) (L : Nat → NameTree P) :
    (FixedClosure L ∧ CutClosed (Set.range L) ∧
      OutputClosed (Set.range L)) ↔ ∀ n : Nat, closureAt L n := by
  constructor
  · rintro ⟨build,cuts,outputs⟩ _ r _
    exact closed_row build cuts outputs r
  · intro h
    exact rows_closed p fun r => h (Encodable.encode r) r
      (Encodable.encodek r)

/-!
### 16.26g  Where does the whole list enter?

A prefix of length k contains positions strictly below k.
Agreement through k also includes the position k.

The formula used to trim t by s is a membership atom. A
membership test mentions the two names and the ordering
of conditions. It does not consult the collection over
which a quantifier would range. This observation lets
us be precise about which part of the power construction
uses an entire list.

**Lemma 16.26g.** The child at position j of the power
name with input t and guard p is the same for any two
lists having the same entry at j. No agreement of the
other entries or equality of the two ranges is needed.

**Proof.** The two children are trimmed names. In both
cases a possible slot consists of a slot i of t and a
condition q below the guard at i. The further test is
that q forces the ith child to be a member of the name
at j. This test is identical for the given entries.
The guard remains q and the child remains the ith child
of t. Thus the types of retained slots, their guards
and their children agree. □
-/

theorem power_child_local (p : P) (t : NameTree P)
    {L M : Nat → NameTree P} (j : Nat) (h : L j = M j) :
    childAt (powerTree L p t) j = childAt (powerTree M p t) j := by
  change trimTree (Set.range L) t (L j) =
    trimTree (Set.range M) t (M j)
  rw [h]
  rfl

/-!
### 16.26h  A negative test still reads only finitely many entries

For a fixed m the proposed block is L m. The first n
candidates are L 0 through L (n−1), with an empty list
at n equal to zero. A negative forcing statement tests
all stronger conditions. This quantification over
conditions is different from quantifying over names.

**Lemma 16.26h.** Suppose L and M agree at m and at
every j less than n. At every condition p the forcing
tests for the first n misses agree. Even the two
collections used to interpret formulas may be different.

**Proof.** At zero the test is equality of the proposed
block with itself, forced by reflexivity. At the next
step retain the previous test and refute membership of
the new candidate in the block. The previous tests
agree by induction. At every stronger condition the
membership atom has exactly the same two arguments
on both sides. Consequently its refutations agree.
No candidate after the newly tested one occurs. □
-/

theorem miss_prefix (T U : Set (NameTree P)) (t : NameTree P)
    {L M : Nat → NameTree P} {m : Nat} (block : L m = M m)
    (n : Nat) (same : ∀ j < n, L j = M j) (p : P) :
    forcesFormula T (missBefore n) (searchEnv L t m) p ↔
      forcesFormula U (missBefore n) (searchEnv M t m) p := by
  induction n with
  | zero =>
    exact ⟨fun _ => forced_refl (M m) p,
      fun _ => forced_refl (L m) p⟩
  | succ n ih =>
    have prev := ih (fun j hj => same j (Nat.lt_succ_of_lt hj))
    refine and_congr prev ?_
    change Refutes p (fun q => ForcedMem q (L n) (L m)) ↔
      Refutes p (fun q => ForcedMem q (M n) (M m))
    rw [same n (Nat.lt_succ_self n), block]

/-!
### 16.26i  Which indices determine a search slot?

**Proposition 16.26i.** For proposed block m, candidate
n and guard p, agreement at m and at the indices from
zero through n preserves the eligibility test for the
search slot (m,n,p). If the slot is retained, the names
in the two child positions are equal.

**Proof.** The first atom tests membership of the
proposed block in t. The next tests the current candidate
against that block. Both depend only on the indicated
entries. The remaining conjunct is the test of Section
16.26h. The child at an eligible slot is the candidate
itself, equal on the two lists by agreement at n. □
-/

def eligible (L : Nat → NameTree P) (t : NameTree P)
    (m n : Nat) (p : P) : Prop :=
  forcesFormula (Set.range L) (firstTest n) (searchEnv L t m) p

theorem search_prefix (t : NameTree P) {L M : Nat → NameTree P}
    {m n : Nat} (block : L m = M m)
    (same : ∀ j ≤ n, L j = M j) (p : P) :
    (eligible L t m n p ↔ eligible M t m n p) ∧
    ∀ a : eligible L t m n p, ∀ b : eligible M t m n p,
      childAt (selectTree L t) ⟨m,n,p,a⟩ =
        childAt (selectTree M t) ⟨m,n,p,b⟩ := by
  have candidate := same n le_rfl
  refine ⟨?_, fun _ _ => candidate⟩
  have earlier := miss_prefix (Set.range L) (Set.range M) t
    block n (fun j hj => same j hj.le) p
  change (ForcedMem p (L m) t ∧ ForcedMem p (L n) (L m) ∧
      forcesFormula (Set.range L) (missBefore n) (searchEnv L t m) p) ↔
    (ForcedMem p (M m) t ∧ ForcedMem p (M n) (M m) ∧
      forcesFormula (Set.range M) (missBefore n) (searchEnv M t m) p)
  rw [earlier, block, candidate]

/-!
### 16.26j  Exercise. Moving a block farther out

**Problem.** Fix p. Call the leaf e, the pair of two
copies of e guarded by p the name b, and the analogous
pair of copies of b the name t. At offset k, list b
at k+1, t at k+3 and e everywhere else. Prove that
every such list has precisely the same range, closed
under children. Compare offsets k and k+1 at the
indices up to and including k.

**Difficulty.** ★★

**Conceptual hint.** Give an explicit position for
every name in the proposed range.

**Strategy.** Use position zero for the leaf. For
closure split a position of a pair according to its
Boolean label in the indexing type.

**Solution.** The range contains e at zero, b at k+1
and t at k+3. The definition gives no other possibility.
The leaf has no slots. Each slot of b has child e and
each slot of t has child b. Both lists are constantly
e through k. These are assertions about names, with
no filter in the argument. □
-/

def delayBlock (p : P) : NameTree P :=
  pairTree p (leaf P) (leaf P)

def delayFamily (p : P) : NameTree P :=
  pairTree p (delayBlock p) (delayBlock p)

def delayed (p : P) (k i : Nat) : NameTree P :=
  if i = k+1 then delayBlock p
  else if i = k+3 then delayFamily p else leaf P

omit [Preorder P] in
theorem delayed_range (p : P) (k : Nat) :
    Set.range (delayed p k) =
      {x | x = leaf P ∨ x = delayBlock p ∨ x = delayFamily p} ∧
    ClosedNames (Set.range (delayed p k)) ∧
    ∀ i ≤ k, delayed p k i = delayed p (k+1) i := by
  have eq : Set.range (delayed p k) =
      {x | x = leaf P ∨ x = delayBlock p ∨ x = delayFamily p} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      change delayed p k i = _ ∨ _ ∨ _
      unfold delayed
      split
      · exact Or.inr (Or.inl rfl)
      · split
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [delayed]⟩
      · exact ⟨k+1, by simp [delayed]⟩
      · exact ⟨k+3, by simp [delayed]⟩
  refine ⟨eq, ?_, ?_⟩
  · rw [eq]
    rintro x (rfl | rfl | rfl) i
    · exact Empty.elim i
    · change Bool at i
      cases i <;> exact Or.inl rfl
    · change Bool at i
      cases i <;> exact Or.inr (Or.inl rfl)
  · intro i hi
    simp [delayed, show i ≠ k+1 by omega, show i ≠ k+3 by omega,
      show i ≠ k+1+1 by omega, show i ≠ k+1+3 by omega]

/-!
### 16.26k  No uniform prefix for the search table

**Counterexample 16.26k.** No universal prefix length
determines the entire table of eligible triples, even
on lists with the same three-name range closed under
children. The family to be searched belongs to both
ranges.

**Proof.** Given k take the two lists in Section 16.26j.
Use t as family, m = k+1 as proposed block position,
n = 0 as candidate position and p as guard. On the first
list the two membership tests are b in t and e in b.
Both are forced at p, since in each case the indicated
child is present with label p. With no earlier candidates,
only reflexive equality remains. On the second list
the proposed block is e. The candidate is again e,
and membership in a leaf is impossible. The lists agree
through k, which was arbitrary. □

This difference concerns a particular table entry.
A different triple could still supply the same value.
It would be wrong to infer a difference of evaluated
transversals from this argument.
-/

theorem delayed_search (p : P) (k : Nat) :
    let L := delayed p k
    let M := delayed p (k+1)
    Set.range L = Set.range M ∧ ClosedNames (Set.range L) ∧
    delayFamily p ∈ Set.range L ∧
    (∀ i ≤ k, L i = M i) ∧
    eligible L (delayFamily p) (k+1) 0 p ∧
    ¬ eligible M (delayFamily p) (k+1) 0 p := by
  intro L M
  obtain ⟨eq,closed,agree⟩ := delayed_range p k
  refine ⟨eq.trans (delayed_range p (k+1)).1.symm,closed,
    ⟨k+3,by simp [L,delayed]⟩,agree,?_,?_⟩
  · change ForcedMem p (L (k+1)) (delayFamily p) ∧
      ForcedMem p (L 0) (L (k+1)) ∧ ForcedEq p (L (k+1)) (L (k+1))
    rw [show L (k+1) = delayBlock p by simp [L,delayed],
      show L 0 = leaf P by simp [L,delayed]]
    exact ⟨forced_child (delayFamily p) true (p := p) le_rfl,
      forced_child (delayBlock p) true (p := p) le_rfl, forced_refl _ _⟩
  · intro yes
    have impossible : ForcedMem p (M 0) (M (k+1)) := yes.2.1
    rw [show M (k+1) = leaf P by simp [M,delayed]] at impossible
    exact empty_target _ _ impossible

/-!
### 16.26l  Exercise. A detectable change in the power name

**Problem.** For the same lists use b as the input of
the power construction. Prove that at outer slot k+1
the two children differ as names.

**Difficulty.** ★★★★

**Conceptual hint.** Ask whether the leaf occurs as
an immediate child of each of these two children.

**Strategy.** In the first trim take the Boolean slot
true and condition p. In the second show that any
retained slot would force membership in the leaf.

**Solution.** On the first list b is trimmed by itself.
The proposed slot is retained because p is below itself
and forces the leaf into b. Its child is the leaf.
On the second list b is trimmed by the leaf, so there
can be no slot. Having the leaf as an immediate child
distinguishes the two trees. Thus even when a single
outer child is a function of one entry, the family of
all outer children has no fixed prefix bound. □
-/

theorem delayed_power (p : P) (k : Nat) :
    childAt (powerTree (delayed p k) p (delayBlock p)) (k+1) ≠
    childAt (powerTree (delayed p (k+1)) p (delayBlock p)) (k+1) := by
  let L := delayed p k
  let M := delayed p (k+1)
  let b := delayBlock p
  change trimTree (Set.range L) b (L (k+1)) ≠
    trimTree (Set.range M) b (M (k+1))
  rw [show L (k+1) = b by simp [L,b,delayed],
    show M (k+1) = leaf P by simp [M,delayed]]
  have hit : Subname (leaf P) (trimTree (Set.range L) b b) := by
    have forced : ForcedMem p (leaf P) b :=
      forced_child b true (p := p) le_rfl
    exact ⟨⟨true,p,le_rfl,forced⟩,rfl⟩
  intro same
  rw [same] at hit
  obtain ⟨i,_⟩ := hit
  change CutSlot (Set.range M) b 0 (.member 0 1) (fun _ => leaf P) at i
  exact empty_target i.2.val (childAt b i.1) i.2.property.2

/-!
### 16.26m  The power value forgets the order

The example of Section 16.26l distinguishes two
children at the same index. It leaves open a different
question. Can a change of order change the value of
the whole power name?

**Theorem 16.26m.** For lists of the same range, the
two power names give equal values for every acceptance
predicate, every guard and every input. Here even
uniform truth is unnecessary.

**Proof.** Take a member of the first value. It comes
from a retained outer slot j. By equality of ranges
the second list has an index i for the name at j.
Both guards are the given condition. The two trimmed
names agree because the input, the name used for the
trim and the range agree. Thus the same member appears
in the second value. Exchanging the lists gives the
other inclusion. The argument does not compare the
number of indices representing each name. □
-/

theorem power_order_invariant {L M : Nat → NameTree P}
    (eq : Set.range L = Set.range M)
    (A : P → Prop) (p : P) (t : NameTree P) :
    value A (powerTree L p t) = value A (powerTree M p t) := by
  have move {R S : Nat → NameTree P} (h : Set.range R = Set.range S)
      (x : ZFSet.{0}) (hx : x ∈ value A (powerTree R p t)) :
      x ∈ value A (powerTree S p t) := by
    obtain ⟨j,hp,e⟩ := (value_mem A _ x).mp hx
    change Nat at j
    have mem : R j ∈ Set.range S := h ▸ (show R j ∈ Set.range R
      from ⟨j,rfl⟩)
    obtain ⟨i,hi⟩ := mem
    refine (value_mem A _ x).mpr ⟨i,hp,?_⟩
    change value A (trimTree (Set.range R) t (R j)) = x at e
    change value A (trimTree (Set.range S) t (S i)) = x
    rw [hi, ← h]
    exact e
  apply ZFSet.ext
  intro x
  exact ⟨move eq x, move eq.symm x⟩

/-!
### 16.26n  What the search returns for a single block

**Lemma 16.26n.** Suppose uniform truth holds for a
list closed under children. Take a listed family t
whose value consists of a single block b. If the
first hit of b is at n then the value of the search
tree is the singleton of the value at n.

**Proof.** By Section 10.100 an output member is a
first hit at some index of some block in the family.
The block must be b. Uniqueness of the first index
from Section 10.94 identifies the index with n.
Conversely b and n supply the witnesses for the
membership of the specified entry. □
-/

theorem select_one {L : Nat → NameTree P} {A : P → Prop}
    {t : NameTree P} {b : ZFSet.{0}} {n : Nat}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (fam : value A t = {b}) (first : FirstIn (value A ∘ L) b n) :
    value A (selectTree L t) = {value A (L n)} := by
  apply ZFSet.ext
  intro x
  rw [select_value truth closed ht x, fam, ZFSet.mem_singleton]
  constructor
  · rintro ⟨c,hc,m,hit,e⟩
    obtain rfl := ZFSet.mem_singleton.mp hc
    obtain rfl := first_in_unique hit first
    exact e.symm
  · rintro rfl
    exact ⟨b,ZFSet.mem_singleton.mpr rfl,n,first,rfl⟩

/-!
### 16.26o  Exercise. Swapping two late entries

**Problem.** Let e be the leaf and use the same guard
p on every pair. Form b from e and e, form u from e
and b, and form w from u and u. Fill a list with u.
At k+1 and k+2 put e and b in either order. At k+3
put w. Compare the ranges, check closure under children
and locate a common prefix.

**Difficulty.** ★★

**Conceptual hint.** The entry filling the prefix
also names the block. The family has a separate slot.

**Strategy.** Exhibit four positions in each list.
Check each of the two slot labels for each pair.

**Solution.** Zero gives u and k+3 gives w. The two
positions just before k+3 give e and b. Every entry
is one of these four names. The leaf has no child.
The children of b are e, the children of u are e
and b, and the children of w are u. All occur on both
lists. The positions from zero through k are filled
with u for either order. The use of u will keep this
whole prefix from giving an earlier hit. □
-/

def swapB (p : X) := pairTree p (leaf X) (leaf X)
def swapU (p : X) := pairTree p (leaf X) (swapB p)
def swapW (p : X) := pairTree p (swapU p) (swapU p)

def lateList (p : X) (k : Nat) (rev : Bool) (i : Nat) : NameTree X :=
  if i = k+1 then (if rev then swapB p else leaf X)
  else if i = k+2 then (if rev then leaf X else swapB p)
  else if i = k+3 then swapW p else swapU p

theorem late_range (p : X) (k : Nat) (r : Bool) :
    let L := lateList p k r
    Set.range L = {s | s = leaf X ∨ s = swapB p ∨
      s = swapU p ∨ s = swapW p} ∧
    ClosedNames (Set.range L) ∧ swapW p ∈ Set.range L ∧
    ∀ i ≤ k, L i = swapU p := by
  intro L
  have eq : Set.range L = {s | s = leaf X ∨ s = swapB p ∨
      s = swapU p ∨ s = swapW p} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      change L i = leaf X ∨ L i = swapB p ∨
        L i = swapU p ∨ L i = swapW p
      unfold L lateList
      split
      · cases r
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · split
        · cases r
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
        · split
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · cases r
        · exact ⟨k+1, by simp [L,lateList]⟩
        · exact ⟨k+2, by simp [L,lateList]⟩
      · cases r
        · exact ⟨k+2, by simp [L,lateList]⟩
        · exact ⟨k+1, by simp [L,lateList]⟩
      · exact ⟨0, by simp [L,lateList]⟩
      · exact ⟨k+3, by simp [L,lateList]⟩
  refine ⟨eq,?_,⟨k+3, by simp [L,lateList]⟩,?_⟩
  · rw [eq]
    rintro x (rfl | rfl | rfl | rfl) i
    · exact Empty.elim i
    · change Bool at i
      cases i <;> exact Or.inl rfl
    · change Bool at i
      cases i with
      | false => exact Or.inr (Or.inl rfl)
      | true => exact Or.inl rfl
    · change Bool at i
      cases i <;> exact Or.inr (Or.inr (Or.inl rfl))
  · intro i hi
    simp [L,lateList,show i ≠ k+1 by omega,
      show i ≠ k+2 by omega,show i ≠ k+3 by omega]

/-!
### 16.26p  The prefix cannot contain a hit

**Proposition 16.26p.** Let an acceptance predicate
accept p. The family w then has just one block, the
value of u. On either list the first hit of that block
is exactly at k+1.

**Proof.** Section 10.14 evaluates w as a pair of
equal values and u as the pair of the values of e
and b. The entry at k+1 is one of these two children.
Every earlier entry has the value of u itself.
A set cannot be a member of itself, so all these
entries miss. This explains why repeating the block
was a useful way to delay the decision. □
-/

theorem late_first {A : X → Prop} {p : X} (hp : A p)
    (k : Nat) (r : Bool) :
    value A (swapW p) = {value A (swapU p)} ∧
    FirstIn (value A ∘ lateList p k r) (value A (swapU p)) (k+1) := by
  refine ⟨?_,?_,?_⟩
  · apply ZFSet.ext
    intro x
    rw [swapW,pair_value hp,ZFSet.mem_pair,ZFSet.mem_singleton]
    exact ⟨fun h => h.elim id id, Or.inl⟩
  · change value A (lateList p k r (k+1)) ∈ value A (swapU p)
    rw [swapU,pair_value hp,ZFSet.mem_pair]
    cases r
    · exact Or.inl (by simp [lateList])
    · exact Or.inr (by simp [lateList])
  · intro i hi
    change value A (lateList p k r i) ∉ value A (swapU p)
    rw [(late_range p k r).2.2.2 i (by omega)]
    exact ZFSet.mem_irrefl _

/-!
### 16.26q  One common filter, different search values

**Theorem 16.26q.** Take any encodable preorder, any
condition p and the two lists of Section 16.26o.
There is one atomically generic filter through p with
uniform truth on their common range for which the
search values for w differ. All corresponding power
values agree for this same filter.

**Proof.** The range is closed under children, so
Section 9.37 supplies a filter through p with uniform
truth. Equality of ranges transports that very truth
statement to the other list. Apply Section 16.26n
twice with the first hits from Section 16.26p. The
search values are singletons of the two respective
hits. One hit is the value of the leaf and the other
is the value of its guarded pair with itself. They
are distinct since the first belongs to the second
and no set belongs to itself. Therefore the singletons
are distinct. Section 16.26m gives agreement of the
power values for this filter as for every other one. □

This example distinguishes two ways in which the list
enters the closure requirements of Section 16.26.
The common range is closed under children. We have
made no claim of closure under all the operations of
that section.
-/

theorem late_search_diff [Encodable P] (p : P) (k : Nat) :
    let L := lateList p k false
    let M := lateList p k true
    Set.range L = Set.range M ∧ ClosedNames (Set.range L) ∧
    swapW p ∈ Set.range L ∧ (∀ i ≤ k, L i = M i) ∧
    ∃ A, RelativeGeneric A (AtomicTests (Set.range L)) ∧ A p ∧
      UniformTruth (Set.range L) A ∧ UniformTruth (Set.range M) A ∧
      value A (selectTree L (swapW p)) ≠
        value A (selectTree M (swapW p)) ∧
      ∀ q t, value A (powerTree L q t) = value A (powerTree M q t) := by
  intro L M
  obtain ⟨el,cl,wl,pl⟩ := late_range p k false
  obtain ⟨em,cm,wm,pm⟩ := late_range p k true
  have eq : Set.range L = Set.range M := el.trans em.symm
  obtain ⟨A,gen,truth,hp⟩ := uniform_supply L 0 cl p
  have other : UniformTruth (Set.range M) A := by rw [← eq]; exact truth
  refine ⟨eq,cl,wl,fun i hi => (pl i hi).trans (pm i hi).symm,
    A,gen,hp,truth,other,?_,power_order_invariant eq A⟩
  have left := late_first hp k false
  have right := late_first hp k true
  rw [select_one truth cl wl left.1 left.2,
    select_one other cm wm right.1 right.2]
  rw [show L (k+1) = leaf P by simp [L,lateList],
    show M (k+1) = swapB p by simp [M,lateList]]
  intro same
  have hx : value A (leaf P) ∈ ({value A (swapB p)} : ZFSet.{0}) :=
    same ▸ (show value A (leaf P) ∈ ({value A (leaf P)} : ZFSet.{0})
      from ZFSet.mem_singleton.mpr rfl)
  have he := ZFSet.mem_singleton.mp hx
  have mem : value A (leaf P) ∈ value A (swapB p) := by
    rw [swapB, pair_value hp, ZFSet.mem_pair]
    exact Or.inl rfl
  rw [← he] at mem
  exact ZFSet.mem_irrefl _ mem

/-!
### 16.26r  Which blocks require a choice?

An empty block makes no contribution to a range of
first hits. A singleton contributes its sole member
as soon as the list contains it. Only a block with two
distinct members can change its contribution when we
change the order of a list.

Call a block *branching* if it contains two distinct
elements. We say a prefix of length k *covers the choices*
if it has already hit every branching block. The entries
of this prefix have indices strictly less than k.

**Lemma 16.26r.** Let two lists of values have the same
range and agree on a prefix that covers the choices
of a family. Their ranges of first hits for that family
are equal. The blocks may overlap.

**Proof.** Suppose a first hit of a block b occurs at
i on the first list. If i is below k, the other list
has the very same first hit. If i is at least k, the
whole prefix misses b. Since the prefix covers the
choices, b cannot contain two distinct elements.
The hit at i belongs to the range of the other list,
so that list hits b. Its first hit has the same value.
This proves one inclusion. Coverage transfers to the
other list by agreement on the prefix, so the argument
also gives the reverse inclusion. □
-/

def branchesAt (b : ZFSet.{0}) : Prop :=
  ∃ x ∈ b, ∃ y ∈ b, x ≠ y

def hitsChoices (r : Nat → ZFSet.{0}) (x : ZFSet.{0}) (k : Nat) :
    Prop := ∀ b ∈ x, branchesAt b → ∃ j < k, r j ∈ b

theorem first_range_agrees {r s : Nat → ZFSet.{0}}
    {x u v : ZFSet.{0}} {k : Nat}
    (hu : FirstRange r x u) (hv : FirstRange s x v)
    (hr : Set.range r = Set.range s)
    (same : ∀ i < k, r i = s i) (hits : hitsChoices r x k) :
    u = v := by
  have move {R S : Nat → ZFSet.{0}}
      (eq : Set.range R = Set.range S)
      (pre : ∀ i < k, R i = S i) (cov : hitsChoices R x k)
      {b : ZFSet.{0}} (hb : b ∈ x) {i : Nat} (fi : FirstIn R b i) :
      ∃ j, FirstIn S b j ∧ S j = R i := by
    by_cases small : i < k
    · refine ⟨i,⟨?_,?_⟩,(pre i small).symm⟩
      · rw [← pre i small]
        exact fi.1
      · intro j hj
        rw [← pre j (Nat.lt_trans hj small)]
        exact fi.2 j hj
    have mem : R i ∈ Set.range S := by
      rw [← eq]
      exact ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := mem
    have hit : S j ∈ b := by rw [hj]; exact fi.1
    obtain ⟨m,hm⟩ := first_in_exists hit
    refine ⟨m,hm,?_⟩
    by_contra ne
    obtain ⟨l,hl,e⟩ := cov b hb ⟨S m,hm.1,R i,fi.1,ne⟩
    exact fi.2 l (by omega) e
  have other : hitsChoices s x k := by
    intro b hb h
    obtain ⟨j,hj,e⟩ := hits b hb h
    exact ⟨j,hj,by rw [← same j hj]; exact e⟩
  apply ZFSet.ext
  intro z
  rw [hu, hv]
  constructor
  · rintro ⟨b,hb,i,hi,rfl⟩
    obtain ⟨j,hj,e⟩ := move hr same hits hb hi
    exact ⟨b,hb,j,hj,e⟩
  · rintro ⟨b,hb,i,hi,rfl⟩
    obtain ⟨j,hj,e⟩ := move hr.symm (fun i h => (same i h).symm)
      other hb hi
    exact ⟨b,hb,j,hj,e⟩

/-!
### 16.26s  Exercise. Insert an old entry at a new position

**Problem.** Given a list L and natural numbers k and j,
construct a list of the same range with the same prefix
of length k and with L j at k. Include k equal to zero.

**Difficulty.** ★★

**Conceptual hint.** Repeated entries are allowed.

**Strategy.** Shift the entire suffix by one place.

**Solution.** Keep L at every index below k. Put L j
at k and L i at i+1 for each i at least k. Every new
entry came from L. For the other inclusion, an old
entry is either still in the prefix or has moved to
its successor position. When k is zero all the old
positions use this second rule. □
-/

def repeatAt {X : Type*} (L : Nat → X) (k j i : Nat) : X :=
  if i < k then L i else if i = k then L j else L (i-1)

theorem repeatAt_spec {X : Type*} (L : Nat → X) (k j : Nat) :
    Set.range (repeatAt L k j) = Set.range L ∧
    (∀ i < k, repeatAt L k j i = L i) ∧ repeatAt L k j k = L j := by
  refine ⟨?_,fun i hi => ite_eq_left hi,by simp [repeatAt]⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    unfold repeatAt
    split
    · exact ⟨i,rfl⟩
    · split
      · exact ⟨j,rfl⟩
      · exact ⟨i-1,rfl⟩
  · rintro ⟨i,rfl⟩
    by_cases h : i < k
    · exact ⟨i,by simp [repeatAt,h]⟩
    · exact ⟨i+1,by simp [repeatAt,show ¬i+1 < k by omega,
        show i+1 ≠ k by omega]⟩

/-!
### 16.26t  Every missed member can be made visible

**Proposition 16.26t.** Let L be closed under children,
let t be listed, and assume uniform truth. Suppose the
first k entries of the list of values miss some block
b of the family named by t. For every z in b there is
a list with the same range of names and the same prefix
of length k for which the value of the search contains z.
The acceptance predicate stays fixed.

**Proof.** Transitivity places b and then z in the domain
of values. Pick an index representing z. Use Section
16.26s to insert that entry at k. Equality of ranges of
names transfers uniform truth, closure and admission of t.
The new list first hits b at k since no earlier value has
changed. Section 10.100 gives membership of z in the
search value. □
-/

theorem reveal_member {L : Nat → NameTree P}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    {k : Nat} {b z : ZFSet.{0}} (hb : b ∈ value A t) (hz : z ∈ b)
    (miss : ∀ i < k, value A (L i) ∉ b) :
    ∃ M, Set.range M = Set.range L ∧ (∀ i < k, M i = L i) ∧
      z ∈ value A (selectTree M t) := by
  have tr := domain_transitive closed A
  have bt := tr _ ⟨t,ht,rfl⟩ _ hb
  obtain ⟨j,hj⟩ := value_index (tr _ bt _ hz)
  let M := repeatAt L k j
  obtain ⟨eq,pre,hit⟩ := repeatAt_spec L k j
  have same : Set.range M = Set.range L := eq
  have spec := select_value (L := M) (A := A) (t := t)
    (by rw [same]; exact truth) (by rw [same]; exact closed)
    (by rw [same]; exact ht)
  have read : (value A ∘ M) k = z :=
    (congrArg (value A) hit).trans hj
  refine ⟨M,eq,pre,(spec z).mpr ⟨b,hb,k,⟨?_,?_⟩,read⟩⟩
  · rw [read]
    exact hz
  · intro i hi
    change value A (repeatAt L k j i) ∉ b
    rw [pre i hi]
    exact miss i hi

/-!
### 16.26u  An exact criterion for a stable prefix

Say the search value is *stable at k* for a list L and
a name t if it is unchanged for every list of the same
range of names agreeing at all indices below k. We are
comparing values for one fixed acceptance predicate.

**Theorem 16.26u.** Assume closure under children,
uniform truth and admission of t. Suppose the blocks
of the value of t are separate. The search value is
stable at k exactly when the prefix covers the choices.

**Proof.** Suppose stability holds and the prefix misses
a branching block b. By Section 16.26t each of two
distinct elements of b can be put in a search value.
Stability puts them both in the original search value.
Each must come from a first hit of some block. Since
the blocks are separate, each block of origin must be b.
Uniqueness of the first index makes the two elements
equal, a contradiction. Empty blocks cause no difficulty.

Conversely, equal ranges of names give equal ranges of
values. Both searches are ranges of first hits by
Section 10.100 since all its hypotheses transfer along
the equality of ranges. Equal names in the prefix give
equal values there. Section 16.26r finishes the proof. □
-/

def stableAt (A : P → Prop) (L : Nat → NameTree P)
    (t : NameTree P) (k : Nat) : Prop :=
  ∀ M : Nat → NameTree P, Set.range M = Set.range L →
    (∀ i < k, M i = L i) →
    value A (selectTree M t) = value A (selectTree L t)

theorem stable_iff_hits {L : Nat → NameTree P}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (sep : SeparateBlocks (value A t)) (k : Nat) :
    stableAt A L t k ↔ hitsChoices (value A ∘ L) (value A t) k := by
  have spec := select_value truth closed ht
  constructor
  · intro fix b hb br
    by_contra fail
    have miss : ∀ i < k, value A (L i) ∉ b :=
      fun i hi e => fail ⟨i,hi,e⟩
    have member (z : ZFSet.{0}) (hz : z ∈ b) :
        ∃ i, FirstIn (value A ∘ L) b i ∧ (value A ∘ L) i = z := by
      obtain ⟨M,eq,pre,h⟩ := reveal_member truth closed ht hb hz miss
      rw [fix M eq pre] at h
      obtain ⟨c,hc,i,hi,e⟩ := (spec z).mp h
      have hzc : z ∈ c := e ▸ hi.1
      have eqb := sep c hc b hb z hzc hz
      subst c
      exact ⟨i,hi,e⟩
    obtain ⟨x,hx,y,hy,ne⟩ := br
    obtain ⟨i,hi,ex⟩ := member x hx
    obtain ⟨j,hj,ey⟩ := member y hy
    exact ne (ex.symm.trans ((congrArg (value A ∘ L)
      (first_in_unique hi hj)).trans ey))
  · intro cover M eq pre
    have other := select_value (L := M) (A := A) (t := t)
      (by rw [eq]; exact truth) (by rw [eq]; exact closed)
      (by rw [eq]; exact ht)
    symm
    apply first_range_agrees spec other _ _ cover
    · rw [Set.range_comp, Set.range_comp, eq]
    · intro i hi
      exact congrArg (value A) (pre i hi).symm

/-!
### 16.26v  Finite control without counting singletons

**Lemma 16.26v.** Suppose r lists every member of
every block of a separate family x. Some prefix covers
the choices if and only if the set of branching blocks
is finite.

**Proof.** From a covering prefix assign to each
branching block a hitting index in the prefix.
Separation makes this assignment injective since an
entry cannot belong to two different blocks. Thus the
set of branching blocks is finite.

Conversely, start with the empty set of blocks and
prefix length zero. When adjoining a branching block,
take any one of its members and a listing index j.
Increase the previous length to the larger of that
length and j+1. This covers the new block without
losing any earlier hit. Finite induction completes the
argument. This direction does not use separation. □
-/

theorem finite_choices {r : Nat → ZFSet.{0}} {x : ZFSet.{0}}
    (sep : SeparateBlocks x)
    (all : ∀ b ∈ x, ∀ z ∈ b, ∃ i, r i = z) :
    (∃ k, hitsChoices r x k) ↔
      {b | b ∈ x ∧ branchesAt b}.Finite := by
  classical
  let S := {b | b ∈ x ∧ branchesAt b}
  constructor
  · rintro ⟨k,cov⟩
    have find (b) (h : b ∈ S) : ∃ i < k, r i ∈ b := cov b h.1 h.2
    let idx := fun b => if h : b ∈ S then
      Classical.choose (find b h) else 0
    have ok (b) (h : b ∈ S) : idx b < k ∧ r (idx b) ∈ b := by
      unfold idx
      rw [dite_eq_left h]
      exact Classical.choose_spec (find b h)
    have inside : Set.MapsTo idx S (Set.Iio k) :=
      fun b h => (ok b h).1
    have inj : Set.InjOn idx S := by
      intro b hb c hc e
      apply sep b hb.1 c hc.1 (r (idx b)) (ok b hb).2
      rw [e]
      exact (ok c hc).2
    exact Set.Finite.of_injOn inside inj (Set.finite_Iio k)
  · intro fin
    have cover (D : Set ZFSet.{0}) (fd : D.Finite) (sub : D ⊆ S) :
        ∃ k, ∀ b ∈ D, ∃ i < k, r i ∈ b := by
      induction D, fd using Set.Finite.induction_on with
      | empty => exact ⟨0,fun _ h => False.elim h⟩
      | @insert b D _ _ ih =>
        have hb := sub (Set.mem_insert b D)
        obtain ⟨z,hz,_⟩ := hb.2
        obtain ⟨j,hj⟩ := all b hb.1 z hz
        obtain ⟨k,hk⟩ := ih (fun _ ha => sub (Set.mem_insert_of_mem _ ha))
        refine ⟨max k (j+1),?_⟩
        rintro c (rfl | hc)
        · exact ⟨j,by omega,by rw [hj]; exact hz⟩
        · obtain ⟨i,hi,e⟩ := hk c hc
          exact ⟨i,by omega,e⟩
    obtain ⟨k,hk⟩ := cover S fin (Set.Subset.rfl)
    exact ⟨k,fun b hb br => hk b ⟨hb,br⟩⟩

/-!
### 16.26w  When does some finite prefix suffice?

**Corollary 16.26w.** Under the hypotheses of Section
16.26u, a stable finite prefix exists precisely when
only finitely many blocks contain two distinct members.

**Proof.** Closure under children gives transitivity of
the value domain. Descend twice, from the family to a
block and from that block to any of its members. An
index for that member supplies the listing hypothesis of
Section 16.26v. Replace prefix coverage by stability
using Section 16.26u. □

The bound belongs to a particular list, family and
acceptance predicate. Moving candidates arbitrarily
far back in a list is consistent with the existence of
a finite bound for each list.
-/

theorem stable_some_iff {P : Type} [Preorder P] {A : P → Prop}
    {L : Nat → NameTree P} {t : NameTree P}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (sep : SeparateBlocks (value A t)) :
    (∃ k, stableAt A L t k) ↔
      {b | b ∈ value A t ∧ branchesAt b}.Finite := by
  simp_rw [stable_iff_hits truth closed ht sep]
  apply finite_choices sep
  intro b hb z hz
  have tr := domain_transitive closed A
  exact value_index (tr _ (tr _ ⟨t,ht,rfl⟩ _ hb) _ hz)

/-!
### 16.26x  Exercise. The missing hypothesis

**Problem.** For distinct sets x and y take the three
blocks from Section 10.93, namely the two singletons
and their union. Suppose a sequence contains x and y.
Prove that every range of first hits is the same even
though the prefix of length zero misses a branching
block. Explain where the necessity proof breaks.

**Difficulty.** ★★★

**Conceptual hint.** A marked element need not reveal
the block that contributed it.

**Strategy.** Use the two singleton blocks for one
inclusion. Inspect the three possible origins for the
other inclusion.

**Solution.** The singleton of x has a first hit since
x occurs. This contributes x. The singleton of y
likewise contributes y. Every hit of any of the three
blocks is either x or y. Thus the range is exactly
the pair. The pair is itself a branching block and
no index lies below zero. Both members already have
a second source, so inferring the block of origin
from the chosen element would be invalid. □
-/

theorem overlap_first_range {x y u : ZFSet.{0}} (ne : x ≠ y)
    {r : Nat → ZFSet.{0}} (hx : x ∈ Set.range r)
    (hy : y ∈ Set.range r) (hu : FirstRange r (overlapFamily x y) u) :
    u = {x,y} ∧ ¬ hitsChoices r (overlapFamily x y) 0 := by
  have pair : ({x,y} : ZFSet.{0}) ∈ overlapFamily x y :=
    ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_pair.mpr (Or.inr rfl)))
  have single {z : ZFSet.{0}} (h : z ∈ Set.range r)
      (hz : ({z} : ZFSet.{0}) ∈ overlapFamily x y) : z ∈ u := by
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := first_in_exists (r := r)
      (show r i ∈ ({z} : ZFSet.{0}) from ZFSet.mem_singleton.mpr hi)
    exact (hu z).mpr ⟨_,hz,j,hj,ZFSet.mem_singleton.mp hj.1⟩
  constructor
  · apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨b,hb,j,hj,e⟩ := (hu z).mp hz
      have m : z ∈ b := e ▸ hj.1
      rw [overlapFamily, ZFSet.mem_insert_iff, ZFSet.mem_pair] at hb
      rcases hb with (rfl | rfl | rfl)
      · exact ZFSet.mem_pair.mpr (Or.inl (ZFSet.mem_singleton.mp m))
      · exact ZFSet.mem_pair.mpr (Or.inr (ZFSet.mem_singleton.mp m))
      · exact m
    · intro hz
      rcases ZFSet.mem_pair.mp hz with rfl | rfl
      · exact single hx (ZFSet.mem_insert _ _)
      · exact single hy (ZFSet.mem_insert_iff.mpr
          (Or.inr (ZFSet.mem_pair.mpr (Or.inl rfl))))
  · intro h
    obtain ⟨i,hi,_⟩ := h _ pair
      ⟨x,ZFSet.mem_pair.mpr (Or.inl rfl),
       y,ZFSet.mem_pair.mpr (Or.inr rfl),ne⟩
    exact Nat.not_lt_zero i hi

/-!
### 16.27  The exact relative consistency implication

Fix an encodable preorder with a starting condition.
Suppose consistency of a source theory in a specified
system yields a reading in the sense of Section 16.1.
Suppose further that from each such reading we can
supply an enumeration with all the closure properties
of Section 16.26. Use a sound target system.

**Theorem 16.27.** Under these hypotheses source
consistency implies target consistency for the fixed
sentences and both schemes.

**Proof.** Obtain a source domain from consistency.
Apply the construction hypothesis to that domain to
get the enumeration and its closure proofs. Section 16.26
produces a reading of the target. Apply Section 16.3. □

The two source hypotheses remain obligations in any
application. Section 16.23 supplies the first only in
its stated small fragment. We have neither constructed
the required enumeration from an arbitrary model of
set theory nor proved an independence result for ZFC.
-/

def SuppliesConstruction (Γ : Set Formula) (P : Type) [Preorder P] : Prop :=
  ∀ M, Realizes M Γ →
    ∃ L : Nat → NameTree P, FixedClosure L ∧
      CutClosed (Set.range L) ∧ OutputClosed (Set.range L)

theorem relative_transfer [Encodable P] {Γ : Set Formula}
    {R S : ProofSystem} (p : P) (sound : SoundRules S)
    (source : ConsistentFor R Γ → HasReading Γ)
    (construction : SuppliesConstruction Γ P) :
    ConsistentFor R Γ → ConsistentFor S (FixedPart ∪ SchemaPart) := by
  intro consistent
  obtain ⟨M,model⟩ := source consistent
  obtain ⟨L,build,cuts,outputs⟩ := construction M model
  obtain ⟨B,_,_,_,target⟩ := combined_transfer build cuts outputs p
  exact model_consistent sound ⟨_,target⟩

/-!
### 16.28  A second route to simultaneous truth

The previous argument builds filters by scheduling
requests. When no countable schedule is available,
can the order itself supply a filter? Section 13.23
suggests looking for an atom below each condition.

**Lemma 16.28.** A filter meeting all dense sets is
prepared for every assignment and formula. If forcing
atoms are dense, every collection of names closed
under children admits a uniform supply of filters.

**Proof.** Induct on the formula using Section 9.9.
Atomic formulas make no requests. Combine the two
preparations for a conjunction. At a negation add
the decision test, dense by Section 9.8. For a binder
apply induction separately after each update. Every
dense escape test is met by hypothesis.

Given p choose an atom a below p. The filter of
conditions compatible with a accepts p, with witness a.
Apply Section 13.23 to the family of all sets of
conditions. Restrict its guarantee to the atomic tests,
then use the first assertion and Section 9.14. The
filter was fixed before choosing any formula. □
-/

theorem full_preparation (all : RelativeGeneric A Set.univ)
    (T : Set (NameTree P)) (f : Formula) (v : Nat → NameTree P) :
    Prepared T A f v := by
  induction f generalizing v with
  | member => trivial
  | equal => trivial
  | both _ _ ih jh => exact ⟨ih v, jh v⟩
  | neg _ ih => exact ⟨ih v, all.2 _ trivial (decide_dense _)⟩
  | someAt _ _ ih =>
    exact ⟨fun _ _ => ih _, fun _ d => all.2 _ trivial d⟩

theorem supply_of_atoms (dense : DenseBelow {a : P | IsForcingAtom a})
    (closed : ClosedNames T) : UniformSupply T := by
  intro p
  obtain ⟨a, atom, ap⟩ := dense p
  have all := (atom_generic atom Set.univ).1
  have gen := shrink_family all (Set.subset_univ (AtomicTests T))
  refine ⟨Joint a, gen, ?_, a, le_rfl, ap⟩
  exact fun f v hv => formula_truth closed gen hv (full_preparation all T f v)

/-!
### 16.29  Exercise. Which subsets are visible?

**Problem.** Allow every name tree over the order.
Assume the selection predicate accepts p. Identify
the value domain and prove the power set property
of Section 10.40 there.

**Difficulty.** ★★★★

**Conceptual hint.** Try a check name for an arbitrary
set. The accepted label need not be a greatest condition.

**Strategy.** Use Section 7.3 first. Then apply the
comparison between relative and ordinary inclusion.

**Solution.** The domain is the whole type of sets at
the chosen universe level. For any x the check name
labelled by p is available and evaluates to x. The
reverse inclusion is automatic by the type of evaluation.

The whole domain is transitive since it admits every
set. Given x use its ordinary power set as witness.
For every y, membership in this witness means that y
is a subset of x by the power set lemma of Mathlib.
The containment test of Chapter 10 agrees with that
inclusion by transitivity and admission of y. □

The domain here is a predicate on the type of sets.
We have made no claim that a set contains all sets.
-/

omit [Preorder P] in
theorem ambient_domain (hp : A p) :
    valueDomain A Set.univ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact ⟨checkName p x, trivial, check_eval hp x⟩

theorem ambient_powers : PowersInside Set.univ := by
  have tr : TransitiveDomain Set.univ := fun _ _ _ _ => trivial
  intro x _
  refine ⟨x.powerset, trivial, ?_⟩
  intro y hy
  exact ZFSet.mem_powerset.trans (contained_iff tr hy).symm

/-!
### 16.30  Choosing in the ambient universe

An enumeration of all names would be a poor way
to look for a representative in each block. We can
work directly with the sets in the preceding exercise.

**Proposition 16.30.** The whole domain satisfies
the disjoint-family form of choice.

**Proof.** Let x be a family of pairwise disjoint
inhabited blocks. For each b in x use classical choice
in Lean to pick a member. Mark z precisely when z
is the pick of some block in x. Separate the marked
members from the union of x to obtain a set u.

The pick of b is in that union through b and is
marked by b. If w in b belongs to u, the mark
supplies a block c of which w is the pick. Now w
belongs to both blocks. Disjointness gives c equal
to b, hence w is the pick of b. This proves uniqueness. □

In the final step the two membership proofs for b in x
agree by proof irrelevance. The choice operation here
is external. The search in Section 10.109 addressed
the different problem of admitting a particular name.
-/

theorem ambient_choice : BlockChoice Set.univ := by
  intro x _ inhabited separate
  let pick (b : ZFSet.{0}) (h : b ∈ x) := Classical.choose (inhabited b h)
  have hits (b) (h : b ∈ x) : pick b h ∈ b :=
    Classical.choose_spec (inhabited b h)
  let marked (z : ZFSet.{0}) := ∃ b, ∃ h : b ∈ x, z = pick b h
  refine ⟨ZFSet.sep marked (ZFSet.sUnion x), trivial, ?_⟩
  intro b hb
  refine ⟨pick b hb, hits b hb, ?_, ?_⟩
  · exact ZFSet.mem_sep.mpr
      ⟨ZFSet.mem_sUnion_of_mem (hits b hb) hb, b, hb, rfl⟩
  · intro w hw hu
    obtain ⟨c, hc, e⟩ := (ZFSet.mem_sep.mp hu).2
    have wc : w ∈ c := e.symm ▸ hits c hc
    have same := separate c hc b hb w wc hw
    subst c
    exact e

/-!
### 16.31  The fixed sentences without a roster

**Theorem 16.31.** Assume uniform supply for the
collection of all names. Every condition forces every
formula in the fixed part over this collection.

**Proof.** Split the cases as in Section 16.24. Children,
pairs, unions and the tree collecting the finite ordinals
are all names. Consequently the closure requirements in
the core, pairing, union and infinity arguments hold
by membership in the whole collection.

For power sets use the fixed-condition criterion in
Section 9.38. Take any qualifying filter accepting the
condition. Its value domain is the whole domain by
Section 16.29. The reading of the power set sentence in
Section 10.43 now follows from the power set property
proved in Section 16.29.

For choice make the same reduction, then interpret the
sentence by Section 10.108. Transitivity holds since
every set is admitted. Apply Section 16.30. □
-/

theorem ambient_fixed (supply : UniformSupply (Set.univ : Set (NameTree P)))
    (p : P) : ForcesTheory Set.univ p FixedPart := by
  have closed : ClosedNames (Set.univ : Set (NameTree P)) :=
    fun _ _ _ => trivial
  rintro f (base | rfl | rfl | rfl | rfl | rfl) v hv
  · exact core_forced closed supply p f base v hv
  · exact forced_pairing (fun _ _ _ _ _ => trivial) supply hv p
  · exact forced_union closed (fun _ _ => trivial) supply hv p
  · apply (uniform_semantics supply hv _ p).mpr
    intro B _ _ hp
    unfold TrueAt
    rw [ambient_domain hp, power_read]
    exact ambient_powers
  · exact forces_infinity closed (fun _ => trivial) supply hv p
  · apply (uniform_semantics supply hv _ p).mpr
    intro B _ _ hp
    unfold TrueAt
    rw [ambient_domain hp]
    exact (choice_read (fun _ _ _ _ => trivial) _).mpr ambient_choice

/-!
### 16.32  A consistency calculation inside Lean

**Theorem 16.32.** If the atoms are dense, every
condition forces the combined theory over all names.
The whole domain realizes this theory, so the calculus
of Section 16.7 cannot derive a contradiction from it.

**Proof.** Use Section 16.28 for uniform supply.
Combine Section 16.31 with Section 16.25. Every cut and
every output tree belongs to the collection of all names.

For an actual reading take the natural numbers in their
usual order. Zero lies below every condition and is
an atom since zero refines every pair. Take the filter
supplied at zero. A check name witnesses nonemptiness.
Apply Section 16.11 and identify its value domain by
Section 16.29. Soundness gives the last assertion. □

This uses Lean's own universe of sets and classical
choice. The conclusion concerns our precise formulas
and deduction rules. It supplies no small ground model
and proves no independence statement about ZFC.
-/

theorem ambient_transfer (dense : DenseBelow {a : P | IsForcingAtom a})
    (p : P) : ForcesTheory Set.univ p (FixedPart ∪ SchemaPart) := by
  have closed : ClosedNames (Set.univ : Set (NameTree P)) :=
    fun _ _ _ => trivial
  have supply := supply_of_atoms dense closed
  apply (theory_union _ _ _).mpr
  exact ⟨ambient_fixed supply p,
    schema_transfer closed supply (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) p⟩

theorem ambient_reading : Realizes Set.univ (FixedPart ∪ SchemaPart) := by
  have dense : DenseBelow {a : Nat | IsForcingAtom a} := by
    intro p
    refine ⟨0, ?_, Nat.zero_le _⟩
    exact fun q _ r _ => ⟨0, Nat.zero_le q, Nat.zero_le r⟩
  have supply := supply_of_atoms dense
    (T := Set.univ) (fun _ _ _ => trivial)
  obtain ⟨B, _, truth, hp⟩ := supply 0
  have model := realized_at ⟨checkName 0 ∅, trivial⟩
    (ambient_transfer dense 0) truth hp
  rwa [ambient_domain hp] at model

theorem reading_consistency :
    ConsistentFor ReadingProof (FixedPart ∪ SchemaPart) :=
  model_consistent reading_sound ⟨Set.univ, ambient_reading⟩

/-!
### 16.33  Exercise. No countable dense list

**Problem.** Find an order without a countable dense
list in which every condition forces both parts of the
theory over all names. Establish both assertions for
the same order.

**Difficulty.** ★★★★★

**Conceptual hint.** Atoms can give access to every
dense request even when there are too many incompatible
atoms for a countable list to visit each one.

**Strategy.** Return to the nonempty sets of branches
in Section 12.19. Compare a condition below a singleton
with the singleton itself.

**Solution.** Order these sets by inclusion. Inside
a nonempty condition choose a branch x. Its singleton
refines the condition. Every stronger condition contains
some branch y. Containment in the singleton forces y to
equal x, so the singleton in turn refines that condition.
It is therefore a common refinement of any two stronger
conditions, proving atomicity.

This proves density of the atoms. Section 16.32 gives
the forcing assertion. Any proposed dense sequence
would contradict Section 12.20. □
-/

theorem branch_atoms : DenseBelow {a : BranchCell | IsForcingAtom a} := by
  intro p
  obtain ⟨x, hx⟩ := p.property
  have below : branchPoint x ≤ p := by
    intro y hy
    have e : y = x := hy
    exact e.symm ▸ hx
  refine ⟨branchPoint x, ?_, below⟩
  have refinePoint (q : BranchCell) (h : q ≤ branchPoint x) :
      branchPoint x ≤ q := by
    obtain ⟨y, hy⟩ := q.property
    have e : y = x := h hy
    intro z hz
    have eq : z = x := hz
    exact (e.trans eq.symm) ▸ hy
  exact fun q h r k => ⟨branchPoint x, refinePoint q h, refinePoint r k⟩

theorem unlisted_forcing :
    (¬ ∃ s : Nat → BranchCell, ∀ p, ∃ i, s i ≤ p) ∧
    ∀ p : BranchCell, ForcesTheory Set.univ p (FixedPart ∪ SchemaPart) :=
  ⟨fun ⟨s, hs⟩ => no_dense_list s hs, ambient_transfer branch_atoms⟩

/-!
### 16.34  Exercise. Why all names cannot be listed

**Problem.** Here a *small* index type belongs to
the universe of the slot types. Let L be a family
of names with such an index type. For any selection
predicate B, find a set missing from the values of L.
If there is a condition p, deduce that L misses a name.

**Difficulty.** ★★★★★

**Conceptual hint.** The range of the evaluation map
on this family can itself be presented as one set.

**Strategy.** Use the range construction for a small
family of sets in Mathlib. Test whether that very
range can occur among its entries.

**Solution.** Form x whose members are the values of
the entries of L under B. If x occurs as the value at
index i, that index witnesses membership of x in x,
contrary to irreflexivity. This argument requires
neither a filter nor any closure of the family.

Now let B accept every condition. If L lists every
name, Section 16.29 applied at p puts every set in
the value domain, contradicting the missing set. □

This separates the two routes through the chapter.
Section 16.27 asks for a suitable family of names.
Section 16.32 uses the whole collection, which cannot
itself provide the requested small enumeration.
-/

omit [Preorder P] in
theorem misses_value (L : I → NameTree P) (B : P → Prop) :
    ∃ x : ZFSet.{0}, x ∉ valueDomain B (Set.range L) := by
  let x := ZFSet.range (value B ∘ L)
  refine ⟨x, ?_⟩
  rintro ⟨_, ⟨i, rfl⟩, e⟩
  exact ZFSet.mem_irrefl x (ZFSet.mem_range.mpr ⟨i, e⟩)

omit [Preorder P] in
theorem no_small_roster (p : P) (L : I → NameTree P) :
    Set.range L ≠ Set.univ := by
  obtain ⟨x, hx⟩ := misses_value L (fun _ => True)
  intro e
  rw [e, ambient_domain (A := fun _ => True) (p := p) trivial] at hx
  exact hx trivial

/-!
### 16.35  What a prefix has already selected

Fix a list of names, an acceptance predicate and a name
for a family of sets. We will compare the results of
searching with different lists that keep the same names
and agree below an index k. A block is *hit by the
prefix* if an entry below k has a value in it.

A value is *selected by the prefix* if it is the first
hit of some block at an index below k. This records
an origin for that value. Several blocks can give the
same value, so recording one origin is enough.

**Lemma 16.35.** A value selected by the prefix belongs
to the range of first hits for every continuation.
Conversely, if a block is hit by the prefix, its first
hit in any continuation occurs below k. If that first
hit contributes z, then the original prefix selected z.

**Proof.** Agreement below k includes both the hitting
entry and every earlier miss. Thus the same index
still contributes the same value through the same
block. For the converse, a prefix entry in the block
would contradict the earlier misses of a first hit at
or above k. Its first hit therefore lies below k.
Transfer the hit and its earlier misses back to the
original prefix. □
-/

universe uF9Probe

variable {Probe : Type uF9Probe}

def HitBefore (r : Nat → ZFSet.{0}) (k : Nat) (b : ZFSet.{0}) :=
  ∃ i < k, r i ∈ b

def SelectedBefore (r : Nat → ZFSet.{0}) (k : Nat)
    (x z : ZFSet.{0}) :=
  ∃ b ∈ x, ∃ i < k, FirstIn r b i ∧ r i = z

theorem selected_before_agrees {r s : Nat → ZFSet.{0}} {k : Nat}
    (agree : ∀ i < k, r i = s i) :
    SelectedBefore r k x y ↔ SelectedBefore s k x y := by
  have move {R S : Nat → ZFSet.{0}} (same : ∀ i < k, R i = S i) :
      SelectedBefore R k x y → SelectedBefore S k x y := by
    rintro ⟨b,hb,i,hi,first,eq⟩
    refine ⟨b,hb,i,hi,⟨?_,?_⟩,(same i hi).symm.trans eq⟩
    · rw [← same i hi]
      exact first.1
    · intro j hj
      rw [← same j (Nat.lt_trans hj hi)]
      exact first.2 j hj
  exact ⟨move agree, move (fun i hi => (agree i hi).symm)⟩

theorem first_before {r : Nat → ZFSet.{0}} {k i : Nat}
    (hit : HitBefore r k x) (first : FirstIn r x i) : i < k := by
  obtain ⟨j,hj,mem⟩ := hit
  by_contra late
  exact first.2 j (by omega) mem

/-!
### 16.36  Insert finitely many probes

To avoid selecting a given value, try more entries just
after the fixed prefix. A probe is an index in the
original list. Insert the first m probes in order and
then replay the entire original list. Replaying all of
it retains every name. Inserting only old names keeps
the range from growing.

**Lemma 16.36.** The amended sequence agrees with the
original below k, has the same range and reads probe j
at position k+j for j below m. At position k+m+i it
reads the original entry i.

**Proof.** Divide at k and at k+m. In the first region
read the original entry. In the middle subtract k and
read that probe. In the last subtract k+m. Each case
uses an entry from the original list. Conversely entry
i of the old list is now at k+m+i. These two inclusions
give equality of ranges. □
-/

def insertProbes (L : Nat → Probe) (k m : Nat) (j : Nat → Nat)
    (i : Nat) : Probe :=
  if i < k then L i
  else if i < k + m then L (j (i-k)) else L (i-(k+m))

theorem insert_probes_spec (L : Nat → Probe) (k m : Nat) (j : Nat → Nat) :
    Set.range (insertProbes L k m j) = Set.range L ∧
      (∀ i < k, insertProbes L k m j i = L i) ∧
      (∀ i < m, insertProbes L k m j (k+i) = L (j i)) := by
  refine ⟨?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨i,rfl⟩
      unfold insertProbes
      split
      · exact ⟨i,rfl⟩
      · split
        · exact ⟨j (i-k),rfl⟩
        · exact ⟨i-(k+m),rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨k+m+i,?_⟩
      simp [insertProbes, show ¬k+m+i < k by omega,
        show ¬k+m+i < k+m by omega]
  · intro i hi
    simp [insertProbes, hi]
  · intro i hi
    simp [insertProbes, show ¬k+i < k by omega, show k+i < k+m by omega]

/-!
### 16.37  A finite way to exclude a value

Let r be the sequence of values of L. A finite list
of probes is an *avoidance certificate* for z if every
probe reads a value different from z and the probes
hit each block containing z that the prefix missed.
There may be infinitely many such blocks. A single
probe can hit many of them. The requirement concerns
the size of the list of probes.

**Proposition 16.37.** If the prefix has not selected z
and there is an avoidance certificate, inserting its
probes yields a list whose range of first hits omits z.

**Proof.** Suppose a first hit contributes z to the
new range. If it lies below k, agreement transfers
its contribution to the old prefix. A hit in the
probe segment is impossible because no probe reads z.
So the hit is at or beyond k+m. Its block was missed
by the prefix, since a prior hit there contradicts
firstness. The certificate hits this block somewhere
in the probe segment, again contradicting firstness. □

The proof uses the origin of the hypothetical first
hit, so it applies to overlapping blocks.
-/

def CanAvoid (r : Nat → ZFSet.{0}) (k : Nat)
    (x z : ZFSet.{0}) : Prop :=
  ∃ (m : Nat) (j : Nat → Nat), (∀ i < m, r (j i) ≠ z) ∧
    ∀ b ∈ x, z ∈ b → ¬ HitBefore r k b → ∃ i < m, r (j i) ∈ b

theorem probes_omit (read : Probe → ZFSet.{0}) (L : Nat → Probe)
    {k m : Nat} {j : Nat → Nat} {z u : ZFSet.{0}}
    (old : ¬ SelectedBefore (read ∘ L) k x z)
    (avoid : ∀ i < m, read (L (j i)) ≠ z)
    (cover : ∀ b ∈ x, z ∈ b → ¬ HitBefore (read ∘ L) k b →
      ∃ i < m, read (L (j i)) ∈ b)
    (spec : FirstRange (read ∘ insertProbes L k m j) x u) : z ∉ u := by
  obtain ⟨_,initial,probe⟩ := insert_probes_spec L k m j
  have agree (i : Nat) (hi : i < k) :
      (read ∘ L) i = (read ∘ insertProbes L k m j) i :=
    congrArg read (initial i hi).symm
  intro hz
  obtain ⟨b,hb,i,first,eq⟩ := (spec z).mp hz
  by_cases early : i < k
  · exact old ((selected_before_agrees agree).mpr ⟨b,hb,i,early,first,eq⟩)
  have miss : ¬ HitBefore (read ∘ L) k b := by
    rintro ⟨l,hl,hit⟩
    exact first.2 l (by omega) (agree l hl ▸ hit)
  by_cases mid : i < k+m
  · have h : i-k < m := by omega
    have e : k+(i-k) = i := by omega
    have val := congrArg read (probe (i-k) h)
    rw [e] at val
    exact avoid (i-k) h (val.symm.trans eq)
  obtain ⟨l,hl,hit⟩ := cover b hb (eq ▸ first.1) miss
  apply first.2 (k+l) (by omega)
  change read (insertProbes L k m j (k+l)) ∈ b
  rw [probe l hl]
  exact hit

/-!
### 16.38  Recover the probes from an omission

**Proposition 16.38.** Assume z occurs in the original
list of values. Suppose a second list of the same
range agrees below k and its range of first hits omits
z. Then the original prefix never selected z, and
an avoidance certificate exists.

**Proof.** A prefix selection of z would survive by
Section 16.35. Since the ranges agree, the second list
also contains a first occurrence of z, say at n.
Record the first n entries of the second list using
indices from the original list. Section 9.30 gives
such a record. None of these probes reads z.

If an unhit block containing z had no hit before n,
then n would be its first hit. It would contribute z,
contrary to omission. Therefore there is a hit at an
index below n, which is one of the recorded probes.
This gives simultaneous coverage of every relevant
block. One length n works for all of them. □
-/

theorem omission_certificate {r s : Nat → ZFSet.{0}}
    {k : Nat} {z u : ZFSet.{0}} (same : Set.range s = Set.range r)
    (pre : ∀ i < k, r i = s i) (listed : z ∈ Set.range r)
    (spec : FirstRange s x u) (omitValue : z ∉ u) :
    ¬ SelectedBefore r k x z ∧ CanAvoid r k x z := by
  have occurs : z ∈ Set.range s := same.symm ▸ listed
  obtain ⟨i,hi⟩ := occurs
  have single : s i ∈ ({z} : ZFSet.{0}) := ZFSet.mem_singleton.mpr hi
  obtain ⟨n,first⟩ := first_in_exists single
  have seen (t : Nat) : s t ∈ Set.range r := by
    rw [← same]
    exact ⟨t,rfl⟩
  obtain ⟨xs,agree⟩ := cover_prefix r 0 n s seen
  constructor
  · intro hs
    obtain ⟨b,hb,t,_,ht,e⟩ := (selected_before_agrees pre).mp hs
    exact omitValue ((spec z).mpr ⟨b,hb,t,ht,e⟩)
  · refine ⟨n,pad 0 xs,?_,?_⟩
    · intro t ht eq
      exact first.2 t ht (ZFSet.mem_singleton.mpr ((agree t ht).trans eq))
    · intro b hb hz _
      by_contra none
      have atN := ZFSet.mem_singleton.mp first.1
      have misses (t : Nat) (ht : t < n) : s t ∉ b := by
        intro hit
        exact none ⟨t,ht,agree t ht ▸ hit⟩
      exact omitValue ((spec z).mpr ⟨b,hb,n,⟨atN.symm ▸ hz,misses⟩,atN⟩)

/-!
### 16.39  An omission criterion for the search name

**Theorem 16.39.** Let the list be closed under children,
let t be listed, and suppose uniform truth holds for
the acceptance predicate A. Take z in the range of the
list of values. Some enumeration of the same names
with the same prefix has a search value omitting z
if and only if the prefix has not selected z and an
avoidance certificate exists for the blocks of the
value of t. The criterion applies to overlapping blocks.

**Proof.** The truth and closure hypotheses transfer
by equality of ranges of names. Section 10.100 thus
interprets either search value as the range of first
hits of its sequence of values. A new search value
omitting z gives a certificate by Section 16.38. For
the other direction insert the certificate's probes
between the prefix and a replay of the original names.
By Section 16.36 this changes neither the range nor
the prefix. Apply Section 16.37 to the value of the
new search. □

The code changes the sequence of names and proves a
statement about its value under a fixed A. This avoids
silently replacing an enumeration of names by one of
sets or changing which filter reads the names.
-/

theorem search_omit_iff {L : Nat → NameTree P} {k : Nat} {z : ZFSet.{0}}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (listed : z ∈ Set.range (value A ∘ L)) :
    (∃ J, Set.range J = Set.range L ∧ (∀ i < k, J i = L i) ∧
       z ∉ value A (selectTree J t)) ↔
      ¬ SelectedBefore (value A ∘ L) k (value A t) z ∧
       CanAvoid (value A ∘ L) k (value A t) z := by
  have read {J : Nat → NameTree P} (same : Set.range J = Set.range L) :
      FirstRange (value A ∘ J) (value A t) (value A (selectTree J t)) :=
    select_value (by rw [same]; exact truth) (by rw [same]; exact closed)
      (by rw [same]; exact ht)
  constructor
  · rintro ⟨J,same,pre,omitValue⟩
    have ranges : Set.range (value A ∘ J) = Set.range (value A ∘ L) := by
      simp only [Set.range_comp, same]
    exact omission_certificate ranges
      (fun i hi => congrArg (value A) (pre i hi).symm) listed
      (read same) omitValue
  · rintro ⟨old,m,j,avoid,cover⟩
    obtain ⟨same,pre,_⟩ := insert_probes_spec L k m j
    exact ⟨_,same,pre,probes_omit (value A) L old avoid cover (read same)⟩

/-!
### 16.40  Exercise. When every continuation includes a value

**Problem.** Suppose a value z occurs in the original
list. Under the assumptions of Section 16.39, characterize
when every continuation contributes z. Then prove that
if the family contains the singleton of z, every
continuation contributes z, including at prefix length
zero.

**Difficulty.** ★★★★

**Conceptual hint.** Universal membership is the denial
of an omission. A certificate cannot cover a missed
singleton using values different from its member.

**Strategy.** Negate the equivalence in Section 16.39.
For the singleton, split according to whether the
prefix has already hit it.

**Solution.** There is universal membership exactly when
the prefix has already selected z or no avoidance
certificate exists. This follows by classical logic from
Section 16.39. If the prefix hits the singleton at i,
choose its first hit at j. The earlier misses imply
j is at most i. The sole member read at j is z, so
the prefix selected it. If the prefix misses the
singleton, the certificate would have to contain some
probe reading a member of that singleton. That member
is z, contradicting the avoidance test. □
-/

theorem search_unavoidable_iff {L : Nat → NameTree P}
    {k : Nat} {z : ZFSet.{0}}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (listed : z ∈ Set.range (value A ∘ L)) :
    (∀ J, Set.range J = Set.range L → (∀ i < k, J i = L i) →
      z ∈ value A (selectTree J t)) ↔
        SelectedBefore (value A ∘ L) k (value A t) z ∨
          ¬ CanAvoid (value A ∘ L) k (value A t) z := by
  have criterion := search_omit_iff (k := k) truth closed ht listed
  constructor
  · intro all
    by_cases h : SelectedBefore (value A ∘ L) k (value A t) z
    · exact Or.inl h
    · refine Or.inr fun cert => ?_
      obtain ⟨J,same,pre,missing⟩ := criterion.mpr ⟨h,cert⟩
      exact missing (all J same pre)
  · intro unavoidable J same pre
    by_contra missing
    obtain ⟨old,cert⟩ := criterion.mp ⟨J,same,pre,missing⟩
    exact unavoidable.elim old (fun no => no cert)

theorem singleton_unavoidable {r : Nat → ZFSet.{0}} {k : Nat}
    (hb : ({y} : ZFSet.{0}) ∈ x) :
    SelectedBefore r k x y ∨ ¬ CanAvoid r k x y := by
  by_cases hit : HitBefore r k ({y} : ZFSet.{0})
  · obtain ⟨i,hi,mem⟩ := hit
    obtain ⟨n,first⟩ := first_in_exists mem
    exact Or.inl ⟨_,hb,n,first_before ⟨i,hi,mem⟩ first,first,
      ZFSet.mem_singleton.mp first.1⟩
  · refine Or.inr ?_
    rintro ⟨m,j,avoid,cover⟩
    obtain ⟨i,hi,mem⟩ := cover _ hb (ZFSet.mem_singleton.mpr rfl) hit
    exact avoid i hi (ZFSet.mem_singleton.mp mem)

/-!
### 16.41  Infinitely many blocks with a common member

A singleton block prevents omission in Section 16.40.
An infinite family can prevent omission even if every
block contains two distinct elements. Take a fixed value
z and an injective sequence c of companions with
c(n) different from z. Include the pair of z and c(n)
for every n. Call this the family of pairs.

**Proposition 16.41.** At prefix length zero, the family
of pairs has no avoidance certificate for z, for any
sequence of values r.

**Proof.** Each pair contains z and no block has a hit
in the empty prefix. A certificate would have to hit
every pair using entries different from z. In the
pair indexed by n the only remaining entry is c(n).
Thus the finite range of the probes would contain
every companion. Injectivity gives an infinite range
of companions, contradicting containment in that
finite range. □

The reason in this example is the number of alternative
entries required simultaneously. At the empty prefix, a
single pair can avoid selecting z if its companion occurs
on the list and differs from z. See Section 16.45.
-/

noncomputable def companionPairs (z : ZFSet.{0}) (c : Nat → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (fun n => ({z, c n} : ZFSet.{0}))

theorem companion_pairs_branch {z : ZFSet.{0}} {c : Nat → ZFSet.{0}}
    (distinct : ∀ n, z ≠ c n) :
    ∀ b ∈ companionPairs z c, branchesAt b := by
  intro b hb
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hb
  exact ⟨z,ZFSet.mem_pair.mpr (Or.inl rfl),
    c n,ZFSet.mem_pair.mpr (Or.inr rfl),distinct n⟩

theorem companion_pairs_no_certificate
    (r : Nat → ZFSet.{0}) (z : ZFSet.{0}) {c : Nat → ZFSet.{0}}
    (distinct : Function.Injective c) :
    ¬ CanAvoid r 0 (companionPairs z c) z := by
  rintro ⟨m,j,avoid,cover⟩
  have inside : Set.range c ⊆ (fun i => r (j i)) '' Set.Iio m := by
    rintro _ ⟨n,rfl⟩
    have block : ({z, c n} : ZFSet.{0}) ∈ companionPairs z c :=
      ZFSet.mem_range.mpr ⟨n,rfl⟩
    have hz : z ∈ ({z, c n} : ZFSet.{0}) :=
      ZFSet.mem_pair.mpr (Or.inl rfl)
    have miss : ¬ HitBefore r 0 ({z, c n} : ZFSet.{0}) := by
      rintro ⟨i,hi,_⟩
      exact Nat.not_lt_zero i hi
    obtain ⟨i,hi,hit⟩ := cover _ block hz miss
    rcases ZFSet.mem_pair.mp hit with eq | eq
    · exact False.elim (avoid i hi eq)
    · exact ⟨i,hi,eq⟩
  exact (Set.infinite_range_of_injective distinct)
    (((Set.finite_Iio m).image (fun i => r (j i))).subset inside)

/-!
### 16.42  Exercise. Zero is selected without a singleton block

**Problem.** Form one block from zero and each positive
finite ordinal. Prove that every block has two distinct
elements. For every list containing zero, prove that
every range of first hits for this family contains zero.

**Difficulty.** ★★★★★

**Conceptual hint.** Before the first occurrence of
zero the list can visit only finitely many distinct
positive ordinals.

**Strategy.** Use the successor indices of the finite
ordinals as companions. Apply Section 16.38 to the
list compared with itself if zero is omitted.

**Solution.** The finite-ordinal map is injective by
Section 10.46. Its value at zero is the empty set and
none of the successor indices is zero. Thus the
companions are distinct from zero and from one another.
Section 16.41 shows that every block has two distinct
members. If the range omitted zero, compare the list
with itself at prefix length zero. Section 16.38
would give a finite avoidance certificate. This
contradicts the second assertion of Section 16.41. □

The test exhibits an unavoidable member even in the
absence of any block containing just that member.
-/

theorem zero_first_hit_of_companions
    {r : Nat → ZFSet.{0}} {u : ZFSet.{0}}
    (listed : (∅ : ZFSet.{0}) ∈ Set.range r)
    (spec : FirstRange r (companionPairs ∅ (fun n => finiteOrd (n+1))) u) :
    (∀ b ∈ companionPairs ∅ (fun n => finiteOrd (n+1)), branchesAt b) ∧
      (∅ : ZFSet.{0}) ∈ u := by
  have inj : Function.Injective (fun n => finiteOrd (n+1)) := by
    intro m n e
    exact Nat.succ.inj (finiteOrd_injective e)
  constructor
  · apply companion_pairs_branch
    intro n e
    have eq : finiteOrd 0 = finiteOrd (n+1) := e
    exact Nat.succ_ne_zero n (finiteOrd_injective eq).symm
  · by_contra absent
    have cert := (omission_certificate (k := 0) rfl
      (fun _ _ => rfl) listed spec absent).2
    exact companion_pairs_no_certificate r ∅ inj cert

/-!
### 16.43  Which values can appear?

For an already fixed prefix, call z an *unhit member*
if z belongs to a block that no entry of the prefix
meets. Membership in another block that has already
been hit does not affect this test.

**Theorem 16.43.** Assume the range of names is closed
under children, admits t and satisfies uniform truth.
Then z can occur in the value of the search after a
same-range continuation of the prefix if and only if
the prefix already selects z or z is an unhit member.

**Proof.** If the new search selects z, let b and i
be its witnessing block and first index. At an index
inside the prefix, firstness and the entry value
transfer back by Section 16.35. Otherwise b has no hit
inside the prefix, since such a hit would precede i.
Thus b witnesses that z is an unhit member.

Conversely, an existing prefix selection contributes
to the original search. For an unhit member, apply
Section 16.26t to its block. Inserting a name for z
at the end of the prefix makes z the first hit of
that block. The transitivity used in Section 16.26t
supplies a name for z from the list. □
-/

def UnhitMember (r : Nat → ZFSet.{0}) (k : Nat)
    (x z : ZFSet.{0}) : Prop :=
  ∃ b ∈ x, z ∈ b ∧ ¬ HitBefore r k b

theorem search_possible_iff {L : Nat → NameTree P}
    {k : Nat} {z : ZFSet.{0}}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L) :
    (∃ J, Set.range J = Set.range L ∧ (∀ i < k, J i = L i) ∧
       z ∈ value A (selectTree J t)) ↔
      SelectedBefore (value A ∘ L) k (value A t) z ∨
        UnhitMember (value A ∘ L) k (value A t) z := by
  constructor
  · rintro ⟨J,same,pre,mem⟩
    have spec : FirstRange (value A ∘ J) (value A t)
        (value A (selectTree J t)) :=
      select_value (by rw [same]; exact truth)
        (by rw [same]; exact closed) (by rw [same]; exact ht)
    obtain ⟨b,hb,i,first,entry⟩ := (spec z).mp mem
    by_cases early : i < k
    · have eq (j : Nat) (hj : j < k) :
          (value A ∘ L) j = (value A ∘ J) j :=
        congrArg (value A) (pre j hj).symm
      exact Or.inl ((selected_before_agrees eq).mpr
        ⟨b,hb,i,early,first,entry⟩)
    · refine Or.inr ⟨b,hb,entry ▸ first.1,?_⟩
      rintro ⟨j,hj,hit⟩
      apply first.2 j (by omega)
      change value A (J j) ∈ b
      rw [pre j hj]
      exact hit
  · rintro (selected | ⟨b,hb,hz,miss⟩)
    · obtain ⟨b,hb,i,_,hi,entry⟩ := selected
      exact ⟨L,rfl,fun _ _ => rfl,
        (select_value truth closed ht z).mpr ⟨b,hb,i,hi,entry⟩⟩
    · exact reveal_member truth closed ht hb hz
        (fun i hi hit => miss ⟨i,hi,hit⟩)

/-!
### 16.44  The two tests for a changing value

A difference between two search values supplies a
member of one that is absent from the other. Thus
instability is witnessed by a single value even when
both search values are infinite.

**Theorem 16.44.** Keep the assumptions of Section 16.43.
The search is stable at k exactly when every unhit member
that the prefix has not selected lacks a finite avoidance
certificate.

**Proof.** A possible value always belongs to the range
of values of the original list. Indeed, any first hit in
a continuation gives its index there, and the two lists
have the same range of names. Under stability, reveal an
unhit member by Section 16.43. If it is not selected by
the prefix but has a certificate, Section 16.39 supplies
a continuation omitting it. The two values of the
search then disagree.

For the converse, take any value appearing in any
continuation. By Section 16.43 it is either already
selected or an unhit member. In the latter case the
hypothesis gives the absence of a certificate unless it
was already selected. Section 16.40 therefore puts that
value in every continuation. Apply this to both directions
of the membership comparison with the original search. □
-/

theorem search_member_is_listed {L J : Nat → NameTree P} {z : ZFSet.{0}}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (eq : Set.range J = Set.range L)
    (hz : z ∈ value A (selectTree J t)) :
    z ∈ Set.range (value A ∘ L) := by
  have spec : FirstRange (value A ∘ J) (value A t)
      (value A (selectTree J t)) :=
    select_value (by rw [eq]; exact truth)
      (by rw [eq]; exact closed) (by rw [eq]; exact ht)
  obtain ⟨_,_,i,_,entry⟩ := (spec z).mp hz
  have ranges : Set.range (value A ∘ J) = Set.range (value A ∘ L) := by
    simp only [Set.range_comp, eq]
  rw [← ranges]
  exact ⟨i,entry⟩

theorem stable_iff_no_avoidable_unhit {L : Nat → NameTree P} {k : Nat}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L) :
    stableAt A L t k ↔
      ∀ z, UnhitMember (value A ∘ L) k (value A t) z →
        ¬ SelectedBefore (value A ∘ L) k (value A t) z →
        ¬ CanAvoid (value A ∘ L) k (value A t) z := by
  constructor
  · intro stable z unhit notSelected avoid
    obtain ⟨J,hJ,pJ,yes⟩ := (search_possible_iff truth closed ht).mpr
      (Or.inr unhit)
    obtain ⟨K,hK,pK,no⟩ :=
      (search_omit_iff truth closed ht (search_member_is_listed truth closed ht hJ yes)).mpr
        ⟨notSelected,avoid⟩
    rw [stable J hJ pJ] at yes
    rw [stable K hK pK] at no
    exact no yes
  · intro condition
    have every {J : Nat → NameTree P} {z : ZFSet.{0}}
        (eq : Set.range J = Set.range L) (pre : ∀ i < k, J i = L i)
        (hz : z ∈ value A (selectTree J t)) :
        ∀ K, Set.range K = Set.range L → (∀ i < k, K i = L i) →
          z ∈ value A (selectTree K t) := by
      apply (search_unavoidable_iff truth closed ht (search_member_is_listed truth closed ht eq hz)).mpr
      rcases (search_possible_iff truth closed ht).mp
          ⟨J,eq,pre,hz⟩ with selected | unhit
      · exact Or.inl selected
      · by_cases s : SelectedBefore (value A ∘ L) k (value A t) z
        · exact Or.inl s
        · exact Or.inr (condition z unhit s)
    intro J same pre
    apply ZFSet.ext
    intro z
    exact ⟨fun hz => every same pre hz L rfl (fun _ _ => rfl),
      fun hz => every rfl (fun _ _ => rfl) hz J same pre⟩

/-!
### 16.45  Finite companion families

The infinite example required infinitely many probes.
Here c is a family indexed by the first n natural numbers.
Form the set of pairs of z with the entries of c.
Repeated companions produce the same block.

**Proposition 16.45.** At the empty prefix a finite family
of companion pairs admits an avoidance certificate for z
exactly when every companion differs from z and occurs
on the value list.

**Proof.** A probe for the block indexed by i must read
its companion c(i), since z is forbidden. This proves both
requirements for each i. Conversely, for each companion
choose an index where it occurs. Use these n indices as
the probes, keeping repetitions if there are any.
Each probe avoids z and each block is met by the probe
for one of its indices. If n is zero there are no blocks
and the certificate has length zero. □
-/

noncomputable def finiteCompanionPairs {n : Nat}
    (z : ZFSet.{0}) (c : Fin n → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (fun i => ({z, c i} : ZFSet.{0}))

theorem finite_companions_avoid_iff {n : Nat} {z : ZFSet.{0}}
    {r : Nat → ZFSet.{0}} {c : Fin n → ZFSet.{0}} :
    CanAvoid r 0 (finiteCompanionPairs z c) z ↔
      ∀ i, c i ≠ z ∧ c i ∈ Set.range r := by
  constructor
  · rintro ⟨m,j,avoid,cover⟩ i
    have block : ({z, c i} : ZFSet.{0}) ∈ finiteCompanionPairs z c :=
      ZFSet.mem_range.mpr ⟨i,rfl⟩
    have hz : z ∈ ({z, c i} : ZFSet.{0}) :=
      ZFSet.mem_pair.mpr (Or.inl rfl)
    have miss : ¬ HitBefore r 0 ({z, c i} : ZFSet.{0}) := by
      rintro ⟨l,hl,_⟩
      exact Nat.not_lt_zero l hl
    obtain ⟨l,hl,hit⟩ := cover _ block hz miss
    rcases ZFSet.mem_pair.mp hit with shared | companion
    · exact False.elim (avoid l hl shared)
    · exact ⟨fun eq => avoid l hl (companion.trans eq),⟨j l,companion⟩⟩
  · intro all
    let index (i : Fin n) : Nat := Classical.choose (all i).2
    have access (i : Fin n) : r (index i) = c i :=
      Classical.choose_spec (all i).2
    let j (i : Nat) : Nat := if hi : i < n then index ⟨i,hi⟩ else 0
    have read (i : Nat) (hi : i < n) : r (j i) = c ⟨i,hi⟩ := by
      rw [show j i = index ⟨i,hi⟩ by simp [j,hi]]
      exact access ⟨i,hi⟩
    refine ⟨n,j,?_,?_⟩
    · intro i hi
      rw [read i hi]
      exact (all ⟨i,hi⟩).1
    · intro b hb _ _
      obtain ⟨i,e⟩ := ZFSet.mem_range.mp hb
      have mem : r (j i) ∈ ({z,c i} : ZFSet.{0}) :=
        ZFSet.mem_pair.mpr (Or.inr (read i i.isLt))
      exact ⟨i,i.isLt,e ▸ mem⟩

/-!
### 16.46  Exercise. Changing the shared value with a finite family

**Problem.** Suppose the name t evaluates to a family of
finitely many companion pairs and at least one pair is
present. Suppose each companion differs from z and is
listed among the values. Under the closure and truth
assumptions of Section 16.43, show that the search can
both include and omit z when the prefix is empty.

**Difficulty.** ★★★★

**Conceptual hint.** At prefix length zero, every block
is unhit and no value has been selected.

**Strategy.** Get an appearance witness from a single
block and obtain an omission certificate from the
whole finite family.

**Solution.** Take any companion index. Its pair belongs
to the family and contains z, so Section 16.43 provides
a continuation whose search includes z. The range lemma
in Section 16.44 puts z in the range of the original list. The companions give a certificate by
Section 16.45. As the prefix is empty it cannot select z.
Section 16.39 gives a second continuation omitting z.
Thus the search cannot be stable at the empty prefix. □
-/

theorem finite_companions_unstable {L : Nat → NameTree P}
    {n : Nat} {z : ZFSet.{0}} {c : Fin n → ZFSet.{0}} (seed : Fin n)
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (family : value A t = finiteCompanionPairs z c)
    (companions : ∀ i, c i ≠ z ∧ c i ∈ Set.range (value A ∘ L)) :
    (∃ J, Set.range J = Set.range L ∧ z ∈ value A (selectTree J t)) ∧
    (∃ K, Set.range K = Set.range L ∧ z ∉ value A (selectTree K t)) ∧
    ¬ stableAt A L t 0 := by
  have block : ({z,c seed} : ZFSet.{0}) ∈ value A t := by
    rw [family]
    exact ZFSet.mem_range.mpr ⟨seed,rfl⟩
  have seen : UnhitMember (value A ∘ L) 0 (value A t) z := by
    refine ⟨_,block,ZFSet.mem_pair.mpr (Or.inl rfl),?_⟩
    rintro ⟨i,hi,_⟩
    exact Nat.not_lt_zero i hi
  obtain ⟨J,hJ,pJ,yes⟩ := (search_possible_iff truth closed ht).mpr (Or.inr seen)
  have listed := search_member_is_listed truth closed ht hJ yes
  have notSelected : ¬ SelectedBefore (value A ∘ L) 0 (value A t) z := by
    rintro ⟨_,_,i,hi,_⟩
    exact Nat.not_lt_zero i hi
  have avoid : CanAvoid (value A ∘ L) 0 (value A t) z := by
    rw [family]
    exact finite_companions_avoid_iff.mpr companions
  obtain ⟨K,hK,pK,no⟩ := (search_omit_iff truth closed ht listed).mpr
    ⟨notSelected,avoid⟩
  refine ⟨⟨J,hJ,yes⟩,⟨K,hK,no⟩,?_⟩
  intro stable
  rw [stable J hJ pJ] at yes
  rw [stable K hK pK] at no
  exact no yes

/-!
### 16.47  Exercise. One missing companion

**Problem.** Consider any list of values containing z.
If a companion c in the finite family never occurs on
this list, show that z belongs to the range of first hits
for that family. The list is arbitrary here. It need not
come from a child-closed family of names.

**Difficulty.** ★★★

**Conceptual hint.** The block containing the missing
companion is still hit at an occurrence of z.

**Strategy.** Use the first index hitting that one
block and check the two possible outcomes at the hit.

**Solution.** Choose the block given by the index of the
missing companion. An occurrence of z hits the block.
Take the earliest hit using Section 10.94. Its value
cannot be the missing companion, since the hit itself
would witness an index for it. It must therefore be z,
which is in the range of first hits by definition. □
-/

theorem missing_companion_first_hit {n : Nat} {z u : ZFSet.{0}}
    {r : Nat → ZFSet.{0}} {c : Fin n → ZFSet.{0}} (seed : Fin n)
    (missing : c seed ∉ Set.range r) (listed : z ∈ Set.range r)
    (spec : FirstRange r (finiteCompanionPairs z c) u) : z ∈ u := by
  obtain ⟨i,entry⟩ := listed
  have hit : r i ∈ ({z,c seed} : ZFSet.{0}) :=
    ZFSet.mem_pair.mpr (Or.inl entry)
  obtain ⟨j,first⟩ := first_in_exists hit
  have chosen : r j = z := by
    rcases ZFSet.mem_pair.mp first.1 with shared | other
    · exact shared
    · exact False.elim (missing ⟨j,other⟩)
  have block : ({z,c seed} : ZFSet.{0}) ∈ finiteCompanionPairs z c :=
    ZFSet.mem_range.mpr ⟨seed,rfl⟩
  exact (spec z).mpr ⟨_,block,j,first,chosen⟩

/-!
### 16.48  Inheriting an unavoidable value

A certificate for a family can be used after removing
blocks. The entries of the list and the prefix stay
fixed, so the removal deletes coverage requirements
without changing any of the remaining ones.

**Lemma 16.48.** If every block of x belongs to y, a
certificate for y is a certificate for x with the same
probes. Consequently, if a family contains all the
pairs of z with an injective sequence of companions,
every first-hit range for a list containing z includes z.

**Proof.** Retain the indices and their avoidance
condition. Apply the old coverage condition to each
unhit block in the smaller family. For the consequence,
an omission would give a certificate at the empty
prefix by Section 16.38, using the list itself as
both enumerations. Restrict it to the companion
pairs and apply Section 16.41. □
-/

theorem restrict_avoidance {r : Nat → ZFSet.{0}}
    {k : Nat} {x y z : ZFSet.{0}}
    (sub : ∀ b ∈ x, b ∈ y) (certificate : CanAvoid r k y z) :
    CanAvoid r k x z := by
  obtain ⟨m,j,avoid,cover⟩ := certificate
  exact ⟨m,j,avoid,fun b hb hz miss => cover b (sub b hb) hz miss⟩

theorem infinite_companions_are_unavoidable
    {r c : Nat → ZFSet.{0}} {x z u : ZFSet.{0}}
    (inj : Function.Injective c)
    (blocks : ∀ b ∈ companionPairs z c, b ∈ x)
    (listed : z ∈ Set.range r) (spec : FirstRange r x u) : z ∈ u := by
  by_contra absent
  have cert := (omission_certificate (k := 0) rfl
    (fun _ _ => rfl) listed spec absent).2
  exact companion_pairs_no_certificate r z inj (restrict_avoidance blocks cert)

/-!
### 16.49  The family of all distinct pairs

Let c be an injective sequence of values. For each
pair of different indices, include the two-element
set of the corresponding values. The order of the
indices has no effect on that block.

**Theorem 16.49.** If every entry of c occurs on r,
the range of first hits on this family consists of
exactly the entries of c.

**Proof.** Each first hit belongs to one pair and hence
is an entry of c. Conversely fix c(i). For its companions
use c(i+1+n) as n varies. This sequence is injective.
Each pair of c(i) with a companion belongs to the family
because the companion index is strictly greater than i.
Apply Section 16.48. This argument permits extra entries
on r, since they cannot hit any of the blocks. □
-/

noncomputable def distinctIndexPairs (c : Nat → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (fun ij : {p : Nat × Nat // p.1 ≠ p.2} =>
    ({c ij.val.1,c ij.val.2} : ZFSet.{0}))

theorem distinct_pairs_first_range
    {r c : Nat → ZFSet.{0}} {u : ZFSet.{0}}
    (inj : Function.Injective c) (listed : ∀ n, c n ∈ Set.range r)
    (spec : FirstRange r (distinctIndexPairs c) u) :
    ∀ z, z ∈ u ↔ z ∈ Set.range c := by
  intro z
  constructor
  · intro h
    obtain ⟨b,hb,i,first,entry⟩ := (spec z).mp h
    obtain ⟨ij,rfl⟩ := ZFSet.mem_range.mp hb
    have mem : z ∈ ({c ij.val.1,c ij.val.2} : ZFSet.{0}) := entry ▸ first.1
    rcases ZFSet.mem_pair.mp mem with left | right
    · exact ⟨ij.val.1,left.symm⟩
    · exact ⟨ij.val.2,right.symm⟩
  · rintro ⟨i,rfl⟩
    let tail (n : Nat) := c (i+1+n)
    have tailInj : Function.Injective tail := by
      intro m n e
      change c (i+1+m) = c (i+1+n) at e
      have eq := inj e
      omega
    apply infinite_companions_are_unavoidable tailInj _ (listed i) spec
    intro b hb
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hb
    let ij : {p : Nat × Nat // p.1 ≠ p.2} :=
      ⟨(i,i+1+n),by change i ≠ i+1+n; omega⟩
    exact ZFSet.mem_range.mpr ⟨ij,rfl⟩

/-!
### 16.50  Exercise. Stable search with infinitely many branching blocks

**Problem.** Suppose t evaluates to the family in
Section 16.49 and the original list includes every
value of c. Under the closure and truth assumptions
of Section 16.43, show stability for every prefix,
including the empty prefix.
Prove also that infinitely many blocks contain two
different members. Explain why this does not conflict
with Section 16.26w.

**Difficulty.** ★★★★★

**Conceptual hint.** Change the order of the list while
retaining its range. Which set does Section 16.49 recover?

**Strategy.** For the infinite family of blocks, keep
one index at zero and vary its partner through the
positive indices.

**Solution.** The range of evaluated names is unchanged
by a same-range continuation, so both search values
have the same members by Section 16.49. The argument
works for every prefix length. For each n the block with indices zero and
n+1 contains two distinct elements by injectivity.
Equality of two such blocks puts c(m+1) in the pair
of c(0) with c(n+1). The first alternative contradicts
injectivity and the second yields m=n. Thus these
blocks have infinite range. The blocks intersect at
c(0), so the separation hypothesis of Section 16.26w
is absent. □
-/

theorem stable_distinct_pairs {L : Nat → NameTree P}
    {c : Nat → ZFSet.{0}} (inj : Function.Injective c)
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (family : value A t = distinctIndexPairs c)
    (listed : ∀ n, c n ∈ Set.range (value A ∘ L)) :
    (∀ k, stableAt A L t k) ∧ {b | b ∈ value A t ∧ branchesAt b}.Infinite ∧
      ¬ SeparateBlocks (value A t) := by
  constructor
  · intro _ J same _
    have alt : FirstRange (value A ∘ J) (distinctIndexPairs c)
        (value A (selectTree J t)) := by
      rw [← family]
      exact select_value (by rw [same]; exact truth)
        (by rw [same]; exact closed) (by rw [same]; exact ht)
    have original : FirstRange (value A ∘ L) (distinctIndexPairs c)
        (value A (selectTree L t)) := by
      rw [← family]
      exact select_value truth closed ht
    have ranges : Set.range (value A ∘ J) = Set.range (value A ∘ L) := by
      simp only [Set.range_comp, same]
    have listedJ (n : Nat) : c n ∈ Set.range (value A ∘ J) := by
      rw [ranges]
      exact listed n
    apply ZFSet.ext
    intro z
    exact (distinct_pairs_first_range inj listedJ alt z).trans
      (distinct_pairs_first_range inj listed original z).symm
  · let block (n : Nat) := ({c 0,c (n+1)} : ZFSet.{0})
    have fst (n : Nat) : c 0 ∈ block n := ZFSet.mem_pair.mpr (Or.inl rfl)
    have snd (n : Nat) : c (n+1) ∈ block n := ZFSet.mem_pair.mpr (Or.inr rfl)
    have distinct (n : Nat) : c 0 ≠ c (n+1) := by
      intro eq
      exact Nat.succ_ne_zero n (inj eq).symm
    have blockInj : Function.Injective block := by
      intro m n eq
      have mem : c (m+1) ∈ block n := eq ▸ snd m
      rcases ZFSet.mem_pair.mp mem with left | right
      · exact False.elim (distinct m left.symm)
      · exact Nat.succ.inj (inj right)
    have admitted (n : Nat) : block n ∈ value A t := by
      rw [family]
      let ij : {p : Nat × Nat // p.1 ≠ p.2} :=
        ⟨(0,n+1),by change 0 ≠ n+1; omega⟩
      exact ZFSet.mem_range.mpr ⟨ij,rfl⟩
    constructor
    · apply (Set.infinite_range_of_injective blockInj).mono
      rintro b ⟨n,rfl⟩
      exact ⟨admitted n,⟨c 0,fst n,c (n+1),snd n,distinct n⟩⟩
    · intro separated
      have eq := separated (block 0) (admitted 0) (block 1) (admitted 1)
        (c 0) (fst 0) (fst 1)
      exact (by decide : (0 : Nat) ≠ 1) (blockInj eq)

/-!
### 16.51  Countably branching presentations

In Section 16.26d a closure row asks for every child
of one name. There may be uncountably many slots at
that name. We impose a condition on its presentation:
the slot type at its root is countable and every child
has the same property. Since name trees are well
founded, this asks for countability at every node.
It concerns the slot types, independently of how many
different values the children may have.

**Example.** A leaf has this property. Its slots form
the empty type, so the child requirement is vacuous.
The guarded pair of two such names also has the
property. Its Boolean slots are finite, and each
child is one of the two supplied names. □
-/

inductive CountablyBranching {X : Type} : NameTree X → Prop
  | node {t : NameTree X} (small : Countable (slots t))
      (down : ∀ i : slots t, CountablyBranching (childAt t i)) :
      CountablyBranching t

theorem countably_branching_slots {X : Type} {t : NameTree X}
    (h : CountablyBranching t) : Countable (slots t) := by
  cases h with
  | node small _ => exact small

theorem countably_branching_child {X : Type} {t : NameTree X}
    (h : CountablyBranching t) (i : slots t) :
    CountablyBranching (childAt t i) := by
  cases h with
  | node _ down => exact down i

theorem leaf_countably_branching (X : Type) :
    CountablyBranching (leaf X) := by
  refine .node (inferInstanceAs (Countable Empty)) ?_
  intro i
  change Empty at i
  exact i.elim

theorem pair_countably_branching {X : Type} (p : X) {s t : NameTree X}
    (hs : CountablyBranching s) (ht : CountablyBranching t) :
    CountablyBranching (pairTree p s t) := by
  refine .node (inferInstanceAs (Countable Bool)) ?_
  intro i
  change Bool at i
  cases i
  · exact ht
  · exact hs

/-!
### 16.52  Countably many paths for a union

Assume the condition type is countable. A slot of the
union name records the first and second edges of a path
from its input, together with a condition below both
labels. There can be several such conditions for one
path, so we count slots with the condition included.

**Proposition.** The union of a countably branching
presentation is countably branching.

**Proof.** There are countably many first slots. For
each first slot there are countably many second slots.
For each pair the admissible conditions form a subtype
of the countable condition type. The dependent sums
are therefore countable. A child of the union name is
a grandchild of the original name and inherits the
property by two applications of the child clause. □
-/

theorem union_countably_branching [Countable P] {t : NameTree P}
    (h : CountablyBranching t) : CountablyBranching (unionTree t) := by
  let : Countable (slots t) := countably_branching_slots h
  let : ∀ i : slots t, Countable (slots (childAt t i)) :=
    fun i => countably_branching_slots (countably_branching_child h i)
  refine .node (inferInstanceAs (Countable (PathSlot t))) ?_
  intro u
  change PathSlot t at u
  exact countably_branching_child (countably_branching_child h u.1) u.2.1

/-!
### 16.53  A collector with explicit slot types

Section 10.49 uses a check name for each finite ordinal.
Equality of evaluated sets gives no direct information
about the slot types of their chosen presentations.
Instead, for the ordinal at stage n use the slots
0 through n−1. Give each slot the common label b and
attach the preceding presentation indexed by that slot.
At stage zero there are no slots. The new collector
has one child for each natural number.

**Proposition.** All these presentations are countably
branching.

**Proof.** Strong induction on n supplies the property
for the children, and the root slot type is finite.
For the collector its slots are the natural numbers,
and each child is one of the presentations just proved
countably branching. □
-/

def indexedOrdinal {X : Type} (b : X) (n : Nat) : NameTree X :=
  guarded (fun _ : Fin n => b) (fun i => indexedOrdinal b i.val)
termination_by n
decreasing_by exact i.isLt

def indexedCollector {X : Type} (b : X) : NameTree X :=
  guarded (fun _ : Nat => b) (indexedOrdinal b)

theorem indexedOrdinal_countably_branching {X : Type} (b : X) (n : Nat) :
    CountablyBranching (indexedOrdinal b n) := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  rw [indexedOrdinal]
  refine .node (inferInstanceAs (Countable (Fin n))) ?_
  intro i
  change Fin n at i
  exact ih i.val i.isLt

theorem indexedCollector_countably_branching {X : Type} (b : X) :
    CountablyBranching (indexedCollector b) :=
  .node (inferInstanceAs (Countable Nat)) (indexedOrdinal_countably_branching b)

/-!
### 16.53a  Recognizing the evaluated ordinal collector

The slot types in Section 16.53 serve to enumerate
children before any filter is chosen. After accepting
the common label we can compare the values with the
ordinary check names of Section 10.49.

**Proposition.** If the common label b is accepted, the
presentation at n evaluates to the nth finite ordinal,
and the two ordinal collectors at b have equal values.

**Proof.** Use strong induction on n. Membership in
the value requires a slot i less than n whose child
has the proposed member as its value. Acceptance of b
makes the label test automatic. The induction hypothesis
evaluates that child. This is the membership criterion
of Section 10.45, so extensionality gives equality.
At the collector, the same test ranges over all natural
numbers. Comparing with the ordinary collector gives
equality of values by extensionality. □
-/

theorem indexedOrdinal_value {X : Type} {B : X → Prop} {b : X}
    (hb : B b) (n : Nat) : value B (indexedOrdinal b n) = finiteOrd n := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  rw [indexedOrdinal]
  apply ZFSet.ext
  intro z
  rw [value_mem, finiteOrd_mem]
  change (∃ i : Fin n, B b ∧ value B (indexedOrdinal b i.val) = z) ↔ _
  constructor
  · rintro ⟨i, _, e⟩
    exact ⟨i.val, i.isLt, (ih i.val i.isLt).symm.trans e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨⟨i, hi⟩, hb, (ih i hi).trans e⟩

theorem indexedCollector_value {X : Type} {B : X → Prop} {b : X}
    (hb : B b) : value B (indexedCollector b) = value B (collectOrd b) := by
  apply ZFSet.ext
  intro z
  rw [value_mem, collectOrd_mem hb]
  change (∃ n : Nat, B b ∧ value B (indexedOrdinal b n) = z) ↔ _
  constructor
  · rintro ⟨n, _, e⟩
    exact ⟨n, (indexedOrdinal_value hb n).symm.trans e⟩
  · rintro ⟨n, e⟩
    exact ⟨n, hb, (indexedOrdinal_value hb n).trans e⟩

/-!
### 16.54  A queue of local construction requests

A presented name is a name together with a proof
that it is countably branching. Its slots may be empty,
so use a surjection from the natural numbers onto the
type of optional slots. For a present slot return its
child, and for an absent slot retain the input itself.
The absent option makes this possible even at a leaf.

Given a list of presented names, use a code consisting
of a tag, a condition and two indices. Tag zero keeps
a named input. Tag one requests a child with the
second index as a slot code. Tag two requests a union,
and tag three pairs the two named inputs. Higher tags
insert the indexed collector at the encoded condition.
An invalid code returns entry zero of the old list.
The preservation results in Sections 16.51–16.53
keep every output in the type of presented names.

**Lemma.** Every child occurs among the child requests.
Every well-formed construction request is realized at
its encoding. To see the first assertion, take an index
where the optional slot enumeration gives that slot.
For the second, decoding the encoding returns the
specified tag and data. □
-/

abbrev PresentedName (X : Type) :=
  {t : NameTree X // CountablyBranching t}

noncomputable def listedChild {X : Type} (t : PresentedName X) (j : Nat) :
    PresentedName X :=
  letI : Countable (slots t.val) := countably_branching_slots t.property
  let pick := Classical.choose (exists_surjective_nat (Option (slots t.val)))
  match pick j with
  | none => t
  | some i => ⟨childAt t.val i, countably_branching_child t.property i⟩

theorem listedChild_hits {X : Type} (t : PresentedName X) (i : slots t.val) :
    ∃ j, (listedChild t j).val = childAt t.val i := by
  let : Countable (slots t.val) := countably_branching_slots t.property
  obtain ⟨j, e⟩ := Classical.choose_spec
    (exists_surjective_nat (Option (slots t.val))) (some i)
  exact ⟨j, by simp only [listedChild, e]⟩

abbrev LocalRequest (P : Type) := Nat × P × Nat × Nat

noncomputable def localOutput [Countable P] (L : Nat → PresentedName P) :
    LocalRequest P → PresentedName P
  | (0, _, i, _) => L i
  | (1, _, i, j) => listedChild (L i) j
  | (2, _, i, _) => ⟨unionTree (L i).val, union_countably_branching (L i).property⟩
  | (3, b, i, j) => ⟨pairTree b (L i).val (L j).val,
      pair_countably_branching b (L i).property (L j).property⟩
  | (_, b, _, _) => ⟨indexedCollector b, indexedCollector_countably_branching b⟩

noncomputable def localStage [Encodable P] (L : Nat → PresentedName P) :
    Nat → Nat → PresentedName P
  | 0 => L
  | k + 1 => fun n =>
    match Encodable.decode n with
    | none => localStage L k 0
    | some row => localOutput (localStage L k) row

theorem localStage_at [Encodable P] (L : Nat → PresentedName P)
    (k : Nat) (r : LocalRequest P) :
    localStage L (k + 1) (Encodable.encode r) = localOutput (localStage L k) r := by
  simp only [localStage, Encodable.encodek]

/-!
### 16.55  All finite stages in one list

Start from an arbitrary list of presented names.
At each stage execute the requests of Section 16.54
on the preceding stage. Retention gives room for old
names alongside the new constructions. Form the
final list by decoding pairs of natural numbers into
a stage and an entry, and return the first seed at
an invalid code.

**Lemma.** Each entry at stage k occurs at every later
stage, and membership in the final range is equivalent
to occurrence at some stage.

**Proof.** Each entry at stage k has a retention code
at stage k+1, so induction gives occurrence at every
later stage. Decode an index to recover its stage and
entry, using the first seed at an invalid code. For
the converse, encode the stage-entry pair. □
-/

theorem localStage_lifts [Encodable P] (p : P) (L : Nat → PresentedName P)
    {k m : Nat} (le : k ≤ m) (i : Nat) :
    ∃ j, localStage L m j = localStage L k i := by
  induction m with
  | zero =>
    have e : k = 0 := Nat.eq_zero_of_le_zero le
    subst k
    exact ⟨i, rfl⟩
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le le with lt | e
    · obtain ⟨j, hj⟩ := ih (Nat.le_of_lt_succ lt)
      let r : LocalRequest P := (0, p, j, 0)
      exact ⟨Encodable.encode r, (localStage_at L m r).trans hj⟩
    · subst k
      exact ⟨i, rfl⟩

noncomputable def localRoster [Encodable P] (L : Nat → PresentedName P)
    (n : Nat) : NameTree P :=
  match (Encodable.decode n : Option (Nat × Nat)) with
  | none => (L 0).val
  | some (k, i) => (localStage L k i).val

theorem mem_localRoster [Encodable P] (L : Nat → PresentedName P)
    {t : NameTree P} :
    t ∈ Set.range (localRoster L) ↔ ∃ k i, (localStage L k i).val = t := by
  constructor
  · rintro ⟨n, rfl⟩
    cases e : (Encodable.decode n : Option (Nat × Nat)) with
    | none => exact ⟨0, 0, by simp only [localRoster, e, localStage]⟩
    | some pair =>
      rcases pair with ⟨k, i⟩
      exact ⟨k, i, by simp only [localRoster, e]⟩
  · rintro ⟨k, i, e⟩
    exact ⟨Encodable.encode (k, i), by simpa only [localRoster, Encodable.encodek] using e⟩

/-!
### 16.55a  Closing the roster under the local requests

**Theorem.** The roster of Section 16.55 includes the
seeds and is closed under children, guarded pairs and
unions. It contains the indexed collector at every
condition.

**Proof.** The seeds occur at stage zero. For a child
or union, take a stage containing the input and issue
the corresponding request at the next stage. For
pairing, use the larger of the two stages and retain
both inputs to that stage before issuing the request.
The collector request does not read an input, so
stage one already supplies every indexed collector. □
-/

theorem localRoster_closed [Encodable P] (p : P) (L : Nat → PresentedName P) :
    Set.range (fun n => (L n).val) ⊆ Set.range (localRoster L) ∧
    ClosedNames (Set.range (localRoster L)) ∧ PairClosed (Set.range (localRoster L)) ∧
    (∀ t ∈ Set.range (localRoster L), unionTree t ∈ Set.range (localRoster L)) ∧
    (∀ b, indexedCollector b ∈ Set.range (localRoster L)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (mem_localRoster L).mpr ⟨0, i, rfl⟩
  · intro t ht j
    obtain ⟨k, i, rfl⟩ := (mem_localRoster L).mp ht
    obtain ⟨n, e⟩ := listedChild_hits (localStage L k i) j
    let r : LocalRequest P := (1, p, i, n)
    refine (mem_localRoster L).mpr ⟨k + 1, Encodable.encode r, ?_⟩
    exact (congrArg Subtype.val (localStage_at L k r)).trans e
  · intro b s hs t ht
    obtain ⟨k, i, ei⟩ := (mem_localRoster L).mp hs
    obtain ⟨m, j, ej⟩ := (mem_localRoster L).mp ht
    obtain ⟨i', liftS⟩ := localStage_lifts p L (le_max_left k m) i
    obtain ⟨j', liftT⟩ := localStage_lifts p L (le_max_right k m) j
    let r : LocalRequest P := (3, b, i', j')
    refine (mem_localRoster L).mpr ⟨max k m + 1, Encodable.encode r, ?_⟩
    rw [localStage_at]
    change pairTree b (localStage L (max k m) i').val
      (localStage L (max k m) j').val = pairTree b s t
    rw [liftS, liftT, ei, ej]
  · intro t ht
    obtain ⟨k, i, rfl⟩ := (mem_localRoster L).mp ht
    let r : LocalRequest P := (2, p, i, 0)
    refine (mem_localRoster L).mpr ⟨k + 1, Encodable.encode r, ?_⟩
    exact congrArg Subtype.val (localStage_at L k r)
  · intro b
    let r : LocalRequest P := (4, b, 0, 0)
    refine (mem_localRoster L).mpr ⟨1, Encodable.encode r, ?_⟩
    exact congrArg Subtype.val (localStage_at L 0 r)

/-!
### 16.56  Exercise. Three forced sentences on the constructed list

**Problem.** For an encodable preorder and a starting
condition, use Section 16.55a to force pairing, union
and infinity over the roster it constructs. The seed
may consist only of the leaf. Identify which step
uses evaluation of the new ordinal collector.

**Difficulty.** ★★★★★

**Conceptual hint.** Closure under children supplies
the hypothesis that gives uniformly prepared filters.

**Strategy.** Use the genericity and truth equivalence
on the same list. For infinity, take an accepted
condition from a prepared filter and use the indexed
collector guarded by that condition.

**Solution.** Section 9.37 supplies uniform truth from
a roster closed under children. The pairing and union
arguments apply to this roster by its two local closure
clauses. For infinity, a prepared filter is nonempty,
so choose a condition b that it accepts. The roster
contains the indexed collector at b. Its value agrees
with the ordinary collector at this filter and is
therefore inductive by Section 10.50. Closure under
children gives transitivity of the value domain, so
the infinity sentence holds by Section 10.57.
Uniform truth gives forcing at the prescribed condition.
The seed is allowed to be constant at the leaf by
Section 16.51. In this example the constant assignment
at the leaf is admitted by stage zero. □

This construction settles three requirements with an
explicit enumeration. The power and search names of
Section 16.26d use the complete final list. Similarly,
the cut and output trees use forcing over its entire
range. The construction above still leaves their
closure conditions to be established.
-/

theorem localRoster_forces [Encodable P] (p : P) (L : Nat → PresentedName P)
    {v : Nat → NameTree P} (hv : OnDomain (Set.range (localRoster L)) v) :
    forcesFormula (Set.range (localRoster L)) pairingF v p ∧
    forcesFormula (Set.range (localRoster L)) unionF v p ∧
    forcesFormula (Set.range (localRoster L)) infinityF v p := by
  obtain ⟨_, closed, pairs, unions, collectors⟩ := localRoster_closed p L
  have supply := uniform_supply (localRoster L) 0 closed
  refine ⟨forced_pairing pairs supply hv p, forced_union closed unions supply hv p, ?_⟩
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen _ _
  obtain ⟨b, hb⟩ := gen.1.1
  apply (infinity_iff (domain_transitive closed B) _).mpr
  refine ⟨_, ⟨indexedCollector b, collectors b, rfl⟩, ?_⟩
  rw [indexedCollector_value hb]
  exact collectOrd_inductive hb

theorem leafRoster_forces [Encodable P] (p : P) :
    let seeds : Nat → PresentedName P := fun _ => ⟨leaf P, leaf_countably_branching P⟩
    let T := Set.range (localRoster seeds)
    let v : Nat → NameTree P := fun _ => leaf P
    OnDomain T v ∧ forcesFormula T pairingF v p ∧
      forcesFormula T unionF v p ∧ forcesFormula T infinityF v p := by
  let seeds : Nat → PresentedName P := fun _ => ⟨leaf P, leaf_countably_branching P⟩
  let v : Nat → NameTree P := fun _ => leaf P
  have hv : OnDomain (Set.range (localRoster seeds)) v :=
    fun _ => (mem_localRoster seeds).mpr ⟨0, 0, rfl⟩
  exact ⟨hv, localRoster_forces p seeds hv⟩

/-!
### 16.57  Count the slots of a cut and a power name

The roster of Section 16.55 can store only names with a
countably branching presentation. Before asking whether
it can store all the remaining requested trees, check
whether those constructions preserve the presentation
property.

**Proposition.** Over a countable condition type, a cut
of a countably branching tree is countably branching.
The power name built from a countable index type is
countably branching whenever its input is.

**Proof.** Each cut slot consists of a slot of the input
together with an admissible condition, so each fibre is a
subtype of the countable condition type. The dependent
sum is countable. Its child is an unchanged child of the
input. For the power name the root slots are the indices
of its list. Each child is a cut of the same input, with
a membership atom as its test, so the first part applies.
No countability assumption on an assignment is needed. □
-/

theorem cut_countably_branching [Countable P] {t : NameTree P}
    (h : CountablyBranching t) (T : Set (NameTree P))
    (i : Nat) (f : Formula) (v : Nat → NameTree P) :
    CountablyBranching (cutTree T t i f v) := by
  let : Countable (slots t) := countably_branching_slots h
  refine .node (inferInstanceAs (Countable (CutSlot T t i f v))) ?_
  intro d
  change CutSlot T t i f v at d
  exact countably_branching_child h d.1

theorem power_countably_branching {I : Type} [Countable I] [Countable P]
    {t : NameTree P} (h : CountablyBranching t) (L : I → NameTree P) (p : P) :
    CountablyBranching (powerTree L p t) := by
  refine .node (inferInstanceAs (Countable I)) ?_
  intro j
  change I at j
  exact cut_countably_branching h (Set.range L) 0 (.member 0 1) (fun _ => L j)

/-!
### 16.58  Count the names used as children

For a search name the slots carry two indices and a
condition. Its children are entries of the list. For
an output name the slots carry an input position and a
condition, but its children are chosen witnesses from
the domain used in the test. The two constructions
have different sources of countability.

**Proposition.** Suppose the condition type is countable.
If all entries on a list are countably branching, the
search name formed using that list is countably branching.
If the input and every available witness are countably
branching, so is the output name.

**Proof.** For search, count both natural-number
coordinates and the condition. At a slot use the
hypothesis on the list entry indexed by its second
coordinate. For output, count the input slots and then
the subtype of eligible conditions over each slot.
The chosen witness belongs to the domain by the
specification of the choice, so use the second
hypothesis for that child. □
-/

theorem search_countably_branching [Countable P] (L : Nat → NameTree P)
    (small : ∀ i, CountablyBranching (L i)) (t : NameTree P) :
    CountablyBranching (selectTree L t) := by
  refine .node (inferInstanceAs (Countable (SearchSlot L t))) ?_
  intro d
  change SearchSlot L t at d
  exact small d.2.1

theorem output_countably_branching [Countable P] {t : NameTree P}
    (h : CountablyBranching t) (T : Set (NameTree P))
    (small : ∀ s ∈ T, CountablyBranching s) (f : Formula) (v : Nat → NameTree P) :
    CountablyBranching (outputTree T t f v) := by
  let : Countable (slots t) := countably_branching_slots h
  refine .node (inferInstanceAs (Countable (OutputSlot T t f v))) ?_
  intro d
  change OutputSlot T t f v at d
  change CountablyBranching (pickOutput d)
  exact small _ (Classical.choose_spec d.2.property.2).1

/-!
### 16.59  Requests evaluated on the initial roster

Let V be the list of underlying trees of a roster of
presented names. In this section keep both V and its
range fixed. An encoded request carries a tag, a
condition, an input index and an assignment query
from Section 16.26d. The query contains a formula script,
a finite list of parameter indices and a register.

Tag zero retains the input. Tags one and two supply
the power and search names built using V. Tag three
takes a cut, and a higher tag forms an output tree.
The last two use the range of V and the padded
assignment. The preceding sections show that every
output can itself be presented as countably branching.
For an invalid code use the first entry on V.

Apply the local closure roster of Section 16.55a to
the list of these outputs. The resulting range
contains each requested tree, because its encoding
decodes to the request and all seeds are retained.
-/

abbrev InitialRosterRequest (P : Type) := Nat × P × Nat × Query Nat

noncomputable def initialRosterOutput [Countable P]
    (L : Nat → PresentedName P) (r : InitialRosterRequest P) : PresentedName P :=
  let V := fun j => (L j).val
  let T := Set.range V
  let t := L r.2.2.1
  let q := r.2.2.2
  let f := parseScript q.1
  let v := V ∘ pad 0 q.2.1
  match r.1 with
  | 0 => t
  | 1 => ⟨powerTree V r.2.1 t.val,
      power_countably_branching t.property V r.2.1⟩
  | 2 => ⟨selectTree V t.val,
      search_countably_branching V (fun j => (L j).property) t.val⟩
  | 3 => ⟨cutTree T t.val q.2.2 f v,
      cut_countably_branching t.property T q.2.2 f v⟩
  | _ => ⟨outputTree T t.val f v,
      output_countably_branching t.property T
        (by rintro _ ⟨j, rfl⟩; exact (L j).property) f v⟩

noncomputable def initialRosterSeeds [Encodable P]
    (L : Nat → PresentedName P) (n : Nat) : PresentedName P :=
  match Encodable.decode n with
  | none => L 0
  | some r => initialRosterOutput L r

theorem initial_output_mem [Encodable P] (p : P)
    (L : Nat → PresentedName P) (r : InitialRosterRequest P) :
    (initialRosterOutput L r).val ∈ Set.range (localRoster (initialRosterSeeds L)) :=
  (localRoster_closed p (initialRosterSeeds L)).1
    ⟨Encodable.encode r, by simp only [initialRosterSeeds, Encodable.encodek]⟩

/-!
### 16.60  A countable extension for the initial requests

The enlarged roster contains the old names and the
outputs of all four kinds of requests evaluated on the
old roster. This remains true for an arbitrary parameter
assignment into the old range, even though the
request codes contain only finite lists of indices.

**Theorem.** For an encodable preorder with a starting
condition, the enlarged roster includes the initial
range and is closed under children, guarded pairs and
unions. It also contains each power and search tree
built on the initial list and each cut and output tree
built over the initial range with parameters from it.

**Proof.** The first tag retains every initial entry.
The enlarged roster is locally closed by Section
16.55a. Power and search use one index of the input
name and the respective tag.

For cut and output, encode the formula and choose a
finite list of parameter indices agreeing on its free
registers. Section 16.26b identifies the cut with the
one from that list. Section 16.26c does the same for the
output tree, including its selected children. The
request produced from the script and finite assignment
therefore gives the exact desired tree. □

All four output statements refer to the initial list
or range. Local closure of the enlarged roster does
not supply closure under these four operations rebuilt
using the enlarged roster itself.
-/

theorem initial_roster_extension [Encodable P] (p : P)
    (L : Nat → PresentedName P) :
    let V := fun j => (L j).val
    let T := Set.range V
    let U := Set.range (localRoster (initialRosterSeeds L))
    T ⊆ U ∧ ClosedNames U ∧ PairClosed U ∧
    (∀ t ∈ U, unionTree t ∈ U) ∧
    (∀ b, ∀ t ∈ T, powerTree V b t ∈ U) ∧
    (∀ t ∈ T, selectTree V t ∈ U) ∧
    (∀ (f : Formula) (i : Nat) (v : Nat → NameTree P), OnDomain T v →
      ∀ t ∈ T, cutTree T t i f v ∈ U) ∧
    (∀ t ∈ T, ∀ (f : Formula) (v : Nat → NameTree P), OnDomain T v →
      outputTree T t f v ∈ U) := by
  let V := fun j => (L j).val
  let U := Set.range (localRoster (initialRosterSeeds L))
  have keep := initial_output_mem p L
  obtain ⟨_, children, pairs, unions, _⟩ := localRoster_closed p (initialRosterSeeds L)
  refine ⟨?_, children, pairs, unions, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact keep (0, p, k, [], [], 0)
  · rintro b _ ⟨k, rfl⟩
    exact keep (1, b, k, [], [], 0)
  · rintro _ ⟨k, rfl⟩
    exact keep (2, p, k, [], [], 0)
  · rintro f i v hv _ ⟨k, rfl⟩
    obtain ⟨xs, same⟩ := represent_assignment V 0 f hv
    have test := keep (3, p, k, script f, xs, i)
    change cutTree (Set.range V) (V k) i (parseScript (script f)) (V ∘ pad 0 xs) ∈ U at test
    rw [cut_tree_local (Set.range V) (V k) i same]
    simpa only [parse_script] using test
  · rintro _ ⟨k, rfl⟩ f v hv
    obtain ⟨xs, same⟩ := represent_assignment V 0 f hv
    have test := keep (4, p, k, script f, xs, 0)
    change outputTree (Set.range V) (V k) (parseScript (script f)) (V ∘ pad 0 xs) ∈ U at test
    rw [output_tree_local (Set.range V) (V k) same]
    simpa only [parse_script] using test

/-!
### 16.61  Exercise. A single slot can hide an uncountable node

**Problem.** Give a presentation with a countable root
slot type that is not countably branching. Show also
that an uncountable slot type can give the same value
as a one-slot presentation for every acceptance predicate.

**Difficulty.** ★★★★

**Conceptual hint.** Repeating a child does not change
membership in the value, but it does change the slot type.

**Strategy.** Use the type of infinite binary sequences
as a slot type. Repeat a leaf at all those slots, with
one common label. Then add a further root with one slot
whose child is the resulting tree.

**Solution.** The added root has unit slot type. If the
added tree were countably branching, its child would
have countable slots, contrary to Section 12.19's
diagonal argument for infinite binary sequences.
To compare values of the repeated-leaf tree and the
one-slot presentation of the leaf, use membership
extensionality. A witness in either tree records
acceptance of the common label and the value of the
leaf. Keep those data and replace the slot by the sole
unit slot or by the constant-zero branch as appropriate.
If the label is not accepted, neither tree has a
membership witness. □
-/

def repeatedLeaf {X : Type} (p : X) : NameTree X :=
  guarded (fun _ : Branch => p) (fun _ => leaf X)

theorem one_slot_can_hide_uncountable_branching {X : Type} (p : X) :
    Countable (slots (gate p (repeatedLeaf p))) ∧
    ¬ CountablyBranching (gate p (repeatedLeaf p)) := by
  refine ⟨inferInstanceAs (Countable Unit), ?_⟩
  intro small
  have child := countably_branching_child small ()
  exact branches_not_countable (countably_branching_slots child)

theorem repeatedLeaf_value {X : Type} (A : X → Prop) (p : X) :
    value A (repeatedLeaf p) = value A (gate p (leaf X)) := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_, active, value_eq⟩ := (value_mem A (repeatedLeaf p) z).mp hz
    exact (value_mem A (gate p (leaf X)) z).mpr ⟨(), active, value_eq⟩
  · intro hz
    obtain ⟨_, active, value_eq⟩ := (value_mem A (gate p (leaf X)) z).mp hz
    exact (value_mem A (repeatedLeaf p) z).mpr ⟨fun _ => false, active, value_eq⟩

/-!
### 16.62  Exercise. An enlarged domain can change a cut

**Problem.** Take any guard p that the evaluation
accepts. Let t be the one-slot tree labelled by p with a
leaf below it. Start with the domain consisting of the
leaf and t, and enlarge it by adding a one-slot tree y
whose child is t. Use the same input t and the same
parameters, all equal to t, in both cuts. Find a formula
for which the first cut misses the empty set and the
second contains it. Check the two domains are closed
under children and the parameter assignment already
belongs to the smaller domain.

**Difficulty.** ★★★★★

**Conceptual hint.** Use a formula which asks for a
container of the parameter, rather than a property
expressible with membership of two fixed names.

**Strategy.** Keep the parameter in register 2, put the
existential witness in register 1, and reserve register
0 for the cut input. Apply the single-slot membership
test before choosing a witness.

**Solution.** Use the formula “some witness in
register 1 contains the parameter in register 2.”
Neither a leaf nor t can serve at any condition below p.
The leaf has no membership slots. For t, the single-slot
test would identify t with the leaf at an active guard.
The equality test would then send t's own active child
into the leaf, which is impossible. In the enlarged
domain choose y at every stronger condition. Its only
slot bears the guard p, and the required equality with
its child is reflexive. This supplies the density witness
in the existential forcing clause. The second cut thus
retains the sole slot at label p and evaluates its child
to the empty set. In the smaller domain there is no
retained slot. The leaf has no children, the child of t
is the leaf, and the child of y is t. Both closure
claims and admission of the old parameters follow. □
-/

theorem cut_changes_on_domain_extension {A : P → Prop} (p : P) (hp : A p) :
    let t := gate p (leaf P)
    let y := gate p t
    let T : Set (NameTree P) := {leaf P, t}
    let U : Set (NameTree P) := insert y T
    let v : Nat → NameTree P := fun _ => t
    let f : Formula := .someAt 1 (.member 2 1)
    T ⊆ U ∧ ClosedNames T ∧ ClosedNames U ∧ OnDomain T v ∧
    ∅ ∉ value A (cutTree T t 0 f v) ∧ ∅ ∈ value A (cutTree U t 0 f v) := by
  let t := gate p (leaf P)
  let y := gate p t
  let T : Set (NameTree P) := {leaf P, t}
  let U : Set (NameTree P) := insert y T
  let v : Nat → NameTree P := fun _ => t
  let f : Formula := .someAt 1 (.member 2 1)
  have oldClosed : ClosedNames T := by
    intro s hs i
    rcases (show s = leaf P ∨ s = t from hs) with rfl | rfl
    · exact Empty.elim i
    · exact Or.inl rfl
  have largeClosed : ClosedNames U := by
    intro s hs i
    rcases (show s = y ∨ s ∈ T from hs) with rfl | earlier
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (oldClosed s earlier i)
  have nothingInLeaf (q : P) (s : NameTree P) : ¬ ForcedMem q s (leaf P) := by
    intro h
    obtain ⟨_, _, i, _, _⟩ := (mem_clause _ _ _).mp h q le_rfl
    exact Empty.elim i
  have tooSmall (q : P) (qp : q ≤ p) :
      ¬ forcesFormula T f (assign v 0 (leaf P)) q := by
    intro h
    change LocalDense q {r | ∃ w ∈ T, ForcedMem r t w} at h
    obtain ⟨r, ⟨w, hw, hm⟩, rq⟩ := h q le_rfl
    have rp := le_trans rq qp
    rcases (show w = leaf P ∨ w = t from hw) with rfl | rfl
    · exact nothingInLeaf r t hm
    · have eq := (gate_mem_iff r p t (leaf P) rp).mp hm
      have forced := ((eq_clause r t (leaf P)).mp eq).1 () r le_rfl rp
      exact nothingInLeaf r (leaf P) forced
  have enough : forcesFormula U f (assign v 0 (leaf P)) p := by
    change LocalDense p {q | ∃ w ∈ U, ForcedMem q t w}
    intro q qp
    exact ⟨q, ⟨y, Or.inl rfl, (gate_mem_iff q p t t qp).mpr (forced_refl t q)⟩, le_rfl⟩
  refine ⟨fun _ h => Or.inr h, oldClosed, largeClosed, fun _ => Or.inr rfl, ?_, ?_⟩
  · intro hm
    obtain ⟨d, _, _⟩ := (value_mem A (cutTree T t 0 f v) ∅).mp hm
    change CutSlot T t 0 f v at d
    have input : childAt t d.1 = leaf P := rfl
    exact tooSmall d.2.val d.2.property.1 (input ▸ d.2.property.2)
  · let slot : CutSlot U t 0 f v := ⟨(), ⟨p, le_rfl, enough⟩⟩
    exact (value_mem A (cutTree U t 0 f v) ∅).mpr ⟨slot, hp, blank_value A⟩

/-!
### 16.63  Reading quantifiers with a sign

Section 16.62 showed that a quantified cut can change
when the domain grows. The example uses an existential
test to find a new witness. A negation reverses the
direction in which this evidence can be transported.

To record this distinction, start with a sign. Pass
it unchanged to both parts of a conjunction and reverse
it under a negation. Permit an existential quantifier
only when the current sign is positive. Both types of
atomic formulas are allowed at either sign. Separately,
a quantifier-free formula has neither an existential
quantifier nor one inside a subformula.

**Lemma.** A quantifier-free formula is permitted at
both signs. Induct on the formula. Atoms need no check;
conjunction uses the hypotheses on its two parts.
For negation use the induction hypothesis with the
reversed sign. No existential case meets the hypothesis. □
-/

def DomainSign : Bool → Formula → Prop
  | _, .member _ _ | _, .equal _ _ => True
  | b, .both f g => DomainSign b f ∧ DomainSign b g
  | b, .neg f => DomainSign (!b) f
  | b, .someAt _ f => b = true ∧ DomainSign b f

def WithoutQuantifiers : Formula → Prop
  | .member _ _ | .equal _ _ => True
  | .both f g => WithoutQuantifiers f ∧ WithoutQuantifiers g
  | .neg f => WithoutQuantifiers f
  | .someAt _ _ => False

theorem domain_sign_of_without_quantifiers {f : Formula}
    (free : WithoutQuantifiers f) (b : Bool) : DomainSign b f := by
  induction f generalizing b with
  | member => exact True.intro
  | equal => exact True.intro
  | both f g ihf ihg => exact ⟨ihf free.1 b, ihg free.2 b⟩
  | neg f ih => exact ih free (!b)
  | someAt i f ih => exact False.elim free

/-!
### 16.64  Forcing along domain inclusion

**Theorem.** Fix an assignment of names and a condition
in the preorder, and enlarge the domain from T to U.
For a formula permitted at positive sign, a forcing
proof over T transfers to U. For a formula permitted
at negative sign, a forcing proof over U transfers to T.

**Proof.** Prove the two directions simultaneously by
induction on the formula, allowing every assignment
and every condition in the induction hypotheses.
The atomic tests ignore the domain, and both arguments
of a conjunction transfer in the indicated direction.
For a negation, hold a stronger condition fixed. If a
counterexample to the negation exists in the destination
domain, transfer the inner formula in the opposite
direction to contradict the original negation.
For a positively signed existential, take any stronger
condition and keep its refinement and witness. Membership
of the witness transfers by inclusion. Apply the positive
induction hypothesis to the assignment after inserting
that witness. An existential at negative sign is excluded
by the sign test. □
-/

theorem forcing_domain_sign {T U : Set (NameTree P)} (sub : T ⊆ U)
    (f : Formula) :
    (DomainSign true f → ∀ v p, forcesFormula T f v p → forcesFormula U f v p) ∧
    (DomainSign false f → ∀ v p, forcesFormula U f v p → forcesFormula T f v p) := by
  induction f with
  | member => exact ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
  | equal => exact ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
  | both f g ihf ihg =>
    exact ⟨fun sign v p h => ⟨ihf.1 sign.1 v p h.1, ihg.1 sign.2 v p h.2⟩,
      fun sign v p h => ⟨ihf.2 sign.1 v p h.1, ihg.2 sign.2 v p h.2⟩⟩
  | neg f ih =>
    constructor
    · intro sign v p h q qp counter
      exact h q qp (ih.2 sign v q counter)
    · intro sign v p h q qp counter
      exact h q qp (ih.1 sign v q counter)
  | someAt i f ih =>
    constructor
    · intro sign v p dense q qp
      obtain ⟨r, ⟨t, ht, witness⟩, rq⟩ := dense q qp
      exact ⟨r, ⟨t, sub ht, ih.1 sign.2 (assign v i t) r witness⟩, rq⟩
    · intro sign
      have impossible : false = true := sign.1
      cases impossible

/-!
### 16.65  Quantifier-free cuts agree as trees

The preceding result requires domain inclusion because
it transports a witness from one domain to the other.
For a quantifier-free formula the two domains can even
be unrelated.

**Lemma.** Quantifier-free forcing is the same over any
two domains. Enlarge each domain to their union. The
positive and negative directions of Section 16.64 give
equivalence with forcing over the union, using the two
signs from Section 16.63.

**Theorem.** A cut with a quantifier-free test is the same
name tree over any two domains, for the same tree,
register and parameter assignment.

**Proof.** Write the cut using a table indexed by a slot
of the input and a condition. With the slot child written
into the test register, the preceding lemma identifies
the truth of the table entry in both domains. Propositional
and function extensionality identify the tables. Apply
the cut construction to those equal tables. This compares
the name trees before any evaluation. □
-/

theorem forces_without_quantifiers (T U : Set (NameTree P)) {f : Formula}
    (free : WithoutQuantifiers f) (v : Nat → NameTree P) (p : P) :
    forcesFormula T f v p ↔ forcesFormula U f v p := by
  have t := forcing_domain_sign (Set.subset_union_left : T ⊆ T ∪ U) f
  have u := forcing_domain_sign (Set.subset_union_right : U ⊆ T ∪ U) f
  have pos := domain_sign_of_without_quantifiers free true
  have neg := domain_sign_of_without_quantifiers free false
  exact ⟨fun h => u.2 neg v p (t.1 pos v p h),
    fun h => t.2 neg v p (u.1 pos v p h)⟩

theorem cut_without_quantifiers (T U : Set (NameTree P)) (t : NameTree P)
    (i : Nat) {f : Formula} (free : WithoutQuantifiers f) (v : Nat → NameTree P) :
    cutTree T t i f v = cutTree U t i f v := by
  have table :
      (fun j : slots t => fun q : P => forcesFormula T f (assign v i (childAt t j)) q) =
      (fun j : slots t => fun q : P => forcesFormula U f (assign v i (childAt t j)) q) := by
    funext j q
    exact propext (forces_without_quantifiers T U free _ q)
  exact congrArg (cutFromTable t) table

/-!
### 16.66  Directional inclusion of evaluated cuts

Equality of the tables in Section 16.65 implies
equality of trees. For an implication between tests,
there is an inclusion at the level of values.

**Proposition.** Keep the input tree, register,
assignment and acceptance predicate fixed. When the
domain grows, the value of a positively signed cut can
only grow, and the value of a negatively signed cut
can only shrink.

**Proof.** Transfer a membership witness by retaining
its input slot and condition. The guard and the
evaluation of the child are unchanged. Only eligibility
for the test needs a proof. Use the corresponding
direction of Section 16.64 at the condition carried by
the slot, with the same child written into the test
register. This gives membership in the destination
value. □
-/

theorem cut_value_subset_of_tables {A : P → Prop} {T U : Set (NameTree P)}
    (t : NameTree P) (i : Nat) (f : Formula) (v : Nat → NameTree P)
    (transfer : ∀ (j : slots t) (q : P),
      forcesFormula T f (assign v i (childAt t j)) q →
      forcesFormula U f (assign v i (childAt t j)) q) :
    value A (cutTree T t i f v) ⊆ value A (cutTree U t i f v) := by
  rw [ZFSet.subset_def]
  intro z hz
  obtain ⟨d, active, same⟩ := (value_mem A (cutTree T t i f v) z).mp hz
  change CutSlot T t i f v at d
  let e : CutSlot U t i f v :=
    ⟨d.1, ⟨d.2.val, d.2.property.1, transfer d.1 d.2.val d.2.property.2⟩⟩
  exact (value_mem A (cutTree U t i f v) z).mpr ⟨e, active, same⟩

theorem cut_value_domain_sign {A : P → Prop} {T U : Set (NameTree P)}
    (sub : T ⊆ U) (t : NameTree P) (i : Nat) (f : Formula) (v : Nat → NameTree P) :
    (DomainSign true f → value A (cutTree T t i f v) ⊆ value A (cutTree U t i f v)) ∧
    (DomainSign false f → value A (cutTree U t i f v) ⊆ value A (cutTree T t i f v)) := by
  have move := forcing_domain_sign sub f
  exact ⟨fun sign => cut_value_subset_of_tables t i f v
    (fun j q => move.1 sign (assign v i (childAt t j)) q),
    fun sign => cut_value_subset_of_tables t i f v
    (fun j q => move.2 sign (assign v i (childAt t j)) q)⟩

/-!
### 16.67  Exercise. An atomic output test still needs a witness domain

**Problem.** Take an accepted guard p. Let t be the
one-slot name with label p and child a leaf, and let y
have the same guard and child t. Start with the domain
containing the leaf and t, and enlarge it by adding y.
Use t as input and as every parameter. With the atomic
test “the name in register 2 is a member of the witness
in register 1,” compute the two output values. Compare
the cut trees for the same test and parameters.

**Difficulty.** ★★★★★

**Conceptual hint.** The atomic test ignores the
domain once its two names are supplied. Forming an
output slot first asks whether a witness can be supplied.

**Strategy.** Check membership in the leaf and in the
one-slot tree at every condition below p. For the larger
domain prove that any selected output must be y.

**Solution.** The old assignment remains admitted, and
the atomic test is quantifier-free, so the two cut trees
agree by Section 16.65. For an output witness, the leaf
cannot contain t. If t contained itself at a stronger
condition, the one-slot test would force t equal to
the leaf. The active slot rules this out by the equality
test of Section 8.13. Thus no output slot is available
over the smaller domain.

Over the larger domain y contains t by the one-slot
test and reflexivity, so the guard p supplies an output
slot. Any selected witness at any eligible slot is
in the larger domain and satisfies the test there.
Its condition is below p, so the two old candidates
are impossible. The selected name is therefore y.
Since p is accepted, the output value is exactly the
singleton of the value of y. □
-/

theorem output_can_change_for_atomic_test {A : P → Prop} (p : P) (hp : A p) :
    let t := gate p (leaf P)
    let y := gate p t
    let T : Set (NameTree P) := {leaf P, t}
    let U : Set (NameTree P) := insert y T
    let v : Nat → NameTree P := fun _ => t
    let f : Formula := .member 2 1
    T ⊆ U ∧ OnDomain T v ∧
    cutTree T t 0 f v = cutTree U t 0 f v ∧
    value A (outputTree T t f v) = ∅ ∧
    value A (outputTree U t f v) = {value A y} := by
  let t := gate p (leaf P)
  let y := gate p t
  let T : Set (NameTree P) := {leaf P, t}
  let U : Set (NameTree P) := insert y T
  let v : Nat → NameTree P := fun _ => t
  let f : Formula := .member 2 1
  have excludes (q : P) (qp : q ≤ p) {s : NameTree P} (hs : s ∈ T) :
      ¬ ForcedMem q t s := by
    rcases (show s = leaf P ∨ s = t from hs) with rfl | rfl
    · exact empty_target q t
    · intro h
      have eq := (gate_mem_iff q p t (leaf P) qp).mp h
      exact (forced_empty_iff q t).mp eq () ⟨q, le_rfl, qp⟩
  have onlyNew (d : OutputSlot U t f v) : pickOutput d = y := by
    obtain ⟨present, test⟩ := picked d
    change ForcedMem d.2.val t (pickOutput d) at test
    rcases (show pickOutput d = y ∨ pickOutput d ∈ T from present) with same | old
    · exact same
    · exact False.elim (excludes d.2.val d.2.property.1 old test)
  refine ⟨fun _ h => Or.inr h, fun _ => Or.inr rfl,
    cut_without_quantifiers T U t 0 (f := f) True.intro v, ?_, ?_⟩
  · apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨d, _, _⟩ := (value_mem A (outputTree T t f v) z).mp hz
      change OutputSlot T t f v at d
      obtain ⟨present, test⟩ := picked d
      change ForcedMem d.2.val t (pickOutput d) at test
      exact False.elim (excludes d.2.val d.2.property.1 present test)
    · intro hz
      exact False.elim (ZFSet.notMem_empty z hz)
  · apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨d, _, eq⟩ := (value_mem A (outputTree U t f v) z).mp hz
      change OutputSlot U t f v at d
      change value A (pickOutput d) = z at eq
      rw [onlyNew d] at eq
      exact ZFSet.mem_singleton.mpr eq.symm
    · intro hz
      have test : ForcedMem p t y := (gate_mem_iff p p t t le_rfl).mpr (forced_refl t p)
      let d : OutputSlot U t f v := ⟨(), ⟨p, le_rfl, y, Or.inl rfl, test⟩⟩
      exact (value_mem A (outputTree U t f v) z).mpr
        ⟨d, hp, (congrArg (value A) (onlyNew d)).trans (ZFSet.mem_singleton.mp hz).symm⟩

/-!
### 16.68  Iterating the roster extension

Section 16.60 fills requests that are computed on the
roster at the start of one extension. Apply that
extension repeatedly, retaining the actual trees
rather than replacing them by names with equal values.
The initial roster is round zero.

**Lemma.** The range of trees at each round is contained
in the range at its successor, and hence at every later
round.

**Proof.** Each entry at the successor is taken from a
local roster on the requested seeds. Its presentation is
countably branching by the stage membership lemma in
Section 16.55. Thus the successor can be used as input
to another extension. The initial-entry tag in Section
16.59 retains every tree at each step. Induction on the
later round composes those inclusions. Equality of
round indices uses the identity inclusion. □
-/

noncomputable def enlargePresentedRoster [Encodable P]
    (L : Nat → PresentedName P) (n : Nat) : PresentedName P :=
  let seeds := initialRosterSeeds L
  let t := localRoster seeds n
  ⟨t, by
    have mem : t ∈ Set.range (localRoster seeds) := ⟨n, rfl⟩
    obtain ⟨k, i, e⟩ := (mem_localRoster seeds).mp mem
    rw [← e]
    exact (localStage seeds k i).property⟩

noncomputable def rosterRounds [Encodable P] (L : Nat → PresentedName P) :
    Nat → Nat → PresentedName P
  | 0 => L
  | k + 1 => enlargePresentedRoster (rosterRounds L k)

noncomputable def roundRange [Encodable P] (L : Nat → PresentedName P) (k : Nat) :
    Set (NameTree P) :=
  Set.range fun j => (rosterRounds L k j).val

theorem round_successor [Encodable P] (p : P) (L : Nat → PresentedName P) (k : Nat) :
    roundRange L k ⊆ roundRange L (k + 1) :=
  (initial_roster_extension p (rosterRounds L k)).1

theorem round_range_mono [Encodable P] (p : P) (L : Nat → PresentedName P) :
    Monotone (roundRange L) := by
  intro k m km
  induction m with
  | zero =>
    have e : k = 0 := Nat.eq_zero_of_le_zero km
    subst k
    exact fun _ h => h
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le km with lt | e
    · exact (ih (Nat.le_of_lt_succ lt)).trans (round_successor p L m)
    · subst k
      exact fun _ h => h

/-!
### 16.69  A common round for finitely many parameters

Use a code for a pair of natural numbers to address
a round and an entry within that round. For an invalid
code take the first seed in round zero. Call the result
the limit roster.

**Lemma.** A tree occurs in the limit roster exactly
when it occurs at some round. In particular every finite
initial segment of an assignment into the limit has all
its entries in a common round.

**Proof.** Decode an occurrence in the limit or, in
the other direction, encode the two coordinates of an
occurrence at a round. For a finite segment, use round
zero for a segment of length zero. To enlarge the segment
by one, take a round containing the new entry. Use the
larger of its round and the round found by induction.
The inclusions of Section 16.68 move all the required
entries to that round. □
-/

noncomputable def limitRoster [Encodable P] (L : Nat → PresentedName P)
    (n : Nat) : NameTree P :=
  match (Encodable.decode n : Option (Nat × Nat)) with
  | none => (L 0).val
  | some (k, j) => (rosterRounds L k j).val

theorem mem_limit_roster [Encodable P] (L : Nat → PresentedName P) {t : NameTree P} :
    t ∈ Set.range (limitRoster L) ↔ ∃ k, t ∈ roundRange L k := by
  constructor
  · rintro ⟨n, rfl⟩
    cases e : (Encodable.decode n : Option (Nat × Nat)) with
    | none => exact ⟨0, 0, by simp only [limitRoster, e, rosterRounds]⟩
    | some pair =>
      rcases pair with ⟨k, j⟩
      exact ⟨k, j, by simp only [limitRoster, e]⟩
  · rintro ⟨k, j, e⟩
    exact ⟨Encodable.encode (k, j), by simpa only [limitRoster, Encodable.encodek] using e⟩

theorem limit_finite_bound [Encodable P] (p : P) (L : Nat → PresentedName P)
    (v : Nat → NameTree P) (n : Nat) (h : ∀ j < n, v j ∈ Set.range (limitRoster L)) :
    ∃ k, ∀ j < n, v j ∈ roundRange L k := by
  induction n with
  | zero => exact ⟨0, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ n ih =>
    obtain ⟨k, early⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨m, last⟩ := (mem_limit_roster L).mp (h n (Nat.lt_succ_self n))
    refine ⟨max k m, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with smaller | same
    · exact round_range_mono p L (le_max_left k m) (early j smaller)
    · subst j
      exact round_range_mono p L (le_max_right k m) last

/-!
### 16.70  Closing the final roster under its quantifier-free cuts

The cut theorem below uses the final roster both as
the domain of the test and as the range required to
contain the requested tree. The earlier theorem for a
single enlargement does not have this form.

**Theorem.** Suppose a tree and an entire parameter
assignment belong to the limit roster. The cut of
that tree by a quantifier-free formula belongs to the
limit roster, with its test interpreted over the limit
range itself.

**Proof.** Find a round containing the input. All
registers free in the formula are below its width,
so the preceding lemma puts that initial segment of the
assignment in one round. Move both the input and these
parameters to the larger round. For registers outside
the initial segment, replace the parameter by the first
entry of that round. This gives an assignment entirely
in the chosen round that agrees on the free registers.
The successor contains the exact cut over this round.
Section 16.26b removes the change of unused registers,
and Section 16.65 removes the change of domain. The
tree requested over the limit thus occurs at the
successor round and belongs to the limit. □
-/

theorem limit_roster_quantifier_free_cut [Encodable P] (p : P)
    (L : Nat → PresentedName P) (f : Formula) (free : WithoutQuantifiers f)
    (i : Nat) (v : Nat → NameTree P) (hv : OnDomain (Set.range (limitRoster L)) v)
    {t : NameTree P} (ht : t ∈ Set.range (limitRoster L)) :
    cutTree (Set.range (limitRoster L)) t i f v ∈ Set.range (limitRoster L) := by
  let T := Set.range (limitRoster L)
  obtain ⟨k, input⟩ := (mem_limit_roster L).mp ht
  obtain ⟨m, parameters⟩ := limit_finite_bound p L v (width f) (fun j _ => hv j)
  let n := max k m
  have ht' : t ∈ roundRange L n := round_range_mono p L (le_max_left k m) input
  let w : Nat → NameTree P := fun j =>
    if j < width f then v j else (rosterRounds L n 0).val
  have hw : OnDomain (roundRange L n) w := by
    intro j
    by_cases h : j < width f
    · simpa only [w, ite_eq_left h] using round_range_mono p L (le_max_right k m) (parameters j h)
    · exact ⟨0, by simp only [w, ite_eq_right h]⟩
  have same : Agrees f v w := by
    intro j freeReg
    simp only [w, ite_eq_left (free_lt freeReg)]
  have cutAtNext : cutTree (roundRange L n) t i f w ∈ roundRange L (n + 1) :=
    (initial_roster_extension p (rosterRounds L n)).2.2.2.2.2.2.1 f i w hw t ht'
  have eq : cutTree T t i f v = cutTree (roundRange L n) t i f w :=
    (cut_tree_local T t i same).trans (cut_without_quantifiers T (roundRange L n) t i free w)
  rw [eq]
  exact (mem_limit_roster L).mpr ⟨n + 1, cutAtNext⟩

/-!
### 16.71  Exercise. Local closure at the same limit

**Problem.** Prove that the limit roster contains the
seeds and all indexed ordinal collectors, and is closed
under children, guarded pairs and union. Explain why
pairing uses more than closure of each individual round.

**Difficulty.** ★★★★

**Conceptual hint.** Occurrence in the limit permits
different rounds for the two inputs.

**Strategy.** Bring both inputs to the larger round,
then move to its successor, whose local closure was
proved independently of how its seeds were supplied.

**Solution.** The seeds occur at round zero and each
collector is already in its successor. At the successor
of a round containing a given input, the input is still
present, and local closure gives its children and union
there. For a pair, the larger round contains both inputs
by retention. Carry them both into its successor and
apply the local pairing clause there. All of these
outputs then occur in the limit. □

Together with Section 16.70, these are simultaneous
closure statements about one range. The restricted cut
clause still leaves arbitrary quantified cuts, power,
search and output requests on the final range unresolved.
-/

theorem limit_roster_local_closure [Encodable P] (p : P) (L : Nat → PresentedName P) :
    let T := Set.range (limitRoster L)
    Set.range (fun j => (L j).val) ⊆ T ∧ ClosedNames T ∧ PairClosed T ∧
      (∀ t ∈ T, unionTree t ∈ T) ∧ (∀ b, indexedCollector b ∈ T) := by
  have localClosure k := localRoster_closed p (initialRosterSeeds (rosterRounds L k))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t h
    exact (mem_limit_roster L).mpr ⟨0, h⟩
  · intro t h i
    obtain ⟨k, hk⟩ := (mem_limit_roster L).mp h
    exact (mem_limit_roster L).mpr
      ⟨k + 1, (localClosure k).2.1 t (round_successor p L k hk) i⟩
  · intro b s hs t ht
    obtain ⟨k, hk⟩ := (mem_limit_roster L).mp hs
    obtain ⟨m, hm⟩ := (mem_limit_roster L).mp ht
    let n := max k m
    have es := round_range_mono p L (le_max_left k m) hk
    have et := round_range_mono p L (le_max_right k m) hm
    exact (mem_limit_roster L).mpr
      ⟨n + 1, (localClosure n).2.2.1 b s (round_successor p L n es)
        t (round_successor p L n et)⟩
  · intro t h
    obtain ⟨k, hk⟩ := (mem_limit_roster L).mp h
    exact (mem_limit_roster L).mpr
      ⟨k + 1, (localClosure k).2.2.2.1 t (round_successor p L k hk)⟩
  · intro b
    exact (mem_limit_roster L).mpr ⟨1, (localClosure 0).2.2.2.2 b⟩

/-!
### 16.72  Witness reflection for quantified cuts

The counterexample in Section 16.62 changes a
quantified cut by adding a witness. Equality of cuts
can therefore require more than retaining the
parameters. Fix nested domains T and U. Use forcing
over U for every test in the following two conditions.

**Definitions.** Direct reflection says that a
witness from U at a particular condition can be
replaced by one from T at that same condition, when
the other parameters come from T. Dense reflection
only requires that, if witnesses from U are available
densely below a condition, witnesses from T are also
available densely below it. The refinements in this
second assertion may differ.

**Lemma.** Direct reflection implies dense
reflection. Given a stronger condition, use the
density hypothesis to obtain a refinement and a
witness. Apply direct reflection at the refinement
and keep the same refinement. □
-/

def DirectWitnessReflection (T U : Set (NameTree P)) : Prop :=
  ∀ (i : Nat) (f : Formula) (v : Nat → NameTree P), OnDomain T v →
    ∀ q : P, (∃ x ∈ U, forcesFormula U f (assign v i x) q) →
      ∃ x ∈ T, forcesFormula U f (assign v i x) q

def DenseWitnessReflection (T U : Set (NameTree P)) : Prop :=
  ∀ (i : Nat) (f : Formula) (v : Nat → NameTree P), OnDomain T v →
    ∀ p : P, LocalDense p {q | ∃ x ∈ U, forcesFormula U f (assign v i x) q} →
      LocalDense p {q | ∃ x ∈ T, forcesFormula U f (assign v i x) q}

theorem dense_reflection_of_direct {T U : Set (NameTree P)}
    (reflects : DirectWitnessReflection T U) : DenseWitnessReflection T U := by
  intro i f v hv p dense q qp
  obtain ⟨r, witness, rq⟩ := dense q qp
  exact ⟨r, reflects i f v hv r witness, rq⟩

/-!
### 16.73  The exact reflection criterion

**Theorem.** For T contained in U, dense reflection
is equivalent to agreement of forcing on every
formula at every assignment from T and every
condition.

**Proof.** Assume dense reflection and induct on the
formula. Atoms agree by definition. Conjunction
uses both induction hypotheses, and negation uses
the equivalence at each stronger condition. For an
existential going from T to U, keep the same
refinements and witnesses and use their membership
in U. Going from U to T, use dense reflection.
In either case, assigning the chosen T-witness to
the bound register keeps the assignment in T, so
the induction hypothesis applies to the body.

Conversely, test the agreement hypothesis on the
existential formula. It changes dense availability
in U into dense availability in T with the body
tested over T. At each refinement, the witness is
in T, so agreement applied to the updated assignment
allows us to test the body over U instead. This is
the required dense reflection. □
-/

theorem dense_reflection_iff_forcing_agrees {T U : Set (NameTree P)} (sub : T ⊆ U) :
    DenseWitnessReflection T U ↔
      ∀ (f : Formula) (v : Nat → NameTree P), OnDomain T v →
        ∀ p : P, forcesFormula T f v p ↔ forcesFormula U f v p := by
  constructor
  · intro reflects f
    induction f with
    | member => intro v hv p; exact Iff.rfl
    | equal => intro v hv p; exact Iff.rfl
    | both f g ihf ihg =>
      intro v hv p
      exact and_congr (ihf v hv p) (ihg v hv p)
    | neg f ih =>
      intro v hv p
      rw [forcesFormula, forcesFormula, Refutes, Refutes]
      exact forall_congr' fun q =>
        imp_congr_right fun _ => not_congr (ih v hv q)
    | someAt i f ih =>
      intro v hv p
      rw [forcesFormula, forcesFormula]
      constructor
      · intro dense q qp
        obtain ⟨r, ⟨x, hx, test⟩, rq⟩ := dense q qp
        exact ⟨r, ⟨x, sub hx, (ih _ (assign_domain hv i hx) r).mp test⟩, rq⟩
      · intro dense q qp
        obtain ⟨r, ⟨x, hx, test⟩, rq⟩ := reflects i f v hv p dense q qp
        exact ⟨r, ⟨x, hx, (ih _ (assign_domain hv i hx) r).mpr test⟩, rq⟩
  · intro agrees i f v hv p dense q qp
    have old := (agrees (.someAt i f) v hv p).mpr dense
    obtain ⟨r, ⟨x, hx, test⟩, rq⟩ := old q qp
    exact ⟨r, ⟨x, hx, (agrees f _ (assign_domain hv i hx) r).mp test⟩, rq⟩

/-!
### 16.74  Compare the tables of quantified cuts

**Corollary.** Assume T is contained in U, T is closed
under children, and U densely reflects witnesses into T. For a cut of a T-input with
a T-assignment, the domain can be changed from T to
U without changing the tree.

**Proof.** For each slot of the input, its child
belongs to T. Thus putting that child in the test
register preserves admission of the parameters.
Section 16.73 gives equivalence of the two forcing
tests at every slot and condition. Propositional
and function extensionality identify the tables,
so their cuts are equal. □

The argument concerns the cut table and its original
children. It does not identify output trees, which
require a further selection of witnesses.

**Example.** Dense reflection fails in the one-slot
example from Section 16.62. Set the acceptance test
identically true. Reflection would identify the two
cut trees by the corollary, but the empty set belongs
to the value of exactly the bigger-domain cut. □
-/

theorem cut_eq_of_dense_reflection {T U : Set (NameTree P)}
    (sub : T ⊆ U) (reflects : DenseWitnessReflection T U) (closed : ClosedNames T)
    {t : NameTree P} (ht : t ∈ T) (i : Nat) (f : Formula)
    {v : Nat → NameTree P} (hv : OnDomain T v) :
    cutTree T t i f v = cutTree U t i f v := by
  have table :
      (fun j : slots t => fun q : P => forcesFormula T f (assign v i (childAt t j)) q) =
      (fun j : slots t => fun q : P => forcesFormula U f (assign v i (childAt t j)) q) := by
    funext j q
    exact propext ((dense_reflection_iff_forcing_agrees sub).mp reflects
      f _ (assign_domain hv i (closed t ht j)) q)
  exact congrArg (cutFromTable t) table

theorem reflection_fails_for_gated_domain (p : P) :
    let t := gate p (leaf P)
    let y := gate p t
    let T : Set (NameTree P) := {leaf P, t}
    let U : Set (NameTree P) := insert y T
    ¬ DenseWitnessReflection T U := by
  dsimp only
  intro reflects
  obtain ⟨sub, closed, _, hv, absent, present⟩ :=
    cut_changes_on_domain_extension (A := fun _ : P => True) p trivial
  have eq := cut_eq_of_dense_reflection sub reflects closed (Or.inr rfl) 0
    (.someAt 1 (.member 2 1)) hv
  rw [eq] at absent
  exact absent present

/-!
### 16.75  A fixed ambient domain for requests

Use the set of all countably branching presentations
as the fixed ambient domain. It contains the tree of
each presented name. Section 16.57 shows that a cut of
a presented input over this ambient domain again has
a presentation.

There are three kinds of requests at a round. A request
can retain a named input, take its cut with finite
parameters, or find a witness for an ambient test at a
specified condition. The last request chooses a
presented witness if one exists, and otherwise retains
the first name. Its specification follows directly
from the chosen witness property. The test domain
does not change with the round.
-/

def branchingAmbient (P : Type) : Set (NameTree P) :=
  {t | CountablyBranching t}

noncomputable def chooseReflectedName (fallback : PresentedName P)
    (i : Nat) (f : Formula) (v : Nat → NameTree P) (q : P) : PresentedName P := by
  classical
  exact if h : ∃ t : PresentedName P,
      forcesFormula (branchingAmbient P) f (assign v i t.val) q
    then Classical.choose h
    else fallback

theorem chosen_reflected_name_forces (fallback : PresentedName P)
    (i : Nat) (f : Formula) (v : Nat → NameTree P) (q : P)
    (h : ∃ t : PresentedName P, forcesFormula (branchingAmbient P) f (assign v i t.val) q) :
    forcesFormula (branchingAmbient P) f
      (assign v i (chooseReflectedName fallback i f v q).val) q := by
  unfold chooseReflectedName
  rw [dite_eq_left h]
  exact Classical.choose_spec h

abbrev AmbientRosterRequest (P : Type) :=
  Nat ⊕ ((Nat × Query Nat) ⊕ (P × Query Nat))

noncomputable def ambientRosterOutput [Countable P] (L : Nat → PresentedName P) :
    AmbientRosterRequest P → PresentedName P
  | .inl n => L n
  | .inr (.inl (n, q)) =>
    let t := L n
    let f := parseScript q.1
    let w := (fun j => (L j).val) ∘ pad 0 q.2.1
    ⟨cutTree (branchingAmbient P) t.val q.2.2 f w,
      cut_countably_branching t.property (branchingAmbient P) q.2.2 f w⟩
  | .inr (.inr (p, q)) =>
    let f := parseScript q.1
    let w := (fun j => (L j).val) ∘ pad 0 q.2.1
    chooseReflectedName (L 0) q.2.2 f w p

noncomputable def ambientRosterSeeds [Encodable P]
    (L : Nat → PresentedName P) (n : Nat) : PresentedName P :=
  match Encodable.decode n with
  | none => L 0
  | some r => ambientRosterOutput L r

/-!
### 16.76  Close each round after filling its requests

Decode the initial-roster requests into seeds for the
next round and enlarge these seeds by the construction
of Section 16.68. Every ambient request already occurs
in the seed list at its own code, so gets retained in the
enlargement. In particular every old input is retained
by the first tag. Encode a round and a place within that
round to obtain a single roster.

**Lemma.** The round ranges increase. The range of the
single roster consists precisely of the trees in at
least one round, and it is contained in the ambient
domain.

**Proof.** Retention supplies each successor inclusion;
compose inclusions for greater round indices. Decode
an address to obtain a round, using the first seed in
round zero at an invalid code. Conversely, encode an
address for the selected round and entry. Each such
entry carries its proof of countable branching. □
-/

theorem ambient_request_mem [Encodable P] (p : P)
    (L : Nat → PresentedName P) (r : AmbientRosterRequest P) :
    (ambientRosterOutput L r).val ∈ Set.range
      (fun j => (enlargePresentedRoster (ambientRosterSeeds L) j).val) :=
  (initial_roster_extension p (ambientRosterSeeds L)).1
    ⟨Encodable.encode r, by simp only [ambientRosterSeeds, Encodable.encodek]⟩

noncomputable def reflectedRounds [Encodable P] (L : Nat → PresentedName P) :
    Nat → Nat → PresentedName P
  | 0 => L
  | k + 1 => enlargePresentedRoster (ambientRosterSeeds (reflectedRounds L k))

noncomputable def reflectedRoundRange [Encodable P] (L : Nat → PresentedName P)
    (k : Nat) : Set (NameTree P) :=
  Set.range fun j => (reflectedRounds L k j).val

theorem reflected_round_mono [Encodable P] (p : P) (L : Nat → PresentedName P) :
    Monotone (reflectedRoundRange L) :=
  monotone_nat_of_le_succ fun k => by
    rintro _ ⟨i, rfl⟩
    exact ambient_request_mem p (reflectedRounds L k) (.inl i)

noncomputable def reflectedRoster [Encodable P] (L : Nat → PresentedName P)
    (n : Nat) : NameTree P :=
  match (Encodable.decode n : Option (Nat × Nat)) with
  | none => (L 0).val
  | some (k, j) => (reflectedRounds L k j).val

theorem mem_reflected_roster [Encodable P] (L : Nat → PresentedName P) {t : NameTree P} :
    t ∈ Set.range (reflectedRoster L) ↔ ∃ k, t ∈ reflectedRoundRange L k := by
  constructor
  · rintro ⟨n, rfl⟩
    cases e : (Encodable.decode n : Option (Nat × Nat)) with
    | none => exact ⟨0, 0, by simp only [reflectedRoster, e, reflectedRounds]⟩
    | some pair =>
      rcases pair with ⟨k, j⟩
      exact ⟨k, j, by simp only [reflectedRoster, e]⟩
  · rintro ⟨k, j, e⟩
    exact ⟨Encodable.encode (k, j),
      by simpa only [reflectedRoster, Encodable.encodek] using e⟩

theorem reflected_subset_ambient [Encodable P] (L : Nat → PresentedName P) :
    Set.range (reflectedRoster L) ⊆ branchingAmbient P := by
  intro t ht
  obtain ⟨k, i, rfl⟩ := (mem_reflected_roster L).mp ht
  exact (reflectedRounds L k i).property

/-!
### 16.77  Put the relevant parameters in one round

A request can encode a finite list of indices even
though an assignment is an infinite sequence. To use
this fact at the limit, first bring the finitely many
relevant parameter names together.

**Lemma.** Given a starting round and an assignment
into the final range, some round at least that late
has a padded indexed assignment that agrees on the
free registers of a specified formula.

**Proof.** Each entry below the width of the formula
appears in some round. Induct on the length of the
initial segment. Start with the requested starting
round for the empty segment. To add an entry, take
the larger of its round and the round for the
preceding segment and use the inclusions of Section
16.76. Pad the assignment outside the segment with
the first name in the common round. Represent the
padded assignment by a finite list of indices in
that round, using Section 16.26e. Agreement on the
free registers follows in two steps, first for the
padding and then for the list of indices. □
-/

theorem reflected_assignment_at [Encodable P] (p : P) (L : Nat → PresentedName P)
    (k : Nat) (f : Formula) (v : Nat → NameTree P)
    (hv : OnDomain (Set.range (reflectedRoster L)) v) :
    ∃ n, k ≤ n ∧ ∃ xs : List Nat,
      Agrees f v ((fun j => (reflectedRounds L n j).val) ∘ pad 0 xs) := by
  have bound (m : Nat) : ∃ n, k ≤ n ∧ ∀ j < m, v j ∈ reflectedRoundRange L n := by
    induction m with
    | zero => exact ⟨k, le_rfl, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    | succ m ih =>
      obtain ⟨n, kn, early⟩ := ih
      obtain ⟨l, last⟩ := (mem_reflected_roster L).mp (hv m)
      refine ⟨max n l, le_trans kn (le_max_left n l), fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with smaller | same
      · exact reflected_round_mono p L (le_max_left n l) (early j smaller)
      · subst j
        exact reflected_round_mono p L (le_max_right n l) last
  obtain ⟨n, kn, params⟩ := bound (width f)
  let V := fun j => (reflectedRounds L n j).val
  let w : Nat → NameTree P := fun j => if j < width f then v j else V 0
  have hw : OnDomain (Set.range V) w := by
    intro j
    by_cases h : j < width f
    · simpa only [w, ite_eq_left h, V, reflectedRoundRange] using params j h
    · exact ⟨0, by simp only [w, ite_eq_right h]⟩
  obtain ⟨xs, same⟩ := represent_assignment V 0 f hw
  refine ⟨n, kn, xs, fun j free => ?_⟩
  have eq : v j = w j := by simp only [w, ite_eq_left (free_lt free)]
  exact eq.trans (same j free)

/-!
### 16.78  Direct reflection at the final range

**Theorem.** The range of the roster of Section 16.76
reflects individual witnesses from the branching
ambient domain at the same condition.

**Proof.** Fix a proposed witness and bring the free
parameters into a common round by Section 16.77.
Request a witness at the given condition for the
script and its coded assignment in that round. The
original witness passes this coded test because the
assignments agree on free registers after inserting
the witness. Thus the request chooses a passing
presented name, which occurs in the next round.
Returning from the coded to the original assignment
preserves the test again. The selected name is in
the final range and serves at the given condition. □
-/

theorem reflected_roster_direct [Encodable P] (p : P) (L : Nat → PresentedName P) :
    DirectWitnessReflection (Set.range (reflectedRoster L)) (branchingAmbient P) := by
  intro i f v hv q h
  obtain ⟨t, ht, witness⟩ := h
  obtain ⟨n, _, xs, same⟩ := reflected_assignment_at p L 0 f v hv
  let R := reflectedRounds L n
  let w := (fun j => (R j).val) ∘ pad 0 xs
  let r : AmbientRosterRequest P := .inr (.inr (q, script f, xs, i))
  have witness' : ∃ x : PresentedName P,
      forcesFormula (branchingAmbient P) f (assign w i x.val) q :=
    ⟨⟨t, ht⟩, (forcing_agrees (branchingAmbient P) (agrees_write same i t) q).mp witness⟩
  let y := (ambientRosterOutput R r).val
  have present : y ∈ reflectedRoundRange L (n + 1) := ambient_request_mem p R r
  have verified : forcesFormula (branchingAmbient P) f (assign w i y) q := by
    change forcesFormula (branchingAmbient P) f
      (assign w i (chooseReflectedName (R 0) i (parseScript (script f)) w q).val) q
    rw [parse_script]
    exact chosen_reflected_name_forces (R 0) i f w q witness'
  exact ⟨y, (mem_reflected_roster L).mpr ⟨n + 1, present⟩,
    (forcing_agrees (branchingAmbient P) (agrees_write same i y) q).mpr verified⟩

/-!
### 16.79  Exercise. Local closure of the reflected roster

**Problem.** Prove that the reflected roster is closed
under children, guarded pairs and unions, and that it
contains all indexed ordinal collectors.

**Difficulty.** ★★★★

**Conceptual hint.** At each successor, the requested
seeds are enlarged by a locally closed roster.

**Strategy.** For a pair of earlier names, take the
larger of their two round indices before using a
local closure clause. For a collector, no earlier
input is needed.

**Solution.** Take a round containing the input and
retain it at the successor. This successor is locally
closed by Section 16.55a applied to the enlarged seed
list, so it contains the given child or union. For
pairing, first carry both names to the larger round
by the inclusions, and then retain both at the
successor and use its pairing clause. The indexed
collector belongs already to the first successor
round. Each output thus appears in the final list. □
-/

theorem reflected_roster_locally_closed [Encodable P] (p : P)
    (L : Nat → PresentedName P) :
    let T := Set.range (reflectedRoster L)
    ClosedNames T ∧ PairClosed T ∧
      (∀ t ∈ T, unionTree t ∈ T) ∧ (∀ b, indexedCollector b ∈ T) := by
  have next k := (localRoster_closed p
    (initialRosterSeeds (ambientRosterSeeds (reflectedRounds L k)))).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t h i
    obtain ⟨k, hk⟩ := (mem_reflected_roster L).mp h
    exact (mem_reflected_roster L).mpr
      ⟨k + 1, (next k).1 t (reflected_round_mono p L (Nat.le_succ k) hk) i⟩
  · intro b s hs t ht
    obtain ⟨k, hk⟩ := (mem_reflected_roster L).mp hs
    obtain ⟨m, hm⟩ := (mem_reflected_roster L).mp ht
    let n := max k m
    have es := reflected_round_mono p L (le_trans (le_max_left k m) (Nat.le_succ n)) hk
    have et := reflected_round_mono p L (le_trans (le_max_right k m) (Nat.le_succ n)) hm
    exact (mem_reflected_roster L).mpr ⟨n + 1, (next n).2.1 b s es t et⟩
  · intro t h
    obtain ⟨k, hk⟩ := (mem_reflected_roster L).mp h
    exact (mem_reflected_roster L).mpr
      ⟨k + 1, (next k).2.2.1 t (reflected_round_mono p L (Nat.le_succ k) hk)⟩
  · intro b
    exact (mem_reflected_roster L).mpr ⟨1, (next 0).2.2.2 b⟩

/-!
### 16.80  Closing the same roster under quantified cuts

**Theorem.** For an encodable preorder and a starting
condition, the reflected roster is closed under its
own cuts, for all formulas and all admitted parameter
assignments.

**Proof.** Find a round containing the input and move
the free parameters into this or a later round. In
that round request the cut over the fixed branching
ambient domain. Its script and finite assignment
describe an ambient cut with the same free
parameters, so Section 16.26b identifies this tree
with the desired ambient cut. By direct reflection
and child closure, Section 16.74 identifies that
ambient cut with the cut over the final roster
itself. The requested tree occurs in the successor
round and therefore lies in the final range. □

This gives the exact cut clause, including for
quantified formulas, on a roster with the local
properties of Section 16.79. It does not give the
remaining clauses of Section 16.27, which still
involve powers, searches and selected output names
for the final roster.
-/

theorem reflected_roster_cut_closed [Encodable P] (p : P)
    (L : Nat → PresentedName P) : CutClosed (Set.range (reflectedRoster L)) := by
  intro f i v hv t ht
  let T := Set.range (reflectedRoster L)
  let U := branchingAmbient P
  obtain ⟨k, hk⟩ := (mem_reflected_roster L).mp ht
  obtain ⟨n, kn, xs, same⟩ := reflected_assignment_at p L k f v hv
  obtain ⟨j, rfl⟩ := reflected_round_mono p L kn hk
  let R := reflectedRounds L n
  let w := (fun j => (R j).val) ∘ pad 0 xs
  let r : AmbientRosterRequest P := .inr (.inl (j, script f, xs, i))
  have mem := ambient_request_mem p R r
  change cutTree U (R j).val i (parseScript (script f)) w ∈ reflectedRoundRange L (n + 1) at mem
  rw [parse_script] at mem
  have eq : cutTree T (R j).val i f v = cutTree U (R j).val i f w :=
    (cut_eq_of_dense_reflection (reflected_subset_ambient L)
      (dense_reflection_of_direct (reflected_roster_direct p L))
      (reflected_roster_locally_closed p L).1 ht i f hv).trans
      (cut_tree_local U (R j).val i same)
  rw [eq]
  exact (mem_reflected_roster L).mpr ⟨n + 1, mem⟩

/-!
### 16.81  Carry an output position into the ambient domain

A position in Section 10.62 consists of an input slot and a
condition below its label, together with evidence that the
relation has a forced output there. Fix nested name domains
T and U, with T closed under children, and assume that T
densely reflects witnesses from U. To move a T-position into
U, keep the input slot and condition. Lift its witness by
inclusion. Applying Section 16.73 to the assignment with
both registers overwritten transfers the formula test. The
ambient construction can now choose its own name at this
position, even though we used a T-name to prove eligibility.

**Lemma.** For an admitted input and assignment this
operation preserves the input slot and condition. There is
no claim about the child chosen by the ambient construction.
-/

variable {U : Set (NameTree P)}

def outputPositionInAmbient (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (d : OutputSlot T t f v) :
    OutputSlot U t f v := by
  have witness : ∃ s ∈ U, forcesFormula U f
      (assign (assign v 0 (childAt t d.1)) 1 s) d.2.val := by
    obtain ⟨s, hs, test⟩ := d.2.property.2
    have on := assign_domain (assign_domain hv 0 (closed t ht d.1)) 1 hs
    have lifted :=
      ((dense_reflection_iff_forcing_agrees sub).mp reflection f _ on d.2.val).mp test
    exact ⟨s, sub hs, lifted⟩
  exact ⟨d.1, d.2.val, d.2.property.1, witness⟩

theorem output_position_in_ambient_keeps_indices (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (d : OutputSlot T t f v) :
    (outputPositionInAmbient sub reflection closed ht hv d).1 = d.1 ∧
      (outputPositionInAmbient sub reflection closed ht hv d).2.val = d.2.val :=
  ⟨rfl, rfl⟩

/-!
### 16.82  Recover the chosen ambient name through child closure

Suppose the whole ambient output tree belongs to T. Every
child of this tree belongs to T by closure under children.
At any eligible ambient position, the child is exactly the
ambient choice. Thus the source child and the chosen output
are both admitted, and the two overwrites of the assignment
stay inside T.

**Lemma.** When the condition at the position is accepted by
a filter with uniform truth for T, the chosen ambient child
represents an object in the value domain of T and the
relation holds there. Use Section 16.73 to transfer the
ambient forcing test back to T. Uniform truth converts that
test at the accepted condition to the interpreted relation.
-/

theorem selected_ambient_output (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (good : UniformTruth T A)
    (closed : ClosedNames T) (ht : t ∈ T) (hv : OnDomain T v)
    (built : outputTree U t f v ∈ T) (d : OutputSlot U t f v) (hd : A d.2.val) :
    value A (pickOutput d) ∈ valueDomain A T ∧
      Relates (valueDomain A T) f (value A ∘ v)
        (value A (childAt t d.1)) (value A (pickOutput d)) := by
  have child : pickOutput d ∈ T := closed (outputTree U t f v) built d
  have on := assign_domain (assign_domain hv 0 (closed t ht d.1)) 1 child
  have localTest := ((dense_reflection_iff_forcing_agrees sub).mp
    reflection f _ on d.2.val).mpr (picked d).2
  have reading := (good f _ on).mp ⟨d.2.val, hd, localTest⟩
  unfold TrueAt at reading
  rw [value_assign, value_assign] at reading
  exact ⟨⟨pickOutput d, child, rfl⟩, reading⟩

/-!
### 16.83  Exercise. Read both directions of the ambient image

**Problem.** Suppose the ambient output tree and its input
belong to T. Use the hypotheses of Section 16.82 and the
filter laws. Show that its value is the exact image when the
relation is single valued on the source value.

**Difficulty.** ★★★★★

**Conceptual hint.** Use a selected ambient edge in the
forward direction. In the reverse direction, first find a
position using only the smaller domain.

**Strategy.** Move that position into U without changing its
condition. Apply single-valuedness inside T to the ambient
choice and the desired output.

**Solution.** Membership in the ambient output value gives a
selected position. Upward closure of the filter accepts the
weaker source label, so the input child gives a source
member. Section 16.82 places the chosen output in the value
domain and verifies the relation. Conversely, for a related
input and output, Section 10.65 supplies a T-position with
an accepted condition. Section 16.81 keeps the same
condition and input child in U. The chosen ambient output
represents a T-object related to the same input by Section
16.82. Single-valuedness identifies that value with the
desired output. This selected position witnesses membership.
-/

theorem ambient_output_image (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (built : outputTree U t f v ∈ T)
    (uniq : SingleOn (valueDomain A T) f (value A ∘ v) (value A t)) :
    IsImage (valueDomain A T) f (value A ∘ v) (value A t)
      (value A (outputTree U t f v)) := by
  intro y
  constructor
  · intro hy
    obtain ⟨d, active, same⟩ := (value_mem A _ _).mp hy
    change OutputSlot U t f v at d
    change A d.2.val at active
    change value A (pickOutput d) = y at same
    have read := selected_ambient_output sub reflection good closed ht hv built d active
    have input := ha.2.1 _ _ active d.2.property.1
    rw [← same]
    exact ⟨read.1, _, (value_mem A t _).mpr ⟨d.1, input, rfl⟩, read.2⟩
  · rintro ⟨hy, x, hx, rel⟩
    obtain ⟨d, active, source⟩ := output_slot ha good closed ht hv hy hx rel
    let a := outputPositionInAmbient sub reflection closed ht hv d
    obtain ⟨slot, condition⟩ :=
      output_position_in_ambient_keeps_indices sub reflection closed ht hv d
    have a_active : A a.2.val := by
      change A (outputPositionInAmbient sub reflection closed ht hv d).2.val
      rw [condition]
      exact active
    obtain ⟨member, read⟩ :=
      selected_ambient_output sub reflection good closed ht hv built a a_active
    have a_source : value A (childAt t a.1) = x := by
      change value A (childAt t (outputPositionInAmbient sub reflection closed ht hv d).1) = x
      rw [slot]
      exact source
    rw [a_source] at read
    exact (value_mem A _ _).mpr ⟨a, a_active, uniq x hx _ member y hy read rel⟩

/-!
### 16.84  Two constructions can give one image

**Corollary.** Under the hypotheses of Section 16.83,
evaluating the ambient output tree and evaluating the
output tree computed over T give the same set. Both values
are exact images for the relation interpreted in T.
Section 10.60 identifies any two sets with that membership
test. This compares values and leaves open equality of the
presentations and membership of the T-output tree in T.
-/

theorem ambient_output_value_agrees (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (built : outputTree U t f v ∈ T)
    (uniq : SingleOn (valueDomain A T) f (value A ∘ v) (value A t)) :
    value A (outputTree U t f v) = value A (outputTree T t f v) :=
  image_unique
    (ambient_output_image sub reflection ha good closed ht hv built uniq)
    (output_image ha good closed ht hv uniq)

/-!
### 16.85  Replacement from precomputed ambient outputs

**Definition.** Say that T contains the ambient outputs
from U when every input tree and assignment from T has its
U-output tree in T. The relation formula is arbitrary.

**Theorem.** Under inclusion, dense reflection, child
closure, and uniform truth for a filter, containing the
ambient outputs suffices for the Replacement scheme in the
value domain of T. Given parameters in that domain, lift
them to an assignment of names using Section 10.29. Lift the
input set to one admitted name. Its ambient output tree
belongs to T by hypothesis and represents an object in
the value domain. Section 16.83 verifies that this object
is the exact image of the input under the given relation.

To use the theorem with the roster of Section 16.76 we still
have to extend the list of requests to keep these ambient
outputs. The theorem supplies a semantic route without
requiring closure under the output tree computed using the
final roster itself.
-/

def ContainsAmbientOutputs (T U : Set (NameTree P)) : Prop :=
  ∀ t ∈ T, ∀ (f : Formula) (v : Nat → NameTree P),
    OnDomain T v → outputTree U t f v ∈ T

theorem replacement_of_ambient_outputs (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (build : ContainsAmbientOutputs T U) : ReplacementScheme (valueDomain A T) := by
  intro f a adm
  obtain ⟨v, hv, rfl⟩ := lift_parameters adm
  rintro _ ⟨t, ht, rfl⟩ uniq
  have ready := build t ht f v hv
  exact ⟨_, ⟨_, ready, rfl⟩,
    ambient_output_image sub reflection ha good closed ht hv ready uniq⟩

/-!
### 16.86  Schedule output requests before reflecting

Retain every old entry. Add a request consisting of an input
index, the script of a formula, and a finite list of parameter
indices. Decode the list with default index zero, as in
Section 9.31. Interpret the output construction in the fixed
ambient domain of countably branching trees.

**Lemma.** Each new request produces a presented name. The
input name is already countably branching. Section 16.58
counts the possible pairs of an input slot and a condition,
and every child chosen in the ambient domain is countably
branching by definition. Thus the whole output tree carries
the requisite proof.
-/

abbrev OutputRosterRequest := Nat ⊕ (Nat × List Token × List Nat)

noncomputable def outputRosterEntry [Countable P] (L : Nat → PresentedName P) :
    OutputRosterRequest → PresentedName P
  | .inl j => L j
  | .inr (j, code, xs) =>
    let w := (fun k => (L k).val) ∘ pad 0 xs
    ⟨outputTree (branchingAmbient P) (L j).val (parseScript code) w,
      output_countably_branching (L j).property (branchingAmbient P)
        (fun _ hs => hs) (parseScript code) w⟩

noncomputable def outputRosterSeeds [Countable P] (L : Nat → PresentedName P)
    (j : Nat) : PresentedName P :=
  match Encodable.decode j with
  | none => L 0
  | some r => outputRosterEntry L r

/-!
### 16.87  Alternate the two enlargements

Begin with the given list. At a successor, complete the list
of output requests and take the reflected roster of those
seeds. The resulting list has its own countable presentations,
so repeat the procedure. Enumerate the outer rounds by pairs
of natural numbers. A code which decodes to no pair returns
the first seed.

**Lemma.** Every requested tree enters the immediately
following round. Its request code puts it among the seeds of
that round, and the inner reflection retains each seed in its
zero round. Old entries are requests of the first kind. Hence
the round ranges increase, and membership in the final range
means membership in at least one round.
-/

noncomputable def outputReflectedRound [Encodable P] (L : Nat → PresentedName P) :
    Nat → Nat → PresentedName P
  | 0 => L
  | k + 1 => fun j =>
    ⟨reflectedRoster (outputRosterSeeds (outputReflectedRound L k)) j,
      reflected_subset_ambient _ ⟨j, rfl⟩⟩

noncomputable def outputRoundRange [Encodable P] (L : Nat → PresentedName P)
    (k : Nat) : Set (NameTree P) :=
  Set.range fun j => (outputReflectedRound L k j).val

theorem output_request_next [Encodable P] (L : Nat → PresentedName P)
    (k : Nat) (r : OutputRosterRequest) :
    (outputRosterEntry (outputReflectedRound L k) r).val ∈ outputRoundRange L (k + 1) := by
  change _ ∈ Set.range (reflectedRoster (outputRosterSeeds (outputReflectedRound L k)))
  apply (mem_reflected_roster _).mpr
  exact ⟨0, Encodable.encode r,
    by simp only [reflectedRounds, outputRosterSeeds, Encodable.encodek]⟩

theorem output_round_mono [Encodable P] (L : Nat → PresentedName P) :
    Monotone (outputRoundRange L) :=
  monotone_nat_of_le_succ fun k => by
    rintro _ ⟨j, rfl⟩
    exact output_request_next L k (.inl j)

noncomputable def outputReflectedRoster [Encodable P] (L : Nat → PresentedName P)
    (n : Nat) : NameTree P :=
  match (Encodable.decode n : Option (Nat × Nat)) with
  | none => (L 0).val
  | some (k, j) => (outputReflectedRound L k j).val

theorem mem_output_reflected_roster [Encodable P] (L : Nat → PresentedName P)
    {t : NameTree P} :
    t ∈ Set.range (outputReflectedRoster L) ↔ ∃ k, t ∈ outputRoundRange L k := by
  constructor
  · rintro ⟨n, rfl⟩
    cases e : (Encodable.decode n : Option (Nat × Nat)) with
    | none => exact ⟨0, 0, by simp only [outputReflectedRoster, e, outputReflectedRound]⟩
    | some ij =>
      rcases ij with ⟨i, j⟩
      exact ⟨i, j, by simp only [outputReflectedRoster, e]⟩
  · rintro ⟨k, j, e⟩
    exact ⟨Encodable.encode (k, j),
      by simpa only [outputReflectedRoster, Encodable.encodek] using e⟩

/-!
### 16.88  Find a common round for the free registers

**Lemma.** Suppose a formula is evaluated with an assignment
into the final range. Starting from any given round, some
later round supplies a finite code agreeing with the assignment
on the free registers. The code need only describe a single
round, although the original assignment can use infinitely
many rounds.

**Proof.** Induct on the length of the initial segment of the
assignment. When a new entry is needed, choose a round
containing it and take the maximum with the earlier bound.
At the width of the formula, pad outside the segment with the
first entry in that round. Section 9.31 represents the padded
assignment by a finite list of indices, and every free
register lies below the recorded width.
-/

theorem output_assignment_at [Encodable P] (L : Nat → PresentedName P)
    (k : Nat) (f : Formula) (v : Nat → NameTree P)
    (hv : OnDomain (Set.range (outputReflectedRoster L)) v) :
    ∃ n, k ≤ n ∧ ∃ xs : List Nat,
      Agrees f v ((fun j => (outputReflectedRound L n j).val) ∘ pad 0 xs) := by
  have bound (m : Nat) : ∃ n, k ≤ n ∧ ∀ j < m, v j ∈ outputRoundRange L n := by
    induction m with
    | zero => exact ⟨k, le_rfl, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    | succ m ih =>
      obtain ⟨n, kn, early⟩ := ih
      obtain ⟨l, last⟩ := (mem_output_reflected_roster L).mp (hv m)
      refine ⟨max n l, le_trans kn (le_max_left n l), fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with smaller | same
      · exact output_round_mono L (le_max_left n l) (early j smaller)
      · subst j
        exact output_round_mono L (le_max_right n l) last
  obtain ⟨n, kn, params⟩ := bound (width f)
  let V := fun j => (outputReflectedRound L n j).val
  let w : Nat → NameTree P := fun j => if j < width f then v j else V 0
  have hw : OnDomain (Set.range V) w := by
    intro j
    by_cases h : j < width f
    · simpa only [w, ite_eq_left h, V, outputRoundRange] using params j h
    · exact ⟨0, by simp only [w, ite_eq_right h]⟩
  obtain ⟨xs, same⟩ := represent_assignment V 0 f hw
  refine ⟨n, kn, xs, fun j free => ?_⟩
  have eq : v j = w j := by simp only [w, ite_eq_left (free_lt free)]
  exact eq.trans (same j free)

/-!
### 16.89  Reflect at a successor and retain the witness

**Theorem.** The final range lies in the ambient domain and
has direct witness reflection there.

**Proof.** Every entry carries a branching certificate.
For reflection, replace the free parameters by the code from
Section 16.88. All names in that coded assignment belong to
the selected round, hence to its successor. The successor
itself is a reflected roster inside the same ambient domain.
Put the original ambient witness into the designated register
of the coded assignment. Agreement on the free registers
preserves the forcing test. Direct reflection in the successor
provides a witness at the same condition. This name is in the
final range, and updating the original assignment with it
preserves the test in the other direction.
-/

theorem output_reflected_subset [Encodable P] (L : Nat → PresentedName P) :
    Set.range (outputReflectedRoster L) ⊆ branchingAmbient P := by
  intro t ht
  obtain ⟨k, j, rfl⟩ := (mem_output_reflected_roster L).mp ht
  exact (outputReflectedRound L k j).property

theorem output_reflected_direct [Encodable P] (p : P) (L : Nat → PresentedName P) :
    DirectWitnessReflection (Set.range (outputReflectedRoster L)) (branchingAmbient P) := by
  intro i f v hv q h
  obtain ⟨t, ht, witness⟩ := h
  obtain ⟨n, _, xs, same⟩ := output_assignment_at L 0 f v hv
  let w := (fun j => (outputReflectedRound L n j).val) ∘ pad 0 xs
  have on : OnDomain (outputRoundRange L (n + 1)) w :=
    fun j => output_round_mono L (Nat.le_succ n) ⟨pad 0 xs j, rfl⟩
  have test := (forcing_agrees (branchingAmbient P) (agrees_write same i t) q).mp witness
  have direct : DirectWitnessReflection (outputRoundRange L (n + 1)) (branchingAmbient P) :=
    reflected_roster_direct p (outputRosterSeeds (outputReflectedRound L n))
  obtain ⟨y, hy, force⟩ := direct i f w on q ⟨t, ht, test⟩
  exact ⟨y, (mem_output_reflected_roster L).mpr ⟨n + 1, hy⟩,
    (forcing_agrees (branchingAmbient P) (agrees_write same i y) q).mpr force⟩

/-!
### 16.90  Exercise. Take the exact output from the common round

**Problem.** Prove that the final roster contains its
ambient outputs, for arbitrary formulas and all admitted
assignments. Also show that adding these requests has not
destroyed closure under children.

**Difficulty.** ★★★★★

**Conceptual hint.** The input and the free parameters may
first occur in different rounds. The final roster is not
itself the list used to evaluate a request.

**Strategy.** Use the input's occurrence as the lower bound
in Section 16.88. Compare the output tables in the same
ambient domain. For a child, go to the successor of a round
containing its parent.

**Solution.** The common round contains the input and supplies
a finite code for the parameters. Request an output at the
input's index in that round with the script of the given
formula and the finite parameter code. It enters the successor
by Section 16.87. Section 16.26c identifies output trees
computed in a fixed domain on assignments agreeing at the
free registers. It identifies exactly the requested tree,
so that tree belongs to the final roster. A parent's entry
persists to the successor. This successor is an inner
reflected roster and contains every child of the parent by
Section 16.79. Each child therefore belongs to the final
roster as well.
-/

theorem output_reflected_outputs [Encodable P] (L : Nat → PresentedName P) :
    ContainsAmbientOutputs (Set.range (outputReflectedRoster L)) (branchingAmbient P) := by
  intro t ht f v hv
  obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp ht
  obtain ⟨n, kn, xs, same⟩ := output_assignment_at L k f v hv
  obtain ⟨j, rfl⟩ := output_round_mono L kn hk
  let r : OutputRosterRequest := .inr (j, script f, xs)
  have built := output_request_next L n r
  change outputTree (branchingAmbient P) (outputReflectedRound L n j).val
    (parseScript (script f)) ((fun i => (outputReflectedRound L n i).val) ∘ pad 0 xs) ∈
      outputRoundRange L (n + 1) at built
  rw [parse_script, ← output_tree_local (branchingAmbient P) _ same] at built
  exact (mem_output_reflected_roster L).mpr ⟨n + 1, built⟩

theorem output_reflected_children [Encodable P] (p : P) (L : Nat → PresentedName P) :
    ClosedNames (Set.range (outputReflectedRoster L)) := by
  intro t ht i
  obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp ht
  have closed : ClosedNames (outputRoundRange L (k + 1)) :=
    (reflected_roster_locally_closed p (outputRosterSeeds (outputReflectedRound L k))).1
  exact (mem_output_reflected_roster L).mpr
    ⟨k + 1, closed t (output_round_mono L (Nat.le_succ k) hk) i⟩

/-!
### 16.91  Replacement on the constructed value domain

**Theorem.** For any seed list and initial condition in an
encodable preorder there is a prepared filter containing
that condition such that the value domain of the roster
satisfies the Replacement scheme.

**Proof.** Apply the uniform supply theorem of Section 9.37
to the final list with default index zero. Child closure
was proved in Section 16.90. The supplied filter has uniform
truth for the list. Direct reflection gives dense reflection
by Section 16.72. Now Section 16.85 applies using inclusion
in the fixed ambient domain and the ambient output property.
This conclusion concerns the scheme on the value domain.
Membership of the output tree computed with the final
roster itself is a separate closure question.
-/

theorem output_reflected_replacement [Encodable P] (p : P)
    (L : Nat → PresentedName P) :
    ∃ A : P → Prop,
      RelativeGeneric A (AtomicTests (Set.range (outputReflectedRoster L))) ∧
      UniformTruth (Set.range (outputReflectedRoster L)) A ∧ A p ∧
      ReplacementScheme (valueDomain A (Set.range (outputReflectedRoster L))) := by
  have closed := output_reflected_children p L
  obtain ⟨A, generic, truth, hp⟩ := uniform_supply (outputReflectedRoster L) 0 closed p
  refine ⟨A, generic, truth, hp, ?_⟩
  exact replacement_of_ambient_outputs (output_reflected_subset L)
    (dense_reflection_of_direct (output_reflected_direct p L)) generic.1 truth
    closed (output_reflected_outputs L)

/-!
### 16.92  Keep quantified cuts while adding the output requests

**Theorem.** The same final roster is closed under its
quantified cuts. Its cut algorithm uses the final roster
as the test domain.

**Proof.** Choose the common round for the input and the free
registers. Its successor is an inner reflected roster, is
closed under children, and contains its own cut of the input
at the coded assignment. Both the successor and the final
range reflect witnesses from the fixed ambient domain.
Section 16.74 identifies each of their cuts with a cut over
that ambient domain. Section 16.26b compares those two
ambient cuts, since the assignments agree on the free
registers. Thus the successor contains exactly the required
final cut.
-/

theorem output_reflected_cuts [Encodable P] (p : P) (L : Nat → PresentedName P) :
    CutClosed (Set.range (outputReflectedRoster L)) := by
  intro f i v hv t ht
  let T := Set.range (outputReflectedRoster L)
  let U := branchingAmbient P
  obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp ht
  obtain ⟨n, kn, xs, same⟩ := output_assignment_at L k f v hv
  let S := outputRoundRange L (n + 1)
  let seeds := outputRosterSeeds (outputReflectedRound L n)
  let w := (fun j => (outputReflectedRound L n j).val) ∘ pad 0 xs
  have on : OnDomain S w :=
    fun j => output_round_mono L (Nat.le_succ n) ⟨pad 0 xs j, rfl⟩
  have input : t ∈ S := output_round_mono L (le_trans kn (Nat.le_succ n)) hk
  have cuts : CutClosed S := reflected_roster_cut_closed p seeds
  have built := cuts f i w on t input
  have intoAmbient : S ⊆ U := reflected_subset_ambient seeds
  have reflects : DenseWitnessReflection S U :=
    dense_reflection_of_direct (reflected_roster_direct p seeds)
  have children : ClosedNames S := (reflected_roster_locally_closed p seeds).1
  have late : cutTree S t i f w = cutTree U t i f w :=
    cut_eq_of_dense_reflection intoAmbient reflects children input i f on
  have finalEq : cutTree T t i f v = cutTree U t i f v :=
    cut_eq_of_dense_reflection (output_reflected_subset L)
      (dense_reflection_of_direct (output_reflected_direct p L))
      (output_reflected_children p L) ht i f hv
  change cutTree T t i f v ∈ T
  rw [finalEq, cut_tree_local U t i same, ← late]
  exact (mem_output_reflected_roster L).mpr ⟨n + 1, built⟩

/-!
### 16.93  Force both schemes on the same roster

**Corollary.** For every admitted assignment and every
condition, the roster forces the displayed Separation and
Replacement instances for arbitrary formulas. The finite
registers introduced by each sentence are fresh.

**Proof.** For Separation, apply Section 10.35 to the exact
cut closure and uniform supply of the final roster. For
Replacement, fix any prepared filter containing the
condition. Its value domain satisfies the semantic scheme
by Section 16.85, since the roster contains the ambient
outputs. It is also transitive by child closure. Section
10.87 reads the Replacement sentence in this value domain.
Apply the reading to the values of the admitted assignment
and use the uniform truth criterion of Section 9.38. The
filter was arbitrary among those in that criterion, which
is why the conclusion is a forcing statement.
-/

theorem output_reflected_forces_schemes [Encodable P] (p : P)
    (L : Nat → PresentedName P) (v : Nat → NameTree P)
    (hv : OnDomain (Set.range (outputReflectedRoster L)) v)
    (i : Nat) (f g : Formula) :
    forcesFormula (Set.range (outputReflectedRoster L))
        (separationF i (firstFresh f i) (firstFresh f i + 1) f) v p ∧
      forcesFormula (Set.range (outputReflectedRoster L))
        (replaceF (firstFresh g 1) (firstFresh g 1 + 1) g) v p := by
  let T := Set.range (outputReflectedRoster L)
  have closed : ClosedNames T := output_reflected_children p L
  have supply : UniformSupply T := uniform_supply (outputReflectedRoster L) 0 closed
  refine ⟨forced_separation closed (output_reflected_cuts p L) supply hv p i f, ?_⟩
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen good _
  apply (replace_read (spare_indices g) (domain_transitive closed B) _).mpr
  have adm : ParametersIn (valueDomain B T) (value B ∘ v) :=
    fun k => ⟨v k, hv k, rfl⟩
  exact replacement_of_ambient_outputs (output_reflected_subset L)
    (dense_reflection_of_direct (output_reflected_direct p L)) gen.1 good
    closed (output_reflected_outputs L) g _ adm

/-!
### 16.94  The truth of a finite first-hit test is local

**Lemma.** For a quantifier-free formula, changing the domain
of evaluation leaves its truth at a fixed assignment
unchanged. An atom compares the assigned sets. A conjunction
applies the two induction hypotheses, and negation applies
the induction hypothesis to the negated formula. The
existential clause cannot arise.

The first-hit test of Section 10.98 has this property.
Its first two membership tests are atoms. The earlier misses
are a finite conjunction, built from the equality of the
block with itself and a negated membership test per earlier
index. This test remains local even when the enumeration
of names is infinite.
-/

theorem eval_without_quantifiers {f : Formula} (free : WithoutQuantifiers f)
    (M N : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M f a = evaluateFormula N f a := by
  induction f with
  | member => rfl
  | equal => rfl
  | both f g ihf ihg =>
    simp only [evaluateFormula, ihf free.1, ihg free.2]
  | neg f ih =>
    simp only [evaluateFormula, ih free]
  | someAt i f => exact False.elim free

theorem miss_without_quantifiers (n : Nat) : WithoutQuantifiers (missBefore n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨ih, True.intro⟩

theorem first_test_without_quantifiers (n : Nat) : WithoutQuantifiers (firstTest n) :=
  ⟨True.intro, True.intro, miss_without_quantifiers n⟩

/-!
### 16.95  Use uniform truth for the larger roster

**Lemma.** Let J list names in a domain T and contain the
source name. If a filter admits uniform truth for T, it
satisfies the truth equivalence for each first-hit test
computed over the range of J. All entries in the test
assignment belong to T. Move the forcing test from the
range of J to T using quantifier-free forcing invariance
from Section 16.65. Use uniform truth there, and move the
interpreted test back by Section 16.94.

In particular, this argument does not ask the filter to
be generic separately for the smaller list, or transfer
the truth equivalence for arbitrary quantified formulas.
-/

theorem first_test_truth_in_earlier_list
    {T : Set (NameTree P)} {A : P → Prop}
    {J : Nat → NameTree P} {t : NameTree P}
    (sub : Set.range J ⊆ T) (good : UniformTruth T A)
    (ht : t ∈ Set.range J) (n m : Nat) :
    FormulaTruth (Set.range J) A (firstTest n) (searchEnv J t m) := by
  have free := first_test_without_quantifiers n
  have on : OnDomain T (searchEnv J t m) := fun j => sub (search_on ht m j)
  unfold FormulaTruth
  calc
    (∃ p, A p ∧ forcesFormula (Set.range J) (firstTest n) (searchEnv J t m) p) ↔
        (∃ p, A p ∧ forcesFormula T (firstTest n) (searchEnv J t m) p) :=
      exists_congr fun p => and_congr_right fun _ =>
        forces_without_quantifiers (Set.range J) T free _ p
    _ ↔ TrueAt T A (firstTest n) (searchEnv J t m) := good _ _ on
    _ ↔ TrueAt (Set.range J) A (firstTest n) (searchEnv J t m) :=
      Iff.of_eq (eval_without_quantifiers free _ _ _)

/-!
### 16.96  Exercise. Read the search over an earlier list

**Problem.** Suppose J contains the source name and belongs
to a larger roster with uniform truth. Every block in the
value of the source has a name in J. Show that the search
tree built from J has exactly the range of first hits
relative to J.

**Difficulty.** ★★★★★

**Conceptual hint.** Read the test for the list that actually
formed the tree. Quantifier-free truth can be borrowed from
the larger roster.

**Strategy.** In the reverse direction, name the given block
using the stated coverage hypothesis; then use uniform truth
to find a selected condition for its particular first hit.

**Solution.** Membership in the search value supplies a slot,
an accepted condition, and the value of the chosen entry.
Section 16.95 reads the forced test and Section 10.98 identifies
the block and confirms the first hit. Conversely, name the
block in the proposed first-hit relation using coverage.
Section 10.98 assembles the test from block membership and
the first-hit certificate. Section 16.95 then supplies an
accepted condition forcing the test. This slot represents
the desired element.
-/

theorem earlier_search_value {T : Set (NameTree P)} {A : P → Prop}
    {J : Nat → NameTree P} {t : NameTree P}
    (sub : Set.range J ⊆ T) (good : UniformTruth T A)
    (ht : t ∈ Set.range J)
    (blocks : ∀ b ∈ value A t, ∃ m, value A (J m) = b) :
    FirstRange (value A ∘ J) (value A t) (value A (selectTree J t)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨d, active, same⟩ := (value_mem A _ z).mp hz
    change SearchSlot J t at d
    obtain ⟨m, n, p, test⟩ := d
    have read := (first_test_truth_in_earlier_list sub good ht n m).mp ⟨p, active, test⟩
    obtain ⟨mem, first⟩ := (first_test_read J t A n m).mp read
    exact ⟨_, mem, n, first, same⟩
  · rintro ⟨b, hb, n, first, e⟩
    obtain ⟨m, rfl⟩ := blocks b hb
    have read := (first_test_read J t A n m).mpr ⟨hb, first⟩
    obtain ⟨p, active, test⟩ := (first_test_truth_in_earlier_list sub good ht n m).mpr read
    exact (value_mem A _ z).mpr ⟨⟨m, n, p, test⟩, active, e⟩

/-!
### 16.97  Where the earlier search tree is stored

**Theorem.** For each source name in the output-and-reflection
roster, find an earlier closed range S and a search list J
such that S contains the input and lies in the range of J.
Every entry of J and its search tree for the input belongs
to the final roster.

**Proof.** Start one outer round after a round containing the
input. This is an inner reflected roster and is closed under
children, so use its range for S. During the next outer
transition, keep every entry of S as an output seed. The
inner ambient requests also retain every seed; call the
resulting list J. The local enlargement at the first inner
successor retains J and adds its search tree by Section 16.60.
This whole inner successor belongs to the outer successor
and hence to the final roster. The search tree therefore uses
a list independent of the final enumeration.
-/

theorem output_reflected_search_witness [Encodable P] (p : P)
    (L : Nat → PresentedName P) {t : NameTree P}
    (ht : t ∈ Set.range (outputReflectedRoster L)) :
    ∃ (S : Set (NameTree P)) (J : Nat → NameTree P),
      ClosedNames S ∧ t ∈ S ∧ S ⊆ Set.range J ∧
        Set.range J ⊆ Set.range (outputReflectedRoster L) ∧
        selectTree J t ∈ Set.range (outputReflectedRoster L) := by
  obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp ht
  let S := outputRoundRange L (k + 1)
  let R := outputReflectedRound L (k + 1)
  let seed := outputRosterSeeds R
  let requests := ambientRosterSeeds seed
  let J := fun j => (requests j).val
  have closed : ClosedNames S :=
    (reflected_roster_locally_closed p (outputRosterSeeds (outputReflectedRound L k))).1
  have input : t ∈ S := output_round_mono L (Nat.le_succ k) hk
  have intoJ : S ⊆ Set.range J := by
    rintro u ⟨j, rfl⟩
    let a : OutputRosterRequest := .inl j
    let b : AmbientRosterRequest P := .inl (Encodable.encode a)
    exact ⟨Encodable.encode b, by
      simp only [J, requests, b, ambientRosterSeeds, Encodable.encodek,
        ambientRosterOutput, seed, a, outputRosterSeeds, outputRosterEntry, R]⟩
  have lift : Set.range (localRoster (initialRosterSeeds requests)) ⊆
      Set.range (outputReflectedRoster L) := by
    intro u hu
    have retained : u ∈ Set.range (reflectedRoster seed) :=
      (mem_reflected_roster seed).mpr ⟨1, hu⟩
    exact (mem_output_reflected_roster L).mpr ⟨(k + 1) + 1, retained⟩
  obtain ⟨retain, _, _, _, _, search, _, _⟩ := initial_roster_extension p requests
  exact ⟨S, J, closed, input, intoJ,
    fun u hu => lift (retain hu), lift (search t (intoJ input))⟩

/-!
### 16.98  Choice in the value domain of the same roster

**Theorem.** The roster containing the ambient outputs
satisfies the disjoint-block form of Choice in every
filter with uniform truth for its range.

**Proof.** Present the input family by a source name t.
Use Section 16.97 to choose the earlier closed range S and
the corresponding search list J. Every block of the family
and every member of each block already has a name in S,
by transitivity of its value domain. Hence J names all the
blocks and covers every inhabited block. The search value
is the range of its first hits by Section 16.96. For separate
blocks, Section 10.95 turns this range into a transversal.
Section 16.97 shows the search tree is in the final roster,
so its value belongs to the required value domain.
-/

theorem output_reflected_choice [Encodable P] (p : P) (L : Nat → PresentedName P)
    {A : P → Prop} (good : UniformTruth (Set.range (outputReflectedRoster L)) A) :
    BlockChoice (valueDomain A (Set.range (outputReflectedRoster L))) := by
  rintro _ ⟨t, ht, rfl⟩ inhab disjoint
  obtain ⟨S, J, closed, input, intoJ, sub, built⟩ := output_reflected_search_witness p L ht
  have tr := domain_transitive closed A
  have atS : value A t ∈ valueDomain A S := ⟨t, input, rfl⟩
  have blocks : ∀ b ∈ value A t, ∃ m, value A (J m) = b := by
    intro b hb
    obtain ⟨s, hs, e⟩ := tr _ atS b hb
    obtain ⟨j, eq⟩ := intoJ hs
    exact ⟨j, (congrArg (value A) eq).trans e⟩
  have cover : ∀ b ∈ value A t, ∃ j, (value A ∘ J) j ∈ b := by
    intro b hb
    obtain ⟨x, hx⟩ := inhab b hb
    obtain ⟨s, hs, e⟩ := tr _ (tr _ atS b hb) x hx
    obtain ⟨j, eq⟩ := intoJ hs
    have value_eq := (congrArg (value A) eq).trans e
    refine ⟨j, ?_⟩
    change value A (J j) ∈ b
    rw [value_eq]
    exact hx
  exact ⟨_, ⟨_, built, rfl⟩,
    first_range_transversal cover disjoint (earlier_search_value sub good (intoJ input) blocks)⟩

/-!
### 16.99  Force the choice sentence over the same list

**Corollary.** For every admitted assignment and condition,
the roster forces the disjoint-block choice sentence
of Section 10.108.

**Proof.** Supply the filters for the final enumeration
using its child closure. For any supplied filter through
the condition, Section 16.98 establishes the required
property of the value domain. This domain is transitive
by child closure, so the syntactic choice sentence reads
as that property. The uniform truth criterion then
gives forcing of the sentence.

Together with Section 16.93 this places Separation,
Replacement, and the disjoint-block choice sentence on
the same countable roster. Exact search closure for the
final enumeration is not required by this argument.
-/

theorem output_reflected_forces_choice [Encodable P] (p : P)
    (L : Nat → PresentedName P) {v : Nat → NameTree P}
    (hv : OnDomain (Set.range (outputReflectedRoster L)) v) :
    forcesFormula (Set.range (outputReflectedRoster L)) choiceF v p := by
  have closed := output_reflected_children p L
  have supply := uniform_supply (outputReflectedRoster L) 0 closed
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ good _
  exact (choice_read (domain_transitive closed B) _).mpr (output_reflected_choice p L good)

/-!
### 16.100  Keep the local operations in the combined roster

**Lemma.** The roster containing the ambient outputs and
the earlier searches is closed under guarded pairs and
unions, and it contains each indexed ordinal collector.

**Proof.** Two admitted inputs occur together in the
larger of their two stages. Its successor is an inner
reflected roster. Use its pair closure on the retained
inputs. For a union, use the successor of a stage containing
the input. The first successor already supplies each
ordinal collector, independently of any input stage.
The outer enumeration retains each of these trees.
-/

theorem output_reflected_local_names [Encodable P] (p : P)
    (L : Nat → PresentedName P) :
    let T := Set.range (outputReflectedRoster L)
    PairClosed T ∧ (∀ t ∈ T, unionTree t ∈ T) ∧ (∀ b, indexedCollector b ∈ T) := by
  have next k : PairClosed (outputRoundRange L (k + 1)) ∧
      (∀ t ∈ outputRoundRange L (k + 1), unionTree t ∈ outputRoundRange L (k + 1)) ∧
      (∀ b, indexedCollector b ∈ outputRoundRange L (k + 1)) :=
    (reflected_roster_locally_closed p (outputRosterSeeds (outputReflectedRound L k))).2
  refine ⟨?_, ?_, ?_⟩
  · intro b s hs t ht
    obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp hs
    obtain ⟨m, hm⟩ := (mem_output_reflected_roster L).mp ht
    let n := max k m
    have sn := output_round_mono L (le_trans (le_max_left k m) (Nat.le_succ n)) hk
    have tn := output_round_mono L (le_trans (le_max_right k m) (Nat.le_succ n)) hm
    exact (mem_output_reflected_roster L).mpr ⟨n + 1, (next n).1 b s sn t tn⟩
  · intro t ht
    obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp ht
    exact (mem_output_reflected_roster L).mpr
      ⟨k + 1, (next k).2.1 t (output_round_mono L (Nat.le_succ k) hk)⟩
  · intro b
    exact (mem_output_reflected_roster L).mpr ⟨1, (next 0).2.2 b⟩

/-!
### 16.101  Pairing, Union, and Infinity at the same condition

**Theorem.** Every condition forces the three local
sentences on this roster for every admitted assignment.
Pairing and Union use the accepted labels and tree
closures already checked in Chapter 10. For Infinity,
fix one of the prepared filters through the condition.
It contains a label b, so the roster's indexed collector
for b evaluates to the inductive set of Section 10.53.
Use the reading of Infinity in the transitive value
domain and apply the uniform truth criterion.
-/

theorem output_reflected_forces_local [Encodable P] (p : P)
    (L : Nat → PresentedName P) {v : Nat → NameTree P}
    (hv : OnDomain (Set.range (outputReflectedRoster L)) v) :
    let T := Set.range (outputReflectedRoster L)
    forcesFormula T pairingF v p ∧ forcesFormula T unionF v p ∧ forcesFormula T infinityF v p := by
  let T := Set.range (outputReflectedRoster L)
  have closed : ClosedNames T := output_reflected_children p L
  have supply : UniformSupply T := uniform_supply (outputReflectedRoster L) 0 closed
  obtain ⟨pairs, unions, collectors⟩ := output_reflected_local_names p L
  refine ⟨forced_pairing pairs supply hv p, forced_union closed unions supply hv p, ?_⟩
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen _ _
  obtain ⟨b, hb⟩ := gen.1.1
  apply (infinity_iff (domain_transitive closed B) _).mpr
  refine ⟨_, ⟨indexedCollector b, collectors b, rfl⟩, ?_⟩
  rw [indexedCollector_value hb]
  exact collectOrd_inductive hb

/-!
### 16.102  Collect the forced fragment

**Definition.** Form one theory from the core sentences,
Pairing, Union, Infinity, the disjoint-block choice sentence
and the Separation and Replacement schemes of Section
16.25. Leave the power set sentence as a separate task.

**Theorem.** Every member of that theory is forced by
every condition on the combined roster. For the finite
part, the core follows from child closure and uniform
supply. Use Section 16.101 for the three local sentences
and Section 16.99 for Choice. For a scheme instance,
identify its formula using its index and body and apply
the corresponding branch of Section 16.93. All of these
applications use the same domain and condition.
-/

def RosterFixedPart : Set Formula :=
  {f | f ∈ CoreTheory ∨ f = pairingF ∨ f = unionF ∨ f = infinityF ∨ f = choiceF}

theorem output_reflected_forces_theory [Encodable P] (p : P)
    (L : Nat → PresentedName P) :
    ForcesTheory (Set.range (outputReflectedRoster L)) p (RosterFixedPart ∪ SchemaPart) := by
  let T := Set.range (outputReflectedRoster L)
  have closed : ClosedNames T := output_reflected_children p L
  have supply : UniformSupply T := uniform_supply (outputReflectedRoster L) 0 closed
  apply (theory_union RosterFixedPart SchemaPart p).mpr
  constructor
  · rintro f (core | rfl | rfl | rfl | rfl) v hv
    · exact core_forced closed supply p f core v hv
    · exact (output_reflected_forces_local p L hv).1
    · exact (output_reflected_forces_local p L hv).2.1
    · exact (output_reflected_forces_local p L hv).2.2
    · exact output_reflected_forces_choice p L hv
  · rintro g (⟨i, f, rfl⟩ | ⟨f, rfl⟩) v hv
    · exact (output_reflected_forces_schemes p L v hv i f f).1
    · exact (output_reflected_forces_schemes p L v hv 0 f f).2

/-!
### 16.103  Exercise. Read the fragment in one domain

**Problem.** For any seed list and condition, give a
transitive reading of the whole fragment of Section 16.102.
Use it to derive consistency for the sound calculus of
Section 16.8.

**Difficulty.** ★★★★

**Conceptual hint.** Use one filter through the given
condition. Its truth for the roster is uniform in the
formula and assignment.

**Strategy.** Use the first index to show that the name
range is nonempty. Apply Section 16.11 to the joint forcing
statement before invoking soundness.

**Solution.** Uniform supply gives a filter through the
condition. The range of names is nonempty because it is a
list with an entry at zero. Child closure makes the value
domain transitive, and the joint forcing result plus
uniform truth makes it a reading of the fragment.
By Section 16.3 there is no derivation of the contradiction
from a theory with such a reading in a sound calculus.
This application realizes the stated fragment and
leaves the power set sentence outside the fragment.
-/

theorem output_reflected_reading [Encodable P] (p : P) (L : Nat → PresentedName P) :
    ∃ M : Domain, TransitiveDomain M ∧ Realizes M (RosterFixedPart ∪ SchemaPart) := by
  let T := Set.range (outputReflectedRoster L)
  have ne : T.Nonempty := ⟨outputReflectedRoster L 0, 0, rfl⟩
  have closed : ClosedNames T := output_reflected_children p L
  obtain ⟨B, _, truth, hp⟩ := uniform_supply (outputReflectedRoster L) 0 closed p
  exact ⟨_, domain_transitive closed B,
    realized_at ne (output_reflected_forces_theory p L) truth hp⟩

theorem output_reflected_consistency [Encodable P] (p : P) (L : Nat → PresentedName P) :
    ConsistentFor ReadingProof (RosterFixedPart ∪ SchemaPart) := by
  obtain ⟨M, _, reading⟩ := output_reflected_reading p L
  exact model_consistent reading_sound ⟨M, reading⟩

/-!
### 16.104  What an earlier power name actually enumerates

Let T be closed under children and satisfy uniform truth for
a filter A. Fix an input name t in T and an earlier list J
whose entries belong to T. The power name built from J has
one slot per entry of J. The trim test at that slot is just
a membership atom. Section 16.65 identifies the trim over
the range of J with the trim over T, using the same two names.

**Lemma.** A trim still evaluates to the intersection of the
two values. When the common outer label is accepted, the
elements of the power name's value are exactly those
intersections. In one direction read an accepted slot.
In the other use the slot for the specified index.
-/

theorem earlier_trim_value {I : Type} {T : Set (NameTree P)} {A : P → Prop}
    (J : I → NameTree P) (sub : Set.range J ⊆ T)
    (ha : ForcingFilter A) (good : UniformTruth T A) (closed : ClosedNames T)
    {t : NameTree P} (ht : t ∈ T) (j : I) :
    value A (trimTree (Set.range J) t (J j)) = value A t ∩ value A (J j) := by
  unfold trimTree
  rw [← cut_without_quantifiers T (Set.range J) t 0 (f := .member 0 1)
    True.intro (fun _ => J j)]
  exact trim_value ha good closed ht (sub ⟨j, rfl⟩)

theorem earlier_power_membership {I : Type} {T : Set (NameTree P)} {A : P → Prop}
    (J : I → NameTree P) (sub : Set.range J ⊆ T)
    (ha : ForcingFilter A) (good : UniformTruth T A) (closed : ClosedNames T)
    {t : NameTree P} (ht : t ∈ T) {b : P} (hb : A b) (z : ZFSet.{0}) :
    z ∈ value A (powerTree J b t) ↔ ∃ j, value A t ∩ value A (J j) = z := by
  constructor
  · intro hz
    obtain ⟨j, _, e⟩ := (value_mem A _ z).mp hz
    change I at j
    change value A (trimTree (Set.range J) t (J j)) = z at e
    exact ⟨j, (earlier_trim_value J sub ha good closed ht j).symm.trans e⟩
  · rintro ⟨j, e⟩
    exact (value_mem A _ z).mpr ⟨j, hb, (earlier_trim_value J sub ha good closed ht j).trans e⟩

/-!
### 16.105  An exact coverage criterion for the earlier power name

**Theorem.** Under the hypotheses of Section 16.104, the
earlier power value has exactly the internal subsets of
the input among the admitted objects if and only if every
admitted subset is one of the recorded intersections.

**Proof.** Transitivity identifies the internal containment
test with ordinary inclusion for each admitted candidate.
If the internal powers test holds, an admitted subset
belongs to the power value, and Section 16.104 produces its
index. Conversely every element of the power value is an
intersection with the input and hence is a subset. The
given index for an admitted subset supplies membership in
the power value. Admission of the power name itself would
be an additional requirement for an internal witness.
-/

theorem earlier_power_criterion {I : Type} {T : Set (NameTree P)} {A : P → Prop}
    (J : I → NameTree P) (sub : Set.range J ⊆ T)
    (ha : ForcingFilter A) (good : UniformTruth T A) (closed : ClosedNames T)
    {t : NameTree P} (ht : t ∈ T) {b : P} (hb : A b) :
    (∀ z ∈ valueDomain A T, z ∈ value A (powerTree J b t) ↔
      containedIn (valueDomain A T) z (value A t)) ↔
    (∀ z ∈ valueDomain A T, z ⊆ value A t →
      ∃ j, value A t ∩ value A (J j) = z) := by
  have tr := domain_transitive closed A
  constructor
  · intro reading z hz zs
    have test := (contained_iff tr hz).mpr zs
    exact (earlier_power_membership J sub ha good closed ht hb z).mp ((reading z hz).mpr test)
  · intro cover z hz
    rw [contained_iff tr hz, earlier_power_membership J sub ha good closed ht hb z]
    constructor
    · rintro ⟨j, e⟩
      rw [← e]
      exact ZFSet.subset_def.mpr fun _ h => (ZFSet.mem_inter.mp h).1
    · exact cover z hz

/-!
### 16.106  Exercise. Naming the elements can miss a subset

**Problem.** Let S be the value domain consisting of the
three finite ordinals 0, 1 and 2. Add the singleton of 1
to obtain a larger domain. Check transitivity of both
domains. Show that this new subset of 2 is not the
intersection of 2 with any member of S.

**Difficulty.** ★★★★

**Conceptual hint.** The obstruction concerns a subset of
the input, although every element of the input is already
present in the smaller domain.

**Strategy.** An intersection containing 1 must use an
ordinal above 1. It will then contain 0 as well.

**Solution.** Membership in a finite ordinal gives a
smaller ordinal, so S is transitive. The only member
of the added singleton is 1, which lies in S, so the
enlargement is transitive too. The new singleton is a
subset of 2. If intersecting 2 with an old ordinal gave
that singleton, membership of 1 would put that ordinal
strictly above 1. Then 0 belongs to both sides of the
intersection. The singleton has only member 1, which
would identify 0 with 1. Thus the earlier intersection
criterion can fail under transitive enlargement.
-/

theorem finite_ordinal_trim_gap :
    let S : Domain := {y | ∃ n < 3, finiteOrd n = y}
    let v : ZFSet.{0} := {finiteOrd 1}
    let T := insert v S
    TransitiveDomain S ∧ TransitiveDomain T ∧ finiteOrd 2 ∈ S ∧
      v ∈ T ∧ v ⊆ finiteOrd 2 ∧ ∀ y ∈ S, finiteOrd 2 ∩ y ≠ v := by
  dsimp only
  let S : Domain := {y | ∃ n < 3, finiteOrd n = y}
  have tr : TransitiveDomain S := by
    rintro _ ⟨n, hn, rfl⟩ y hy
    obtain ⟨k, hk, e⟩ := (finiteOrd_mem y n).mp hy
    exact ⟨k, lt_trans hk hn, e⟩
  have one : finiteOrd 1 ∈ finiteOrd 2 := (finiteOrd_order 1 2).mpr (by decide)
  refine ⟨tr, ?_, ⟨2, by decide, rfl⟩, Set.mem_insert_iff.mpr (Or.inl rfl), ?_, ?_⟩
  · intro x hx y hy
    rcases Set.mem_insert_iff.mp hx with e | old
    · rw [e] at hy
      change y ∈ ({finiteOrd 1} : ZFSet.{0}) at hy
      exact Set.mem_insert_of_mem _ ⟨1, by decide, (ZFSet.mem_singleton.mp hy).symm⟩
    · exact Set.mem_insert_of_mem _ (tr x old y hy)
  · apply ZFSet.subset_def.mpr
    intro z hz
    change z ∈ ({finiteOrd 1} : ZFSet.{0}) at hz
    rw [ZFSet.mem_singleton.mp hz]
    exact one
  · rintro _ ⟨n, _, rfl⟩ eq
    have last : finiteOrd 1 ∈ finiteOrd 2 ∩ finiteOrd n := by
      rw [eq]
      exact ZFSet.mem_singleton.mpr rfl
    have hn := (finiteOrd_order 1 n).mp (ZFSet.mem_inter.mp last).2
    have first : finiteOrd 0 ∈ finiteOrd 2 ∩ finiteOrd n :=
      ZFSet.mem_inter.mpr ⟨(finiteOrd_order 0 2).mpr (by decide),
        (finiteOrd_order 0 n).mpr (lt_trans (by decide : 0 < 1) hn)⟩
    rw [eq] at first
    exact (by decide : (0 : Nat) ≠ 1) (finiteOrd_injective (ZFSet.mem_singleton.mp first))

/-!
### 16.107  Build finite sets by insertion

Choose an accepted label b. Pair a name with itself at b
to make a singleton, pair that name with the old set,
and flatten the result. Call this the insertion name.

**Lemma.** Its value inserts one object into the other.
Pair evaluation gives a pair consisting of the singleton
and the old set. Membership in their union is membership
in the singleton or in the old set. This is precisely
the insertion membership test.

Consequently any roster closed under guarded pairs and
unions has a value domain closed under insertion for a
filter. Apply those closure clauses to the three tree
operations, then use an accepted label for evaluation.
-/

def insertionName (b : P) (t s : NameTree P) : NameTree P :=
  unionTree (pairTree b (pairTree b t t) s)

theorem insertion_name_value {A : P → Prop} (ha : ForcingFilter A)
    {b : P} (hb : A b) (t s : NameTree P) :
    value A (insertionName b t s) = insert (value A t) (value A s) := by
  rw [insertionName, union_value ha, pair_value hb, pair_value hb, ZFSet.pair_eq_singleton]
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sUnion, ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases ZFSet.mem_pair.mp hw with rfl | rfl
    · exact Or.inl (ZFSet.mem_singleton.mp hz)
    · exact Or.inr hz
  · rintro (rfl | hz)
    · exact ⟨{value A t}, ZFSet.mem_pair.mpr (Or.inl rfl), ZFSet.mem_singleton.mpr rfl⟩
    · exact ⟨value A s, ZFSet.mem_pair.mpr (Or.inr rfl), hz⟩

theorem domain_insertion {T : Set (NameTree P)} {A : P → Prop}
    (ha : ForcingFilter A) (pairs : PairClosed T)
    (unions : ∀ t ∈ T, unionTree t ∈ T) :
    ∀ x ∈ valueDomain A T, ∀ y ∈ valueDomain A T, insert x y ∈ valueDomain A T := by
  obtain ⟨b, hb⟩ := ha.1
  rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
  exact ⟨insertionName b t s, unions _ (pairs b _ (pairs b t ht t ht) s hs),
    insertion_name_value ha hb t s⟩

/-!
### 16.108  Admit every finite collection of admitted elements

**Lemma.** If a domain contains the empty set and is closed
under insertion, any finite set all of whose elements are
in the domain belongs to it.

**Proof.** Enumerate the finite collection by a finset and
induct on that finset, proving the claim for any set with
exactly those members. An empty list of members identifies
the set with the empty set. In the insertion step,
separate from the input the members belonging to the
smaller finset. Each such element lies in the domain
by the original hypothesis. Induction admits this
smaller set. Put back the new element using closure
under insertion. Extensionality identifies the result
with the input.
-/

theorem finite_collection_admitted (M : Domain) (empty : (∅ : ZFSet.{0}) ∈ M)
    (insertClosed : ∀ a ∈ M, ∀ b ∈ M, insert a b ∈ M)
    (x : ZFSet.{0}) (small : x.toSet.Finite) (members : ∀ y ∈ x, y ∈ M) : x ∈ M := by
  classical
  have collect (s : Finset ZFSet.{0}) :
      ∀ z : ZFSet.{0}, (∀ a, a ∈ z ↔ a ∈ s) → (∀ a ∈ z, a ∈ M) → z ∈ M := by
    induction s using Finset.induction_on with
    | empty =>
      intro z read _
      have e : z = ∅ := by
        apply ZFSet.ext
        intro a
        have missing : a ∉ (∅ : Finset ZFSet.{0}) := by simp
        exact ⟨fun h => (missing ((read a).mp h)).elim,
          fun h => (ZFSet.notMem_empty a h).elim⟩
      rw [e]
      exact empty
    | @insert b s _ ih =>
      intro z read within
      let smaller := ZFSet.sep (fun a => a ∈ s) z
      have reads : ∀ a, a ∈ smaller ↔ a ∈ s := by
        intro a
        change a ∈ ZFSet.sep (fun a => a ∈ s) z ↔ a ∈ s
        rw [ZFSet.mem_sep]
        exact ⟨And.right, fun h => ⟨(read a).mpr (Finset.mem_insert.mpr (Or.inr h)), h⟩⟩
      have admitted := ih smaller reads fun a h =>
        within a ((read a).mpr (Finset.mem_insert.mpr (Or.inr ((reads a).mp h))))
      have inserted := within b ((read b).mpr (Finset.mem_insert.mpr (Or.inl rfl)))
      have eq : insert b smaller = z := by
        apply ZFSet.ext
        intro a
        rw [ZFSet.mem_insert_iff, reads, read, Finset.mem_insert]
      exact eq ▸ insertClosed b inserted smaller admitted
  exact collect small.toFinset x (fun y => (Set.Finite.mem_toFinset small).symm) members

/-!
### 16.109  The ambient powerset of a finite input is finite

**Lemma.** If the elements of x form a finite type, so
do the elements of its ambient powerset. Map a subset
y of x to the predicate selecting precisely its
members. This is a subset of the finite set of members
of x. The powerset equivalence identifies those
subsets with the finite type of predicates on that
finite type. Extensionality makes the map injective,
so its source is finite as well.
-/

theorem finite_ambient_powerset (x : ZFSet.{0}) (small : x.toSet.Finite) :
    (ZFSet.powerset x).toSet.Finite := by
  let S := x.toSet
  have : Finite S := Set.Finite.to_subtype small
  have : Finite {t : Set ZFSet.{0} // t ⊆ S} :=
    Finite.of_equiv (Set S) (Equiv.Set.powerset S).symm
  let encode : (ZFSet.powerset x).toSet → {t : Set ZFSet.{0} // t ⊆ S} :=
    fun y => ⟨y.val.toSet, ZFSet.subset_def.mp (ZFSet.mem_powerset.mp y.property)⟩
  have injective : Function.Injective encode := by
    intro a b e
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    change z ∈ a.val.toSet ↔ z ∈ b.val.toSet
    exact Iff.of_eq (congrArg (fun t : Set ZFSet.{0} => z ∈ t) (congrArg Subtype.val e))
  have : Finite (ZFSet.powerset x).toSet := Finite.of_injective encode injective
  exact Set.toFinite _

/-!
### 16.110  A full power witness for each finite admitted input

**Theorem.** In the combined roster, the ambient powerset
of every finite admitted value is itself admitted, and it
satisfies the internal power test for that value.

**Proof.** Its value domain is transitive. Thus it has
the empty set, and every element of the finite input lies
in it. Section 16.100 gives pairs and unions, so insertion
is available by Section 16.107. Any subset of the input is
finite and has admitted elements. By Section 16.108 every
such subset belongs to the domain. Section 16.109 counts
the collection of subsets as finite; apply Section 16.108 a
second time, now to that collection. Its membership test is
ordinary inclusion. For admitted candidates, transitivity
identifies this with internal containment.

This verifies the power test at each finite input. The
argument uses finiteness twice, and does not provide
a witness at the infinite object from Section 16.101.
-/

theorem output_reflected_finite_power [Encodable P] (p : P)
    (L : Nat → PresentedName P) {A : P → Prop} (ha : ForcingFilter A)
    (x : ZFSet.{0}) (hx : x ∈ valueDomain A (Set.range (outputReflectedRoster L)))
    (small : x.toSet.Finite) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    ZFSet.powerset x ∈ M ∧ ∀ z ∈ M, z ∈ ZFSet.powerset x ↔ containedIn M z x := by
  let M := valueDomain A (Set.range (outputReflectedRoster L))
  have tr : TransitiveDomain M := domain_transitive (output_reflected_children p L) A
  obtain ⟨pairs, unions, _⟩ := output_reflected_local_names p L
  have insertClosed : ∀ a ∈ M, ∀ b ∈ M, insert a b ∈ M := domain_insertion ha pairs unions
  have collect := finite_collection_admitted M (empty_in_transitive tr hx) insertClosed
  refine ⟨collect _ (finite_ambient_powerset x small) ?_, ?_⟩
  · intro z hz
    have sub := ZFSet.subset_def.mp (ZFSet.mem_powerset.mp hz)
    exact collect z (small.subset sub) fun a ha' => tr x hx a (sub ha')
  · intro z hz
    exact ZFSet.mem_powerset.trans (contained_iff tr hz).symm

end MathBooks.Forcing

/-!
## Study guide and indexes

### A. Which forcing theorem fits the problem?

**A fixed name and a fixed filter.** First identify the names whose values appear in the assertion. Track their children as well. In Section 8.24 compare the equality tests with the escape sets for matching a membership edge. Use Section 8.31 when the desired statement is the truth equivalence for atomic comparisons in that filter.

**One formula.** Trace the formula from its outer operation to its atomic tests. Section 9.9 specifies the extra preparation at a denial or a binder. Read Section 9.14 in both directions. In one direction the input contains an accepted condition. In the other, finding that condition is the task. Section 9.19 is the place to check the indexing hypothesis for existence.

**A fixed condition.** When the condition is prescribed before the filter, turn to Section 9.22. Compare its use of a supply of filters with the use of one filter in Section 9.14. For a test uniform in formulas and assignments use Section 9.37 and Section 9.38. The conversion of infinitely many registers to finite data occupies Section 9.28 through Section 9.35.

**A whole theory.** Follow the change in quantifiers in Section 16.10 and Section 16.11. The source of a ranging assignment is a sequence of values. The proof needs representatives of all entries before applying the forcing hypothesis. The direction back to forcing occurs in Section 16.12.

**A disputed implication.** Use Section 8.42 to locate the test missed by the filter at zero. Use Section 9.46 to test a proposed inference from a disjunction to one forced side. For the corresponding Boolean calculation compare Section 15.19 and Section 15.21. When the problem involves a whole family of alternatives, examine the additional catalogue entries in Section 15.25.

**Proof check.** At the end of the argument label each of the names, conditions, assignments and filters as fixed or selected. Compare that list with the order of the arguments of the Lean declaration. In particular distinguish a name selected after a challenge in Section 15.22 from a reading selected for an entire theory in Section 16.26.

### B. Tracking the hypotheses in a model argument

**The domain.** Begin with Section 6.22 to identify the quotient set denoted by one tree. Section 9.4 assembles a domain from the values of a specified collection. Check the transitivity argument of Section 10.1 before interpreting formulas about all members of an object. Section 16.1 treats nonemptiness separately.

**Closure by operations.** For the fixed sentences, compare the inputs in Section 16.24 with the individual constructions. The pair uses two names and a label. The union construction uses two successive edges. To examine which filter laws enter the union calculation, work through Section 10.23a and Section 10.23f. For power sets, keep the index family visible throughout Section 10.43.

**Witnesses and parameters.** The object being cut is supplied to separation. Lookup of a parameter must survive every change of bound index. Use Section 10.29 for representatives and Section 10.35 for the fresh indices. For replacement, follow the proof of uniqueness separately from the step constructing a name. The resulting formula is used in Section 10.88.

**Enumeration.** In Section 10.58 compare an available guard for the ordinal collection with a prescribed greatest guard. For the choice argument follow the earlier failures in Section 10.97 and the first hit in Section 10.100 before returning to the final assumption in Section 10.109. Record which enumeration is being used when naming a transversal.

**Application.** Compare Section 16.18 with Section 16.26. The first uses a closed collection of two names. The second asks for simultaneous closure under several specified operations. Section 16.22 detects the change of assumptions by testing the pairing sentence. Refer to Section 16.27 for the additional step needed to get a relative consistency implication from the second construction.

**Scope.** The external enumeration in these arguments is part of the mathematical data. A derivation for the calculus in Section 16.7 is a different kind of object. Inspect Section 16.23 for the limited class of contexts in which the book constructs a reading from the absence of a contradiction proof.

### C. Reading routes and source notes

**A first pass through forcing.** Work through the prefix calculations in Section 1.4 and Section 1.7. Construct the branch in Section 2.6. Then read Section 3.10, Section 5.2 and Section 5.6. These proofs establish the order conventions used in all later routes.

**A seminar on new reals.** Start with the diagonal argument in Section 2.8 and the external catalogue in Section 4.13. Compare the two name calculations in Section 7.14 and Section 11.23. Follow the avoidance argument in Section 11.26. Finish with the difference between selecting digits and selecting a condition that settles them in Section 13.13 and Section 13.14.

**An order-theory route.** Compare maximality in Section 12.2 with thinning in Section 12.10. Proceed to the splitting argument in Section 13.21, the diagonal test in Section 14.15 and the separation criterion in Section 15.16. Use Section 15.17 to check the limit of order reflection.

**A formalization route.** Study the two levels of name interpretation in Section 6.5 and Section 6.22. Follow the paired recursion in Section 8.3, the update lemma of Section 9.2, the formula decoder in Section 9.34 and the soundness induction in Section 16.8. Compare which induction hypotheses change the assignment and which change the context.

**Background reading.** Asaf Karagila’s Lecture Notes on Forcing and Symmetric Extensions give a set-theoretic treatment of names and generic extensions in sections 2.1 and 2.2, with Cohen forcing in section 3.1. Compare the model assumptions there with the explicit domains and tests in this volume.

**Lean sources.** Use the pinned Mathlib revision. For dual order and generic filters, compare Mathlib.Order.Ideal with Section 3.10. For names, consult Mathlib.Data.W.Basic and Mathlib.SetTheory.ZFC.PSet before Mathlib.SetTheory.ZFC.Basic. For antichain extension, compare Mathlib.Order.Zorn with Section 12.9. The final reference page gives links to the main background texts.

### D. Subject index, A to C

**Acceptance and weakening.** Section 3.10, Section 5.3, Section 14.4.

**Active guards.** Section 6.24, Section 7.3, Section 8.14.

**Admissible assignments.** Section 9.4, Section 10.29, Section 16.10.

**Antichain, maximal.** Section 12.1, Section 12.2, Section 12.4.

**Antichain, size.** Section 12.7, Section 12.13, Section 13.21.

**Antichain, thinning.** Section 12.9, Section 12.10, Section 13.22.

**Assignments, agreement.** Section 9.25, Section 9.26, Section 9.27.

**Atomic forcing.** Section 8.5, Section 8.6, Section 8.31.

**Atoms and splitting.** Section 13.15, Section 13.16, Section 13.22, Section 16.28.

**Avoidance of a branch.** Section 2.7, Section 7.15, Section 11.24.

**Avoidance of an open set.** Section 15.5, Section 15.6, Section 15.9.

**Binding two filters.** Section 14.22, Section 14.23, Section 14.26.

**Boolean cells.** Section 9.46, Section 12.6, Section 14.29.

**Boolean values.** Section 15.20, Section 15.21, Section 15.26.

**Bound, common.** Section 13.1, Section 13.6, Section 13.20.

**Bounded interpretation.** Section 5.25, Section 5.26, Section 5.29.

**Branches, comparison.** Section 1.7, Section 2.8, Section 12.19, Section 16.33.

**Branches, recovery.** Section 3.3, Section 3.6, Section 11.21.

**Chain condition.** Section 12.13, Section 12.17, Section 13.21.

**Check names.** Section 7.3, Section 7.4, Section 12.23.

**Choice, disjoint families.** Section 10.102, Section 10.108, Section 10.109, Section 16.30.

**Closure under children.** Section 8.20, Section 8.40, Section 10.1.

**Cofinal families.** Section 3.8, Section 3.10, Section 12.30.

**Cohen forcing.** Section 11.1, Section 11.22, Section 11.26.

**Compatibility.** Section 1.7, Section 5.1, Section 15.15.

**Completeness, small fragment.** Section 16.23.

**Condition, Boolean image.** Section 15.13, Section 15.14.

**Conjunction.** Section 9.10, Section 15.7, Section 15.21.

**Consistency.** Section 16.3, Section 16.12, Section 16.27, Section 16.32.

**Counterexample, crossed pair.** Section 14.30.

**Countable closure.** Section 13.1, Section 13.6, Section 13.13.

**Counting values.** Section 12.23, Section 12.25, Section 12.28.

**Cylinders.** Section 1.7, Section 11.3, Section 14.6.

### E. Subject index, D to H

**Decisions.** Section 1.6, Section 9.8, Section 13.9.

**Decoding a real.** Section 7.14, Section 11.23, Section 13.12.

**Dense maps.** Section 5.9, Section 5.11, Section 12.17.

**Density, local.** Section 5.1, Section 5.2, Section 8.10.

**Density, open sets.** Section 13.3, Section 13.6, Section 15.1.

**Derivation trees.** Section 16.7, Section 16.8, Section 16.9.

**Avoidance certificates.** Section 16.37, Section 16.39, Section 16.45.

**Diagonal obstruction.** Section 2.8, Section 14.16, Section 14.17, Section 16.34.

**Directedness.** Section 3.1, Section 5.10, Section 14.23.

**Disjointness.** Section 10.105, Section 10.106.

**Disjunction.** Section 9.44, Section 9.46, Section 15.21.

**Displays and sets.** Section 6.5, Section 6.22.

**Distributivity.** Section 15.10.

**Dual order.** Section 3.8, Section 13.2, Section 13.8.

**Empty family.** Section 4.6, Section 15.12, Section 15.23.

**Empty set.** Section 6.3, Section 10.9, Section 16.14.

**Encodings.** Section 4.7, Section 7.11, Section 9.37.

**Entailment.** Section 16.2, Section 16.13, Section 16.20.

**Equality, forcing.** Section 8.6, Section 8.11, Section 8.36.

**Escape sets.** Section 5.2, Section 5.3, Section 14.24.

**Existential formulas.** Section 9.12, Section 9.13, Section 15.22.

**Extensionality.** Section 6.6, Section 10.6.

**Filters, principal.** Section 13.7, Section 13.8.

**Filters, projection.** Section 14.2, Section 14.3, Section 14.7.

**Finite ordinals.** Section 10.58, Section 13.10.

**Forcing theorem.** Section 9.14, Section 9.22, Section 9.38.

**Foundation.** Section 10.12, Section 16.14.

**Free variables.** Section 9.23, Section 9.25, Section 16.5.

**Gates.** Section 6.24, Section 8.16, Section 16.17.

**Generic name.** Section 7.7, Section 7.9.

**Genericity, relative.** Section 4.1, Section 5.24, Section 14.13.

**Guards, changing labels.** Section 6.15, Section 6.17, Section 14.20.

**Hits and sections.** Section 14.8, Section 14.25, Section 15.25.

**Hypothesis discharge.** Section 16.4, Section 16.7.

### F. Subject index, I to Z

**Implication.** Section 9.40, Section 9.42.

**Independence, limited base.** Section 16.21, Section 16.22.

**Infinity.** Section 10.57, Section 10.58.

**Intersection, dense open.** Section 13.6, Section 15.7.

**Iteration, variable availability.** Section 14.21, Section 14.28.

**Joins.** Section 15.8, Section 15.12, Section 15.19.

**Leaf.** Section 6.3, Section 10.110, Section 16.16.

**Live order.** Section 14.21, Section 14.25, Section 14.27.

**Maximality and size.** Section 12.5, Section 12.7.

**Meets.** Section 15.7, Section 15.11, Section 15.24.

**Membership, forcing.** Section 8.5, Section 8.10, Section 8.35.

**Name induction.** Section 6.10, Section 8.3, Section 14.19.

**Negation.** Section 9.11, Section 9.41, Section 15.21.

**Order reflection.** Section 5.9, Section 11.5, Section 15.16.

**Pairing.** Section 10.13, Section 16.22.

**Partial functions.** Section 11.1, Section 11.9, Section 11.15.

**Power set, relative.** Section 10.43, Section 16.24, Section 16.29.

**Predensity.** Section 5.6, Section 12.3, Section 12.11.

**Prefixes.** Section 1.3, Section 1.7, Section 3.3.

**Product order.** Section 14.1, Section 14.4, Section 14.13.

**Quantifiers.** Section 9.6, Section 15.22, Section 15.23.

**Rasiowa–Sikorski lemma.** Section 3.10, Section 5.4.

**Regular open sets.** Section 15.1, Section 15.3, Section 15.18.

**Replacement.** Section 10.88, Section 16.25.

**Separation, scheme.** Section 10.35, Section 16.25.

**Separative order.** Section 15.16, Section 15.17.

**Soundness.** Section 16.3, Section 16.8, Section 16.13.

**Thinning.** Section 12.10, Section 12.11.

**Truth, uniform.** Section 9.37, Section 9.38, Section 15.26, Section 16.28.

**Union, two gates.** Section 10.23a, Section 10.23f.

**Universal formula.** Section 9.43, Section 15.23.

**Witnesses, changing registers.** Section 9.2, Section 16.6.

**Zorn’s lemma.** Section 12.8, Section 12.9.

### G. Worked solutions, 1.8 to 10.23

Solution 1.8 · ★★★ · When do cylinders intersect?

Solution 1.9 · ★★ · Does failure force the opposite?

Solution 2.2 · ★★ · Two dense sets with empty intersection

Solution 2.8 · ★★★★ · Escaping an entire catalogue

Solution 2.10 · ★★★ · A generic filter for a given list

Solution 3.5 · ★★★ · A filter that stops

Solution 3.7 · ★★★★ · What counts as a generic branch?

Solution 4.5 · ★★★ · When does the converse hold?

Solution 4.9 · ★★★★ · The cost of an extra entry

Solution 4.12 · ★★★ · A collection with an outside list

Solution 5.5 · ★★★ · Outside is too large

Solution 5.8 · ★★ · The difference between the two tests

Solution 5.13 · ★★★ · Failure of the direct inverse image

Solution 5.16 · ★★★ · A dense image can miss the filter

Solution 5.23 · ★★ · How much exactness is enough?

Solution 5.28 · ★★★ · A missing starting point

Solution 6.8 · ★★ · Reconstruct the predicate

Solution 6.9 · ★★ · A disjunction with two edges

Solution 6.13 · ★★ · A hidden difference

Solution 6.20 · ★★★ · Can a member disappear?

Solution 6.28 · ★★★★ · Enlarging the filter

Solution 7.4 · ★★ · A missing guard

Solution 7.8 · ★★★ · Losing the identity of a condition

Solution 7.14 · ★★★ · A left inverse

Solution 7.15 · ★★★★ · Avoiding an arbitrary list of sets

Solution 8.4 · ★★★ · What must decrease?

Solution 8.8 · ★★ · Symmetry before reflexivity

Solution 8.10 · ★★★ · Is dense membership enough?

Solution 8.13 · ★★★ · When is a name forced empty?

Solution 8.15 · ★★★★ · Cancel two active gates

Solution 8.17 · ★★★★ · A filter that reads the wrong answer

Solution 8.22 · ★★★ · An obstruction to equality

Solution 8.26 · ★★★★ · Recover a membership witness

Solution 8.29 · ★★★★ · Find an equality witness

Solution 8.34 · ★★★★ · From many filters to local density

Solution 8.36 · ★★★★ · Equality at the base

Solution 8.39 · ★★★ · Rule out short membership cycles

Solution 8.42 · ★★★★★ · Exhibit the missing request

Solution 9.3 · ★★ · Read the bound variable

Solution 9.5 · ★★★ · Pull a witness back to a name

Solution 9.8 · ★★★ · A dense decision

Solution 9.11 · ★★★★ · Where negation uses a hit

Solution 9.17 · ★★★★ · Unpack a binder schedule

Solution 9.20 · ★★★ · Two calculations with local density

Solution 9.24 · ★★ · Agreement below a binder

Solution 9.28 · ★★★ · An invisible and a visible change

Solution 9.31 · ★★★ · A finite representative

Solution 9.34 · ★★★ · Two ways to read the same result

Solution 9.38 · ★★★★★ · Keeping the class of filters fixed

Solution 9.40 · ★★★ · Reading implication and universality

Solution 9.44 · ★★★★ · What a forced alternative supplies

Solution 9.46 · ★★★★★ · Three conditions suffice

Solution 10.3 · ★★★ · A missing test object

Solution 10.9 · ★★★★ · Where is the starting object?

Solution 10.12 · ★★★★ · Force the foundation sentence

Solution 10.15 · ★★★ · How much selection is needed?

Solution 10.21 · ★★★★ · Keep the two witnesses separate

Solution 10.23 · ★★ · When the inner gate closes

### H. Worked solutions, 10.23a to 13.18

Solution 10.23a · ★★ · Is upward closure enough?

Solution 10.23d · ★★ · A failed union equation

Solution 10.28 · ★★★★★ · An instance of separation

Solution 10.31 · ★★★ · Reserve two indices

Solution 10.34 · ★★★★ · Read the full instance

Solution 10.36 · ★★★ · Capture changes the answer

Solution 10.38 · ★★★★ · Trim a candidate

Solution 10.41 · ★★★★★ · Put the witness in the domain

Solution 10.46 · ★★★ · Recover the order

Solution 10.48 · ★★★★ · Every stage and no witness

Solution 10.51 · ★★★ · The common label fails

Solution 10.54 · ★★★★ · Where is the successor?

Solution 10.57 · ★★★★ · Refute the sentence itself

Solution 10.60 · ★★ · Two elementary checks on an image

Solution 10.64 · ★★★★ · Exclude unwanted outputs

Solution 10.66 · ★★★★★ · The choice need not be your witness

Solution 10.69 · ★★★★ · The identity after arbitrary choices

Solution 10.72 · ★★★ · An alternative proof of exactness

Solution 10.74 · ★★★★ · A collection without an image

Solution 10.77 · ★★★ · Reserve two registers

Solution 10.79 · ★★★★ · Save by quantifying

Solution 10.84 · ★★★ · Recover a preimage

Solution 10.86 · ★★★★ · Rule out invisible members

Solution 10.89 · ★★★★ · Remove the supply hypothesis

Solution 10.91 · ★★ · Two ways to see an empty set

Solution 10.93 · ★★★ · Why disjointness matters

Solution 10.96 · ★★ · Every entry is the same

Solution 10.98 · ★★★ · Reading a search query

Solution 10.101 · ★★★★ · Two uses of transitivity

Solution 10.103 · ★★ · Search over a leaf

Solution 10.106 · ★★★ · One witness and all competitors

Solution 10.110 · ★★★★ · A domain too small for pairs

Solution 11.2 · ★★ · Order and completion

Solution 11.5 · ★★★ · Reflecting the order

Solution 11.10 · ★★★ · A local compatibility test

Solution 11.11 · ★★★ · Does priority matter?

Solution 11.14 · ★★★ · The wrong translation

Solution 11.19 · ★★★ · A finite collection of answers

Solution 11.21 · ★★★★ · Unique representation

Solution 11.23 · ★★★ · Equality of the two real names

Solution 12.2 · ★★★ · Inserting a missed condition

Solution 12.5 · ★★★ · Missing a maximal antichain

Solution 12.7 · ★★ · Maximality and size

Solution 12.10 · ★★★ · Thinning a dense family

Solution 12.12 · ★★★★ · One alternative below a base

Solution 12.16 · ★★★★ · Countability back to the source

Solution 12.18 · ★★★★ · Countable alternatives for Cohen forcing

Solution 12.20 · ★★★ · No countable dense list

Solution 12.22 · ★★★★ · Start with the conditions instead

Solution 12.24 · ★★★ · Which values are being counted?

Solution 12.27 · ★★★ · Forgetting the index

Solution 12.29 · ★★★★ · A point missed in every filter

Solution 13.3 · ★★ · A sequence of shrinking tails

Solution 13.8 · ★★★ · Where the chain condition falls short

Solution 13.9 · ★★★ · A whole sequence of yes or no answers

Solution 13.12 · ★★★★ · Reading an entire sequence

Solution 13.14 · ★★★ · The filter has already been chosen

Solution 13.18 · ★★ · Recover one bit

### I. Worked solutions, 13.20 to 16.106

Solution 13.20 · ★★★★ · Counting distinct bounds

Solution 13.22 · ★★★★ · Finding enough atoms

Solution 13.23 · ★★★★ · A filter meeting every dense set

Solution 14.3 · ★★ · The other projection

Solution 14.5 · ★★★ · Uniqueness of the factors

Solution 14.7 · ★★★ · Projecting genericity

Solution 14.10 · ★★★★ · When the section is empty

Solution 14.14 · ★★★★★ · Building both factors

Solution 14.16 · ★★★★ · Reusing the first filter

Solution 14.20 · ★★★★ · Values and a fixed companion

Solution 14.23 · ★★★★ · The missing comparison

Solution 14.25 · ★★★★ · Density in the live order

Solution 14.28 · ★★★★★ · A full two-step construction

Solution 14.30 · ★★★★ · Which pairs can be forced together?

Solution 15.3 · ★★★ · A least regular extension

Solution 15.6 · ★★★ · Avoiding avoidance

Solution 15.8 · ★★★ · Finding the right join

Solution 15.11 · ★★★ · Infima without a size restriction

Solution 15.14 · ★★★★ · Density of the cone values

Solution 15.16 · ★★★★ · When is the order reflected?

Solution 15.21 · ★★★ · Three connective laws

Solution 15.23 · ★★★ · The universal and the empty family

Solution 15.25 · ★★★★★ · Reading an arbitrary join

Solution 16.3 · ★★★ · Soundness is a hypothesis

Solution 16.5 · ★★★ · Changing an unused register

Solution 16.9 · ★★★ · Test the calculus

Solution 16.12 · ★★★★ · One reading or all readings

Solution 16.15 · ★★ · Asking for an edge

Solution 16.17 · ★★★ · The gate controls the sentence

Solution 16.20 · ★★★ · Refuting semantic entailment

Solution 16.22 · ★★★ · What pairing changes

Solution 16.25 · ★★★★ · Joining two schemes to a theory

Solution 16.26c · ★★★★★ · Does a chosen witness remember unused parameters?

Solution 16.26e · ★★★★ · Recover every parameter assignment

Solution 16.26j · ★★ · Moving a block farther out

Solution 16.26l · ★★★★ · A detectable change in the power name

Solution 16.26o · ★★ · Swapping two late entries

Solution 16.26s · ★★ · Insert an old entry at a new position

Solution 16.26x · ★★★ · The missing hypothesis

Solution 16.29 · ★★★★ · Which subsets are visible?

Solution 16.33 · ★★★★★ · No countable dense list

Solution 16.34 · ★★★★★ · Why all names cannot be listed

Solution 16.40 · ★★★★ · When every continuation includes a value

Solution 16.42 · ★★★★★ · Zero is selected without a singleton block

Solution 16.46 · ★★★★ · Changing the shared value with a finite family

Solution 16.47 · ★★★ · One missing companion

Solution 16.50 · ★★★★★ · Stable search with infinitely many branching blocks

Solution 16.56 · ★★★★★ · Three forced sentences on the constructed list

Solution 16.61 · ★★★★ · A single slot can hide an uncountable node

Solution 16.62 · ★★★★★ · An enlarged domain can change a cut

Solution 16.67 · ★★★★★ · An atomic output test still needs a witness domain

Solution 16.71 · ★★★★ · Local closure at the same limit

Solution 16.79 · ★★★★ · Local closure of the reflected roster

Solution 16.83 · ★★★★★ · Read both directions of the ambient image

Solution 16.90 · ★★★★★ · Take the exact output from the common round

Solution 16.96 · ★★★★★ · Read the search over an earlier list

Solution 16.103 · ★★★★ · Read the fragment in one domain

Solution 16.106 · ★★★★ · Naming the elements can miss a subset
-/
