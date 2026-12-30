import Std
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

end MathBooks.Forcing
