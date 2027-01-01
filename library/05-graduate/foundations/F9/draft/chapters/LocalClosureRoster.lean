import MathBooks.Forcing
import Mathlib.Basic.Countable.Basic

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P]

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
branching. If b is accepted, the presentation at n
evaluates to the nth finite ordinal. Under the same
hypothesis the new collector and the collector of
Section 10.49 have equal values.

**Proof.** Strong induction on n supplies the property
for the children, and the root slot type is finite.
For the value statement induct on n again. Membership
is equivalent to having some slot i less than n whose
child evaluates to the proposed member, since b is
accepted. Induction evaluates that child. The result
is precisely the membership test of Section 10.45,
so extensionality gives equality. At the collector,
the same membership test at the root now ranges over
all natural numbers. The previous calculation
identifies this value with that of Section 10.49. □

The comparison proves equality after evaluation.
The two trees may use different presentations.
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
later stage. Decode the final index to recover a stage
and entry. An invalid code returns the first seed at
stage zero. Conversely, encode the stage-entry pair. □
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
condition, use Section 16.55 to force pairing, union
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

end MathBooks.Forcing
