import MathBooks.Forcing
import Mathlib.Data.Set.Finite.Lemmas

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P]

/-!
### 16.104  What an earlier power name actually enumerates

Let T be closed under children and satisfy uniform truth for
a filter A. Fix an input name t in T and an earlier list J
whose entries belong to T. The power name built from J has
one slot per entry of J. Even if the list has changed since
the power name was built, the trim test at that slot is just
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
  haveI : Finite S := Set.Finite.to_subtype small
  haveI : Finite {t : Set ZFSet.{0} // t ⊆ S} :=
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
  haveI : Finite (ZFSet.powerset x).toSet := Finite.of_injective encode injective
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
