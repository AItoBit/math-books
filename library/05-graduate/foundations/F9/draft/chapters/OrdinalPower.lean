import MathBooks.Forcing
import Mathlib.Data.Set.Countable

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.120  A greatest input cannot have an internal power witness

**Lemma.** Suppose x is admitted in M and every admitted
object is a subset of x. Then x has no internal power
witness.

**Proof.** A proposed witness u is admitted, so u is a
subset of x. The object x passes its own internal subset
test because each of its admitted elements belongs to
x. The witness must therefore contain x. Inclusion of
u in x implies that x belongs to itself, a contradiction.

This obstruction requires neither the transitivity of M
nor that every ambient subset of x be admitted.
-/

theorem no_power_at_greatest_input {M : Domain} {x : ZFSet.{0}}
    (hx : x ∈ M) (greatest : ∀ y ∈ M, y ⊆ x) :
    ¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x := by
  rintro ⟨u, hu, reading⟩
  have reflexive : containedIn M x x := fun _ _ h => h
  have hit : x ∈ u := (reading x hx).mpr reflexive
  exact ZFSet.mem_irrefl x (ZFSet.subset_def.mp (greatest u hu) hit)

/-!
### 16.121  For comparable objects, the successor is the power witness

Let x be transitive as a set, and suppose every object y
under consideration is comparable to x by membership
or equality. Its successor is the set formed by
inserting x into itself. The elements of this successor
are exactly the objects equal to x or belonging to x.

**Lemma.** For such a y, membership in the successor
is equivalent to y being a subset of x. An element
of x is included in x by transitivity, and x is
included in itself. Conversely, if y is included in
x, the comparison x belonging to y would imply
x belonging to itself. The remaining comparisons
give membership in the successor.

**Theorem.** In a transitive domain M containing x,
assuming the comparability just described for every
admitted y, the internal power witness at x exists
exactly when the successor is admitted.

**Proof.** For admitted objects the internal subset
test agrees with ordinary inclusion. The lemma thus
gives the correct test for the successor. Conversely,
if an admitted witness u has the internal membership
test, every member of u is admitted by transitivity.
Every member of the successor is also admitted because
it is x or belongs to x. Apply the tests to these
admitted objects to obtain both inclusions and hence
equality of u with the successor.
-/

theorem subset_iff_mem_successor_of_comparable {x y : ZFSet.{0}}
    (transitive : ∀ z ∈ x, z ⊆ x) (comparable : y = x ∨ y ∈ x ∨ x ∈ y) :
    y ⊆ x ↔ y ∈ insert x x := by
  rw [ZFSet.mem_insert_iff]
  constructor
  · intro sub
    rcases comparable with e | lower | upper
    · exact Or.inl e
    · exact Or.inr lower
    · exact (ZFSet.mem_irrefl x (ZFSet.subset_def.mp sub upper)).elim
  · rintro (rfl | lower)
    · exact ZFSet.subset_def.mpr fun _ h => h
    · exact transitive y lower

theorem internal_power_iff_admitted_successor {M : Domain} (tr : TransitiveDomain M)
    {x : ZFSet.{0}} (hx : x ∈ M) (transitive : ∀ z ∈ x, z ⊆ x)
    (comparable : ∀ y ∈ M, y = x ∨ y ∈ x ∨ x ∈ y) :
    (∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x) ↔ insert x x ∈ M := by
  have test (z : ZFSet.{0}) (hz : z ∈ M) :
      z ∈ insert x x ↔ containedIn M z x :=
    (subset_iff_mem_successor_of_comparable transitive (comparable z hz)).symm.trans
      (contained_iff tr hz).symm
  constructor
  · rintro ⟨u, hu, reading⟩
    have e : u = insert x x := by
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        have inside := tr u hu z hz
        exact (test z inside).mpr ((reading z inside).mp hz)
      · intro hz
        have inside : z ∈ M := by
          rcases ZFSet.mem_insert_iff.mp hz with rfl | lower
          · exact hx
          · exact tr x hx z lower
        exact (reading z inside).mpr ((test z inside).mp hz)
    exact e ▸ hu
  · intro h
    exact ⟨_, h, test⟩

/-!
### 16.122  The finite successors above the first infinite ordinal

Read the collector from Section 10.50 with a single
always accepted label. Its value, written ω, contains
exactly the finite ordinals and is inductive.

Starting from an object w with these members, iterate
the successor operation n times. A result at stage n
contains every finite ordinal and the results at
stages strictly below n. There are no other members.

**Proof.** At stage zero the membership statement for
w gives precisely the finite ordinals. At a successor
stage the insertion membership rule adds just the
previous result. The indices less than n plus one
are the indices less than n together with n.
-/

noncomputable def collectedOmega : ZFSet.{0} :=
  value (fun _ : Unit => True) (collectOrd ())

theorem mem_collected_omega (z : ZFSet.{0}) :
    z ∈ collectedOmega ↔ z ∈ finitePart :=
  collectOrd_mem (B := fun _ : Unit => True) (b := ()) trivial z

theorem collected_omega_inductive : InductiveObject collectedOmega :=
  collectOrd_inductive (B := fun _ : Unit => True) (b := ()) trivial

def ordinalSuccessorStage (w : ZFSet.{0}) : Nat → ZFSet.{0}
  | 0 => w
  | n + 1 => insert (ordinalSuccessorStage w n) (ordinalSuccessorStage w n)

theorem mem_ordinal_successor_stage {w : ZFSet.{0}}
    (read : ∀ z, z ∈ w ↔ z ∈ finitePart) (n : Nat) (z : ZFSet.{0}) :
    z ∈ ordinalSuccessorStage w n ↔
      z ∈ finitePart ∨ ∃ j < n, ordinalSuccessorStage w j = z := by
  induction n with
  | zero =>
    rw [ordinalSuccessorStage, read]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨j, hj, _⟩ => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    rw [ordinalSuccessorStage, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | h | ⟨j, hj, e⟩)
      · exact Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, e⟩
    · rintro (h | ⟨j, hj, e⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
        · exact Or.inr (Or.inr ⟨j, lt, e⟩)
        · exact Or.inl e.symm

/-!
### 16.123  The domain remains countable, transitive and comparable

**Definition.** Form a domain from the finite ordinals
and all finite successor stages over w. From now on assume
the members of w are exactly the finite ordinals.

**Proof of transitivity.** Members of finite ordinals are
finite ordinals. Members of a successor stage are finite
ordinals or earlier stages by Section 16.122. Both
kinds belong to the domain. Moreover each object of
the domain is itself a transitive set. For finite
ordinals this follows by combining two strict index
inequalities. At a successor stage, the elements of
a finite member are finite. The elements of an earlier
stage are finite or have still smaller stage indices.

**Proof of comparability.** For two finite ordinals,
compare their natural indices. A finite ordinal always
belongs to any of the successor stages. For two
successor stages compare their indices and apply the
membership rule again.

**Proof of countability.** The domain is a union of
two ranges indexed by the natural numbers.
-/

def ordinalSuccessorDomain (w : ZFSet.{0}) : Domain :=
  finitePart ∪ Set.range (ordinalSuccessorStage w)

theorem ordinal_successor_domain_transitive {w : ZFSet.{0}}
    (read : ∀ z, z ∈ w ↔ z ∈ finitePart) :
    TransitiveDomain (ordinalSuccessorDomain w) := by
  intro x hx z hz
  rcases hx with finite | ⟨n, rfl⟩
  · exact Or.inl (finitePart_transitive x finite z hz)
  · rcases (mem_ordinal_successor_stage read n z).mp hz with finite | ⟨j, _, e⟩
    · exact Or.inl finite
    · exact Or.inr ⟨j, e⟩

theorem ordinal_successor_elements_transitive {w : ZFSet.{0}}
    (read : ∀ z, z ∈ w ↔ z ∈ finitePart) :
    ∀ x ∈ ordinalSuccessorDomain w, ∀ y ∈ x, y ⊆ x := by
  intro x hx y hy
  apply ZFSet.subset_def.mpr
  intro z hz
  rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := (finiteOrd_mem y n).mp hy
    obtain ⟨k, hk, e⟩ := (finiteOrd_mem z j).mp hz
    exact (finiteOrd_mem z n).mpr ⟨k, lt_trans hk hj, e⟩
  · apply (mem_ordinal_successor_stage read n z).mpr
    rcases (mem_ordinal_successor_stage read n y).mp hy with finite | ⟨j, hj, rfl⟩
    · exact Or.inl (finitePart_transitive y finite z hz)
    · rcases (mem_ordinal_successor_stage read j z).mp hz with finite | ⟨k, hk, e⟩
      · exact Or.inl finite
      · exact Or.inr ⟨k, lt_trans hk hj, e⟩

theorem ordinal_successor_domain_comparable {w : ZFSet.{0}}
    (read : ∀ z, z ∈ w ↔ z ∈ finitePart) :
    ∀ x ∈ ordinalSuccessorDomain w, ∀ y ∈ ordinalSuccessorDomain w,
      y = x ∨ y ∈ x ∨ x ∈ y := by
  intro x hx y hy
  rcases hx with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases hy with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rcases Nat.lt_trichotomy n m with low | rfl | high
    · exact Or.inr (Or.inl ((finiteOrd_order n m).mpr low))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((finiteOrd_order m n).mpr high))
  · exact Or.inr (Or.inr ((mem_ordinal_successor_stage read n _).mpr (Or.inl ⟨m, rfl⟩)))
  · exact Or.inr (Or.inl ((mem_ordinal_successor_stage read m _).mpr (Or.inl ⟨n, rfl⟩)))
  · rcases Nat.lt_trichotomy n m with low | rfl | high
    · exact Or.inr (Or.inl ((mem_ordinal_successor_stage read m _).mpr
        (Or.inr ⟨n, low, rfl⟩)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((mem_ordinal_successor_stage read n _).mpr
        (Or.inr ⟨m, high, rfl⟩)))

theorem ordinal_successor_domain_countable (w : ZFSet.{0}) :
    Countable (ordinalSuccessorDomain w) :=
  (Set.countable_range finiteOrd).union (Set.countable_range (ordinalSuccessorStage w))

/-!
### 16.124  Power and Infinity on one countable domain

**Lemma.** Every admitted object has its successor in
the domain of Section 16.123. If the object is finite,
use the next finite ordinal. If it is a stage above w,
use the next stage there.

**Theorem.** With w taken to be the collector's value,
the domain satisfies both the power sentence and
the infinity sentence, at any assignment.

**Proof.** Transitivity of each object and comparability
let us apply Section 16.121 at each admitted x.
Its successor supplies the witness. The domain also
contains the inductive object w as its zero-th
successor stage. Transitivity of the domain identifies
the semantic infinity test with admission of such an
object. The formula readings therefore give both
sentences.
-/

theorem ordinal_successor_domain_closed (w : ZFSet.{0}) :
    ∀ x ∈ ordinalSuccessorDomain w, insert x x ∈ ordinalSuccessorDomain w := by
  intro x hx
  rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact Or.inl ⟨n + 1, rfl⟩
  · exact Or.inr ⟨n + 1, rfl⟩

theorem ordinal_successor_domain_powers {w : ZFSet.{0}}
    (read : ∀ z, z ∈ w ↔ z ∈ finitePart) :
    PowersInside (ordinalSuccessorDomain w) := by
  intro x hx
  exact (internal_power_iff_admitted_successor (ordinal_successor_domain_transitive read) hx
    (ordinal_successor_elements_transitive read x hx)
    (ordinal_successor_domain_comparable read x hx)).mpr (ordinal_successor_domain_closed w x hx)

theorem ordinal_domain_reads_power_and_infinity (a : Nat → ZFSet.{0}) :
    let M := ordinalSuccessorDomain collectedOmega
    evaluateFormula M powerF a ∧ evaluateFormula M infinityF a := by
  let M := ordinalSuccessorDomain collectedOmega
  have tr : TransitiveDomain M := ordinal_successor_domain_transitive mem_collected_omega
  have inside : collectedOmega ∈ M := Or.inr ⟨0, rfl⟩
  exact ⟨(power_read M a).mpr (ordinal_successor_domain_powers mem_collected_omega),
    (infinity_iff tr a).mpr ⟨collectedOmega, inside, collected_omega_inductive⟩⟩

/-!
### 16.125  Exercise. Stop at the same inductive input

**Problem.** Keep only the finite ordinals and the
collector value ω. Show that this countable transitive
domain still satisfies Infinity but fails Power at ω.
Compare its answer with the domain of Section 16.124.

**Difficulty.** ★★★★

**Conceptual hint.** The collector contains every finite
ordinal, and stopping at it does not remove any of its
elements.

**Strategy.** Prove that every admitted object is a
subset of the collector and apply Section 16.120.
Use inclusion in the preceding domain for countability.

**Solution.** The only newly admitted object over the
finite ordinals is ω itself. Each member of a finite
ordinal is finite, and the members of ω are exactly
the finite ordinals. This proves transitivity. The
stopped domain is a subdomain of the countable
successor domain. Its inductive object ω still gives
Infinity. If y is finite, all members of y are finite
ordinals and hence belong to ω. For y equal to ω,
inclusion is reflexive. There is therefore no internal
power witness at ω. The larger domain admits the
successor of ω, which provides the witness there.
-/

theorem stopped_ordinal_domain_reads (a : Nat → ZFSet.{0}) :
    let M : Domain := insert collectedOmega finitePart
    Countable M ∧ TransitiveDomain M ∧ evaluateFormula M infinityF a ∧
      (¬ evaluateFormula M powerF a) ∧ PowersInside (ordinalSuccessorDomain collectedOmega) := by
  let M : Domain := insert collectedOmega finitePart
  have included : M ⊆ ordinalSuccessorDomain collectedOmega := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | finite
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl finite
  have small : Countable M :=
    Set.Countable.mono included (ordinal_successor_domain_countable collectedOmega)
  have tr : TransitiveDomain M := by
    intro x hx z hz
    rcases Set.mem_insert_iff.mp hx with rfl | finite
    · exact Set.mem_insert_of_mem _ ((mem_collected_omega z).mp hz)
    · exact Set.mem_insert_of_mem _ (finitePart_transitive x finite z hz)
  have omega : collectedOmega ∈ M := Set.mem_insert_iff.mpr (Or.inl rfl)
  have greatest : ∀ x ∈ M, x ⊆ collectedOmega := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | finite
    · exact ZFSet.subset_def.mpr fun _ h => h
    · exact ZFSet.subset_def.mpr fun z hz =>
        (mem_collected_omega z).mpr (finitePart_transitive x finite z hz)
  refine ⟨small, tr, (infinity_iff tr a).mpr ⟨collectedOmega, omega, collected_omega_inductive⟩,
    ?_, ordinal_successor_domain_powers mem_collected_omega⟩
  intro eval
  exact no_power_at_greatest_input omega greatest ((power_read M a).mp eval collectedOmega omega)

/-!
### 16.126  The two sentences do not give Pairing

**Proposition.** The countable successor domain fails
the internal pairing property. Thus the positive
example for Power and Infinity need not satisfy the
larger fragment of Section 16.102.

**Proof.** The finite ordinal 1 is admitted. Pairing
it with itself asks for an object whose only admitted
member is 1. Such a witness would contain 1, but every
object of the domain is transitive as a set. It would
therefore contain the finite ordinal 0, which belongs
to 1. The finite ordinal 0 is also admitted and differs
from 1. The defining pairing test disallows it.
-/

theorem ordinal_successor_domain_no_pairs {w : ZFSet.{0}}
    (read : ∀ z, z ∈ w ↔ z ∈ finitePart) :
    ¬ PairsInside (ordinalSuccessorDomain w) := by
  intro pair
  have one : finiteOrd 1 ∈ ordinalSuccessorDomain w := Or.inl ⟨1, rfl⟩
  have zero : finiteOrd 0 ∈ ordinalSuccessorDomain w := Or.inl ⟨0, rfl⟩
  obtain ⟨u, hu, test⟩ := pair _ one _ one
  have hit : finiteOrd 1 ∈ u := (test _ one).mpr (Or.inl rfl)
  have earlier : finiteOrd 0 ∈ u :=
    ZFSet.subset_def.mp (ordinal_successor_elements_transitive read u hu _ hit)
      ((finiteOrd_order 0 1).mpr (by decide))
  have eq : finiteOrd 0 = finiteOrd 1 := ((test _ zero).mp earlier).elim id id
  exact (by decide : (0 : Nat) ≠ 1) (finiteOrd_injective eq)

/-!
### 16.127  The same successor fails in the combined forcing roster

The successor of ω works in the ordinal domain because
that domain contains only comparable objects. The actual
combined roster has more values. We now show that the
same successor does not give the right power test there.

**Theorem.** For any filter on the combined roster,
there is an admitted inductive input x given by an
indexed collector at an accepted label. An admitted
subset of x is missing from its successor. In
particular that successor fails the internal power
test at x.

**Proof.** The collector has a child for the finite
ordinal 1. Close that child under pairing with itself
and evaluate the resulting name at the accepted label.
Its value is the singleton of 1. The singleton is a
subset of x because 1 belongs to the collector.
It cannot be a finite ordinal. A finite ordinal
containing 1 would also contain 0, which the singleton
does not. Nor is the singleton equal to x, since x
contains 0. The collector contains only finite
ordinals, so the singleton neither belongs to it nor
equals it. Insertion therefore leaves the singleton
outside the successor. The internal subset test
nevertheless accepts it by transitivity.

This excludes the ordinal successor as a candidate.
A different internal power witness for the combined
domain is still a separate question.
-/

theorem combined_roster_successor_misses_subset {P : Type} [Preorder P] [Encodable P]
    (p : P) (L : Nat → PresentedName P) {A : P → Prop} (ha : ForcingFilter A) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    ∃ x ∈ M, InductiveObject x ∧
      (∃ z ∈ M, z ⊆ x ∧ z ∉ insert x x) ∧
      ¬ (∀ z ∈ M, z ∈ insert x x ↔ containedIn M z x) := by
  let T := Set.range (outputReflectedRoster L)
  let M := valueDomain A T
  have closed : ClosedNames T := output_reflected_children p L
  have tr : TransitiveDomain M := domain_transitive closed A
  obtain ⟨b, hb⟩ := ha.1
  obtain ⟨pairs, _, collectors⟩ := output_reflected_local_names p L
  let x := value A (indexedCollector b)
  let s : ZFSet.{0} := {finiteOrd 1}
  have collector : indexedCollector b ∈ T := collectors b
  have hx : x ∈ M := ⟨indexedCollector b, collector, rfl⟩
  have ind : InductiveObject x := by
    change InductiveObject (value A (indexedCollector b))
    rw [indexedCollector_value hb]
    exact collectOrd_inductive hb
  have read (z : ZFSet.{0}) : z ∈ x ↔ z ∈ finitePart := by
    change z ∈ value A (indexedCollector b) ↔ z ∈ finitePart
    rw [indexedCollector_value hb, collectOrd_mem hb]
  let t := indexedOrdinal b 1
  have child : t ∈ T := closed _ collector (show slots (indexedCollector b) from (1 : Nat))
  have hs : s ∈ M := by
    refine ⟨pairTree b t t, pairs b t child t child, ?_⟩
    rw [pair_value hb, ZFSet.pair_eq_singleton]
    change ({value A (indexedOrdinal b 1)} : ZFSet.{0}) = {finiteOrd 1}
    rw [indexedOrdinal_value hb]
  have sub : s ⊆ x := ZFSet.subset_def.mpr fun z hz => by
    change z ∈ ({finiteOrd 1} : ZFSet.{0}) at hz
    rw [ZFSet.mem_singleton.mp hz]
    exact contains_ordinals ind 1
  have zero_absent : finiteOrd 0 ∉ s := fun hit =>
    (by decide : (0 : Nat) ≠ 1) (finiteOrd_injective (ZFSet.mem_singleton.mp hit))
  have wrong : s ∉ insert x x := by
    intro hit
    rcases ZFSet.mem_insert_iff.mp hit with e | old
    · exact zero_absent (e.symm ▸ contains_ordinals ind 0)
    · obtain ⟨n, e⟩ := (read s).mp old
      have one : finiteOrd 1 ∈ s := ZFSet.mem_singleton.mpr rfl
      rw [← e] at one
      have earlier := lt_trans (by decide : 0 < 1) ((finiteOrd_order 1 n).mp one)
      have zero : finiteOrd 0 ∈ finiteOrd n := (finiteOrd_order 0 n).mpr earlier
      exact zero_absent (e ▸ zero)
  refine ⟨x, hx, ind, ⟨s, hs, sub, wrong⟩, ?_⟩
  intro reading
  exact wrong ((reading s hs).mpr ((contained_iff tr hs).mpr sub))

end MathBooks.Forcing
