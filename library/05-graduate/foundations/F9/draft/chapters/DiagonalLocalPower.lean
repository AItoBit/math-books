import MathBooks.Forcing
import Mathlib.Data.Set.Countable

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.140  Name a diagonal at an accepted label

Section 16.119 assumed that certain diagonal subsets
were admitted. We now construct a different roster
in which such admission is explicit. Throughout this
construction the filter is fixed. The added names
can depend on that filter.

Given a sequence s of evaluated objects and an accepted
label b, take as slots exactly the indices n for which
the finite ordinal n is absent from s n. The child
at a slot is the indexed name for that finite ordinal.

**Lemma.** This is a countably branching name, and its
value is the diagonal subset of the collector from
Section 16.118.

**Proof.** The slots form a subtype of the natural
numbers, and the indexed ordinal names are countably
branching. An accepted child evaluates to its finite
ordinal, which belongs to the collector. The slot
test is exactly the defining exclusion used by the
diagonal subset. For the reverse inclusion, the
witnessing ordinal index in the separation formula
supplies a slot with an accepted label.
-/

noncomputable def diagonalPresented {P : Type} (b : P) (s : Nat → ZFSet.{0}) :
    PresentedName P := by
  let I := {n : Nat // finiteOrd n ∉ s n}
  refine ⟨guarded (fun _ : I => b) (fun n => indexedOrdinal b n.val), ?_⟩
  exact .node (inferInstanceAs (Countable I)) (fun n => indexedOrdinal_countably_branching b n.val)

theorem diagonal_presented_value {P : Type} {A : P → Prop} {b : P} (hb : A b)
    (s : Nat → ZFSet.{0}) :
    value A (diagonalPresented b s).val = diagonalSubset collectedOmega s := by
  apply ZFSet.ext
  intro z
  rw [value_mem]
  change (∃ i : {n : Nat // finiteOrd n ∉ s n},
    A b ∧ value A (indexedOrdinal b i.val) = z) ↔ z ∈ diagonalSubset collectedOmega s
  rw [diagonalSubset, ZFSet.mem_sep]
  constructor
  · rintro ⟨⟨n, absent⟩, _, eq⟩
    have e := (indexedOrdinal_value hb n).symm.trans eq
    exact ⟨(mem_collected_omega z).mpr ⟨n, e⟩, n, e, e ▸ absent⟩
  · rintro ⟨_, n, rfl, absent⟩
    exact ⟨⟨n, absent⟩, hb, indexedOrdinal_value hb n⟩

/-!
### 16.141  Adjoin the next diagonal and keep the old round

At each stage, evaluate the names of the current list
under the selected filter. Put the diagonal of that
sequence in the first position of a new seed list,
and copy the current list into the remaining positions.
Apply the existing local roster extension to these
seeds. The resulting list is the successor round.

**Lemma.** A successor round keeps every name of its
predecessor and contains that predecessor's diagonal.
It is closed under children, pairs, and unions, and
it contains the indexed ordinal collectors.

**Proof.** The initial roster extension retains every
seed. A copied name occurs at its old natural index
plus one, and the diagonal occurs at zero. The
child, pair, union and collector assertions are the
local closure results of Section 16.55a.
-/

noncomputable def diagonalExtensionSeeds {P : Type} (A : P → Prop) (b : P)
    (R : Nat → PresentedName P) : Nat → PresentedName P
  | 0 => diagonalPresented b (fun n => value A (R n).val)
  | n + 1 => R n

noncomputable def diagonalExtensionRound {P : Type} [Preorder P] [Encodable P]
    (A : P → Prop) (b : P) (L : Nat → PresentedName P) :
    Nat → Nat → PresentedName P
  | 0 => L
  | k + 1 => enlargePresentedRoster (diagonalExtensionSeeds A b (diagonalExtensionRound A b L k))

noncomputable def diagonalRoundNames {P : Type} [Preorder P] [Encodable P]
    (A : P → Prop) (b : P) (L : Nat → PresentedName P) (k : Nat) :
    Set (NameTree P) :=
  Set.range fun n => (diagonalExtensionRound A b L k n).val

theorem diagonal_extension_step {P : Type} [Preorder P] [Encodable P]
    (A : P → Prop) (b : P) (L : Nat → PresentedName P) (k : Nat) :
    let T := diagonalRoundNames A b L (k + 1)
    diagonalRoundNames A b L k ⊆ T ∧ ClosedNames T ∧ PairClosed T ∧
      (∀ t ∈ T, unionTree t ∈ T) ∧ (∀ c, indexedCollector c ∈ T) ∧
      (diagonalPresented b (fun n => value A (diagonalExtensionRound A b L k n).val)).val ∈ T := by
  let R := diagonalExtensionRound A b L k
  let seed := diagonalExtensionSeeds A b R
  have keep := (initial_roster_extension b seed).1
  obtain ⟨_, closed, paired, unions, collectors⟩ :=
    localRoster_closed b (initialRosterSeeds seed)
  refine ⟨?_, closed, paired, unions, collectors, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact keep ⟨n + 1, rfl⟩
  · exact keep ⟨0, rfl⟩

theorem diagonal_round_mono {P : Type} [Preorder P] [Encodable P]
    (A : P → Prop) (b : P) (L : Nat → PresentedName P) :
    Monotone (diagonalRoundNames A b L) :=
  monotone_nat_of_le_succ fun k => (diagonal_extension_step A b L k).1

/-!
### 16.142  The union roster has the local closures

Take all names occurring in any round. Index this set
by pairs of natural numbers, first giving the round and
then the position. It is countable for that reason.

**Lemma.** The union roster is child-closed and
has pair and union names and indexed collectors.
Its value domain is countable.

**Proof.** For children or a union, move the given
name to the next round and use its closure property.
For two names, move both to the greater of their
rounds, using repeated retention. One more round
contains their pair. The first successor round
already contains every indexed collector. The
value domain is a range indexed by the same
two natural numbers, by evaluating the name
at each index.
-/

noncomputable def diagonalExtensionNames {P : Type} [Preorder P] [Encodable P]
    (A : P → Prop) (b : P) (L : Nat → PresentedName P) :
    Set (NameTree P) :=
  Set.range fun i : Nat × Nat => (diagonalExtensionRound A b L i.1 i.2).val

theorem mem_diagonal_extension_names {P : Type} [Preorder P] [Encodable P]
    (A : P → Prop) (b : P) (L : Nat → PresentedName P) (t : NameTree P) :
    t ∈ diagonalExtensionNames A b L ↔ ∃ k, t ∈ diagonalRoundNames A b L k := by
  constructor
  · rintro ⟨⟨k, i⟩, e⟩
    exact ⟨k, i, e⟩
  · rintro ⟨k, i, e⟩
    exact ⟨(k, i), e⟩

theorem diagonal_extension_local_closure {P : Type} [Preorder P] [Encodable P]
    (A : P → Prop) (b : P) (L : Nat → PresentedName P) :
    let T := diagonalExtensionNames A b L
    ClosedNames T ∧ PairClosed T ∧
      (∀ t ∈ T, unionTree t ∈ T) ∧ (∀ c, indexedCollector c ∈ T) := by
  let T := diagonalExtensionNames A b L
  have later := diagonal_round_mono A b L
  have step k := diagonal_extension_step A b L k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht i
    obtain ⟨k, hk⟩ := (mem_diagonal_extension_names A b L t).mp ht
    exact (mem_diagonal_extension_names A b L _).mpr ⟨k + 1,
      (step k).2.1 t ((step k).1 hk) i⟩
  · intro c s hs t ht
    obtain ⟨j, hj⟩ := (mem_diagonal_extension_names A b L s).mp hs
    obtain ⟨k, hk⟩ := (mem_diagonal_extension_names A b L t).mp ht
    let r := max j k
    have sr := later (le_trans (le_max_left j k) (Nat.le_succ r)) hj
    have tr := later (le_trans (le_max_right j k) (Nat.le_succ r)) hk
    exact (mem_diagonal_extension_names A b L _).mpr ⟨r + 1, (step r).2.2.1 c s sr t tr⟩
  · intro t ht
    obtain ⟨k, hk⟩ := (mem_diagonal_extension_names A b L t).mp ht
    exact (mem_diagonal_extension_names A b L _).mpr ⟨k + 1, (step k).2.2.2.1 t ((step k).1 hk)⟩
  · intro c
    exact (mem_diagonal_extension_names A b L _).mpr ⟨1, (step 0).2.2.2.2.1 c⟩

theorem diagonal_extension_countable_values {P : Type} [Preorder P] [Encodable P]
    (A : P → Prop) (b : P) (L : Nat → PresentedName P) :
    Countable (valueDomain A (diagonalExtensionNames A b L)) := by
  have e : valueDomain A (diagonalExtensionNames A b L) =
      Set.range (fun i : Nat × Nat => value A (diagonalExtensionRound A b L i.1 i.2).val) := by
    ext z
    constructor
    · rintro ⟨t, ⟨i, rfl⟩, read⟩
      exact ⟨i, read⟩
    · rintro ⟨i, read⟩
      exact ⟨_, ⟨i, rfl⟩, read⟩
  rw [e]
  exact Set.countable_range _

/-!
### 16.143  The collector lacks a power witness in this extension

**Theorem.** At an accepted label, the value domain of
the diagonal extension has no internal power witness
at the ordinal collector.

**Proof.** Suppose a proposed witness has a name in
round k. The same name is present in the child-closed
round k plus one. Read the diagonal for that successor
round. It belongs to the final domain because its name
is inserted at the following stage, and it is a subset
of the collector. Transitivity converts this inclusion
to the internal subset test, so the proposed witness
must contain the diagonal. Reading this membership
gives a child of the witness name evaluating to the
diagonal. But that child belongs to round k plus one,
whose value sequence omits its own diagonal by
Section 16.118. This is a contradiction.

The extra stage is needed for closure under children.
The first occurrence of the proposed witness does not
by itself ensure that its children have names in that
round.
-/

theorem diagonal_extension_no_collector_power {P : Type} [Preorder P] [Encodable P]
    {A : P → Prop} {b : P} (hb : A b) (L : Nat → PresentedName P) :
    let M := valueDomain A (diagonalExtensionNames A b L)
    ¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z collectedOmega := by
  let T := diagonalExtensionNames A b L
  let M := valueDomain A T
  have closed := (diagonal_extension_local_closure A b L).1
  have tr : TransitiveDomain M := domain_transitive closed A
  change ¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z collectedOmega
  rintro ⟨u, ⟨t, ht, ut⟩, witness⟩
  obtain ⟨k, hk⟩ := (mem_diagonal_extension_names A b L t).mp ht
  have step := diagonal_extension_step A b L k
  let s : Nat → ZFSet.{0} := fun n => value A (diagonalExtensionRound A b L (k + 1) n).val
  let z := diagonalSubset collectedOmega s
  have next := diagonal_extension_step A b L (k + 1)
  have diagonal : z ∈ M := by
    refine ⟨(diagonalPresented b s).val, ?_, diagonal_presented_value hb s⟩
    exact (mem_diagonal_extension_names A b L _).mpr
      ⟨(k + 1) + 1, next.2.2.2.2.2⟩
  have hit : z ∈ u := (witness z diagonal).mpr
    ((contained_iff tr diagonal).mpr (diagonal_subset_of collectedOmega s))
  rw [← ut] at hit
  obtain ⟨i, _, eq⟩ := (value_mem A t z).mp hit
  obtain ⟨n, en⟩ := step.2.1 t (step.1 hk) i
  exact diagonal_subset_fresh collected_omega_inductive s n ((congrArg (value A) en).trans eq).symm

/-!
### 16.144  Exercise. Pairing, Union, and Infinity do not supply Power

**Problem.** Exhibit a countable transitive domain
with internal Pairing and Union and an inductive
object, but no internal power witness at that object.
Use the natural numbers as the order and accept every
condition.

**Difficulty.** ★★★★

**Conceptual hint.** The condition 0 is a common
refinement of any two natural-number conditions.

**Strategy.** Use a constant list of leaf names as
the seed. Apply the local closure results to obtain
the two set operations and the ordinal collector.

**Solution.** The whole natural-number order is a
filter because every pair has the common refinement 0.
The constant leaf list is countably branching. The value domain
of the diagonal extension is countable and transitive.
Its name closures give internal Pairing and Union.
The indexed collector evaluates to the inductive
set of finite ordinals and belongs to the domain.
Section 16.143 excludes every internal power witness
at that object.

The example verifies the named local operations. The
extension chosen here does not come with a proof of
the Separation, Replacement and Choice package of
Section 16.102.
-/

theorem diagonal_extension_local_model {P : Type} [Preorder P] [Encodable P]
    {A : P → Prop} (ha : ForcingFilter A) {b : P} (hb : A b)
    (L : Nat → PresentedName P) :
    let M := valueDomain A (diagonalExtensionNames A b L)
    Countable M ∧ TransitiveDomain M ∧ PairsInside M ∧ UnionsInside M ∧
      collectedOmega ∈ M ∧ InductiveObject collectedOmega ∧
      ¬ PowersInside M := by
  let T := diagonalExtensionNames A b L
  obtain ⟨closed, pairs, unions, collectors⟩ := diagonal_extension_local_closure A b L
  have admitted : collectedOmega ∈ valueDomain A T := by
    refine ⟨indexedCollector b, collectors b, ?_⟩
    apply ZFSet.ext
    intro z
    rw [indexedCollector_value hb, collectOrd_mem hb, mem_collected_omega]
  refine ⟨diagonal_extension_countable_values A b L, domain_transitive closed A,
    domain_pairs pairs ha.1, domain_unions closed unions ha,
    admitted, collected_omega_inductive, ?_⟩
  intro powers
  exact diagonal_extension_no_collector_power hb L (powers _ admitted)

theorem countable_transitive_local_model_without_power :
    ∃ M : Domain, Countable M ∧ TransitiveDomain M ∧
      PairsInside M ∧ UnionsInside M ∧ collectedOmega ∈ M ∧
      InductiveObject collectedOmega ∧ ¬ PowersInside M := by
  let A : Nat → Prop := fun _ => True
  have ha : ForcingFilter A := by
    refine ⟨⟨0, trivial⟩, fun _ _ _ _ => trivial, ?_⟩
    intro p q _ _
    exact ⟨0, trivial, Nat.zero_le p, Nat.zero_le q⟩
  let L : Nat → PresentedName Nat := fun _ => ⟨leaf Nat, leaf_countably_branching Nat⟩
  exact ⟨_, diagonal_extension_local_model ha (b := 0) trivial L⟩

end MathBooks.Forcing
