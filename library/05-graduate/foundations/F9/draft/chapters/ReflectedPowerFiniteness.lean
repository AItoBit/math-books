import MathBooks.Forcing
import Mathlib.Data.Set.Finite.Basic

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.151  Choose distinct live slots at an infinite input

The ordinal collector in the preceding section came
with its own sequence of distinct members. An arbitrary
infinite value has a sequence as well, even when many
of its tree slots evaluate to the same set. The sequence
must be chosen in the value, before choosing a slot.

**Lemma.** If the member set of an evaluated name is
infinite, there is a sequence of live slots whose child
values are pairwise distinct.

**Proof.** Embed the natural numbers into the member
set. For each member in the image, the evaluation rule
supplies a live slot with that child value. Choose one
such slot for each index. Equality of two chosen child
values gives equality of the original members, including
their subtype witnesses by proof irrelevance. Injectivity
of the embedding then gives equality of the indices.
The argument makes no assertion about naming the
sequence inside the value domain.
-/

theorem infinite_value_distinct_live_slots {P : Type} {A : P → Prop}
    {t : NameTree P} (large : (value A t).toSet.Infinite) :
    ∃ pick : Nat → slots t, (∀ n, A (labelAt t (pick n))) ∧
      Function.Injective (fun n => value A (childAt t (pick n))) := by
  let e := large.natEmbedding (value A t).toSet
  have witnesses : ∀ n : Nat, ∃ i : slots t,
      A (labelAt t i) ∧ value A (childAt t i) = (e n).val :=
    fun n => (value_mem A t (e n).val).mp (e n).property
  let pick : Nat → slots t := fun n => Classical.choose (witnesses n)
  have read n : A (labelAt t (pick n)) ∧ value A (childAt t (pick n)) = (e n).val :=
    Classical.choose_spec (witnesses n)
  refine ⟨pick, fun n => (read n).1, ?_⟩
  intro n m equal
  exact e.injective (Subtype.ext ((read n).2.symm.trans (equal.trans (read m).2)))

/-!
### 16.152  Keep only the slots selected by a branch

**Definition.** Fix a sequence of slots and a binary
branch. Use as the new slots the indices with a true
bit. At such an index, copy the label and child of the
corresponding original slot.

**Lemma.** For a countably branching input, this is a
countably branching name. If all the selected original
slots are live, membership in the new value is exactly
occurrence as a child value at a true bit. In particular
the new value is a subset of the input.

**Proof.** The new slot type is a subtype of the natural
numbers. Its children are children of the input, so
they retain their branching certificates. Evaluate one
slot in each direction of the membership rule. When
passing from the displayed index to membership, use
the liveness of that original slot. Each retained child
also appears at its original slot, proving containment.

**Corollary.** If the chosen child values are pairwise
distinct, different branches give different subsets.

**Proof.** To read the bit at index n, test membership
of the nth chosen child value. Any index producing
that value must be n by injectivity. Conversely, if
the bit at n is true then the corresponding slot
produces the tested member. Equality of branch values
therefore gives equality of the bits at every index.
The all-false branch has no slots and yields the
empty subset.
-/

noncomputable def slotBranchPresentation {P : Type}
    {t : NameTree P} (small : CountablyBranching t)
    (pick : Nat → slots t) (a : Branch) : PresentedName P := by
  let I := {n : Nat // a n = true}
  refine ⟨guarded (fun n : I => labelAt t (pick n.val))
    (fun n : I => childAt t (pick n.val)), ?_⟩
  exact .node (inferInstanceAs (Countable I))
    (fun n => countably_branching_child small (pick n.val))

theorem slot_branch_membership {P : Type} {A : P → Prop} {t : NameTree P}
    (small : CountablyBranching t) (pick : Nat → slots t)
    (live : ∀ n, A (labelAt t (pick n))) (a : Branch) (z : ZFSet.{0}) :
    z ∈ value A (slotBranchPresentation small pick a).val ↔
      ∃ n, a n = true ∧ value A (childAt t (pick n)) = z := by
  rw [value_mem]
  change (∃ i : {n : Nat // a n = true},
    A (labelAt t (pick i.val)) ∧ value A (childAt t (pick i.val)) = z) ↔ _
  constructor
  · rintro ⟨⟨n, bit⟩, _, eq⟩
    exact ⟨n, bit, eq⟩
  · rintro ⟨n, bit, eq⟩
    exact ⟨⟨n, bit⟩, live n, eq⟩

theorem slot_branch_subset {P : Type} {A : P → Prop} {t : NameTree P}
    (small : CountablyBranching t) (pick : Nat → slots t)
    (live : ∀ n, A (labelAt t (pick n))) (a : Branch) :
    value A (slotBranchPresentation small pick a).val ⊆ value A t := by
  apply ZFSet.subset_def.mpr
  intro z hz
  obtain ⟨n, _, eq⟩ := (slot_branch_membership small pick live a z).mp hz
  exact (value_mem A t z).mpr ⟨pick n, live n, eq⟩

theorem slot_branch_injective {P : Type} {A : P → Prop} {t : NameTree P}
    (small : CountablyBranching t) (pick : Nat → slots t)
    (live : ∀ n, A (labelAt t (pick n)))
    (distinct : Function.Injective (fun n => value A (childAt t (pick n)))) :
    Function.Injective (fun a : Branch => value A (slotBranchPresentation small pick a).val) := by
  intro a c equal
  funext n
  let z := value A (childAt t (pick n))
  have read (q : Branch) :
      z ∈ value A (slotBranchPresentation small pick q).val ↔ q n = true := by
    rw [slot_branch_membership small pick live]
    constructor
    · rintro ⟨j, bit, eq⟩
      exact distinct eq ▸ bit
    · intro bit
      exact ⟨n, bit, rfl⟩
  change value A (slotBranchPresentation small pick a).val =
    value A (slotBranchPresentation small pick c).val at equal
  have test : a n = true ↔ c n = true := by
    rw [← read a, ← read c, equal]
  cases ha : a n <;> cases hc : c n <;> simp [ha, hc] at test ⊢

theorem all_false_slot_branch {P : Type} (A : P → Prop) {t : NameTree P}
    (small : CountablyBranching t) (pick : Nat → slots t)
    (live : ∀ n, A (labelAt t (pick n))) :
    value A (slotBranchPresentation small pick (fun _ => false)).val = ∅ := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_, bit, _⟩ := (slot_branch_membership small pick live (fun _ => false) z).mp hz
    cases bit
  · intro hz
    exact (ZFSet.notMem_empty z hz).elim

/-!
### 16.153  No ambient power witness for an infinite value

**Theorem.** In the domain of countably branching
values, an infinite admitted input has no internal
power witness.

**Proof.** Take its distinct sequence of live slots and
form a branch subset for every binary branch. Each
subset has a countably branching name and is contained
in the input. If an admitted object passed the internal
power test, its members would include all those subsets.
Its member set is countable by Section 16.145. The
branch-to-member map is injective by Section 16.152,
contradicting the uncountability of the branch type.
The bound used here is on the members of an individual
proposed witness.
-/

theorem branching_ambient_no_power_at_infinite {P : Type} [Preorder P]
    {A : P → Prop} {t : NameTree P}
    (small : CountablyBranching t) (large : (value A t).toSet.Infinite) :
    let M := valueDomain A (branchingAmbient P)
    ¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z (value A t) := by
  let M := valueDomain A (branchingAmbient P)
  change ¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z (value A t)
  rintro ⟨u, hu, reads⟩
  obtain ⟨s, hs, rfl⟩ := hu
  let : Countable (value A s).toSet := countably_branching_value_members A hs
  obtain ⟨pick, live, distinct⟩ := infinite_value_distinct_live_slots large
  let member (a : Branch) : ZFSet.{0} := value A (slotBranchPresentation small pick a).val
  have accepts_branch (a : Branch) : member a ∈ value A s := by
    let name := slotBranchPresentation small pick a
    have admitted : member a ∈ M := ⟨name.val, name.property, rfl⟩
    have contained : containedIn M (member a) (value A t) := by
      intro z _ hz
      exact ZFSet.subset_def.mp (slot_branch_subset small pick live a) hz
    exact (reads _ admitted).mpr contained
  let send : Branch → (value A s).toSet := fun a => ⟨member a, accepts_branch a⟩
  have injective : Function.Injective send := by
    intro a c equal
    exact slot_branch_injective small pick live distinct (congrArg Subtype.val equal)
  exact branches_not_countable injective.countable

/-!
### 16.154  Exactly the finite inputs have power witnesses

**Theorem.** Fix the original output-and-reflection
roster and a common filter that meets every dense test.
An admitted input has an internal power witness if and
only if its external set of members is finite.

**Proof.** Suppose a witness exists at an infinite
input. Assign register zero the input name and register
one a name for the witness. The internal power test is
the truth of the power specification at that assignment.
By Section 16.148 the specification also holds in the
branching ambient domain with the same names. The
witness remains admitted there, which contradicts
Section 16.153. Conversely, the ambient powerset of
a finite admitted input already belongs to the original
roster by Section 16.110 and passes the internal test.
This also covers the empty input when it is admitted.
The finite direction only needs the filter laws, while
the reflection argument uses the stronger test family.
-/

theorem reflected_roster_power_iff_finite {P : Type} [Preorder P] [Encodable P]
    (p : P) (L : Nat → PresentedName P) {A : P → Prop}
    (all : RelativeGeneric A Set.univ) {t : NameTree P}
    (ht : t ∈ Set.range (outputReflectedRoster L)) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    (∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z (value A t)) ↔
      (value A t).toSet.Finite := by
  let T := Set.range (outputReflectedRoster L)
  let U := branchingAmbient P
  change (∃ u ∈ valueDomain A T, ∀ z ∈ valueDomain A T,
    z ∈ u ↔ containedIn (valueDomain A T) z (value A t)) ↔ _
  constructor
  · rintro ⟨u, hu, reads⟩
    by_contra large
    obtain ⟨s, hs, rfl⟩ := hu
    have sub : T ⊆ U := output_reflected_subset L
    have reflects := dense_reflection_of_direct (output_reflected_direct p L)
    have goodT := full_generic_uniform_truth all (output_reflected_children p L)
    have goodU := full_generic_uniform_truth all (branching_ambient_child_closed (P := P))
    let v : Nat → NameTree P := assign (fun _ => t) 1 s
    have inside : OnDomain T v := assign_domain (fun _ => ht) 1 hs
    have zero : (value A ∘ v) 0 = value A t := by simp [v, assign]
    have one : (value A ∘ v) 1 = value A s := by simp [v, assign]
    have small : TrueAt T A powerSpecF v := by
      apply (power_spec_read _ _).mpr
      rw [zero, one]
      exact reads
    have big := (reflected_value_truth sub reflects goodT goodU powerSpecF v inside).mp small
    have test := (power_spec_read _ _).mp big
    rw [zero, one] at test
    exact branching_ambient_no_power_at_infinite (sub ht) large ⟨_, ⟨s, sub hs, rfl⟩, test⟩
  · intro finite_input
    have admitted : value A t ∈ valueDomain A T := ⟨t, ht, rfl⟩
    obtain ⟨power, reads⟩ := output_reflected_finite_power p L all.1 _ admitted finite_input
    exact ⟨_, power, reads⟩

/-!
### 16.155  Exercise. Read finiteness from the successor rounds

**Problem.** In the setting of Section 16.154, show that
an input has some successor round containing names for
all its admitted subsets exactly when it is finite.
For an infinite input, prove that every successor
round misses an admitted subset of the input.

**Difficulty.** ★★★★★

**Conceptual hint.** The power witness is a bridge
between the round criterion and the finite member test.
The subsets in the conclusion are admitted by the
original roster.

**Strategy.** Compose Section 16.130 with the classification
in Section 16.154. For the infinite case, first rule out
the witness and then apply the gap direction again.

**Solution.** The filter meeting every dense test gives
uniform truth on the original roster by Section 16.148.
The bound on the successor rounds is equivalent to an
internal witness by Section 16.130. By Section 16.154
the witness is equivalent to external finiteness.
An infinite input consequently has no witness. The
gap form of Section 16.130 yields a missing admitted
subset for each round, without requiring the same
subset to work at all rounds.
-/

theorem reflected_roster_round_bound_iff_finite {P : Type} [Preorder P] [Encodable P]
    (p : P) (L : Nat → PresentedName P) {A : P → Prop}
    (all : RelativeGeneric A Set.univ) {t : NameTree P}
    (ht : t ∈ Set.range (outputReflectedRoster L)) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    (∃ k, ∀ z ∈ M, z ⊆ value A t → z ∈ valueDomain A (outputRoundRange L (k + 1))) ↔
      (value A t).toSet.Finite := by
  have good := full_generic_uniform_truth all (output_reflected_children p L)
  exact (roster_power_at_iff_round_bound p L all.1 good ht).symm.trans
    (reflected_roster_power_iff_finite p L all ht)

theorem reflected_roster_infinite_round_gaps {P : Type} [Preorder P] [Encodable P]
    (p : P) (L : Nat → PresentedName P) {A : P → Prop}
    (all : RelativeGeneric A Set.univ) {t : NameTree P}
    (ht : t ∈ Set.range (outputReflectedRoster L)) (large : (value A t).toSet.Infinite) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    ∀ k, ∃ z ∈ M, z ⊆ value A t ∧ z ∉ valueDomain A (outputRoundRange L (k + 1)) := by
  have good := full_generic_uniform_truth all (output_reflected_children p L)
  apply (roster_no_power_at_iff_round_gaps p L all.1 good ht).mp
  intro power
  exact large ((reflected_roster_power_iff_finite p L all ht).mp power)

end MathBooks.Forcing
