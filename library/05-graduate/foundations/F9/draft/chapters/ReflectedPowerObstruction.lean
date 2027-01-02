import MathBooks.Forcing
import Mathlib.Data.Set.Countable

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.145  Count the members of an ambient value

The roster is countable because it has an external list.
The ambient collection of countably branching names uses
a different bound. It can contain many names. Nevertheless,
every individual value has at most countably many members.

**Lemma.** A countably branching name has a countable set
of members under any selection of labels. The ambient
value domain of all such names is transitive.

**Proof.** Restrict the root slots to the accepted labels.
The restriction is countable because the root slots are
countable. Map each restricted slot to its child's value.
Section 6.22 reads membership as the range of this map:
an accepted slot gives a member, and every member has
such a slot. The countable range is the set of members.
For transitivity, the child of a countably branching
name again has a branching certificate, so the same
membership test supplies an admitted name for each member.
The argument includes a leaf, whose accepted slot type
and range are both empty.
-/

theorem countably_branching_value_members {P : Type} (A : P → Prop)
    {t : NameTree P} (small : CountablyBranching t) :
    Countable (value A t).toSet := by
  let : Countable (slots t) := countably_branching_slots small
  let read : {i : slots t // A (labelAt t i)} → ZFSet.{0} :=
    fun i => value A (childAt t i.val)
  have range_eq : (value A t).toSet = Set.range read := by
    ext z
    change z ∈ value A t ↔ z ∈ Set.range read
    constructor
    · intro hz
      obtain ⟨i, live, eq⟩ := (value_mem A t z).mp hz
      exact ⟨⟨i, live⟩, eq⟩
    · rintro ⟨⟨i, live⟩, eq⟩
      exact (value_mem A t z).mpr ⟨i, live, eq⟩
  rw [range_eq]
  exact Set.countable_range read

theorem branching_ambient_child_closed {P : Type} [Preorder P] :
    ClosedNames (branchingAmbient P) := by
  intro t ht i
  exact countably_branching_child ht i

theorem branching_ambient_transitive {P : Type} [Preorder P] (A : P → Prop) :
    TransitiveDomain (valueDomain A (branchingAmbient P)) :=
  domain_transitive branching_ambient_child_closed A

/-!
### 16.146  Every branch gives an ambient subset

The bound in Section 16.145 applies to the members of
one object. It places no countability bound on the number
of ambient subsets of the ordinal collector.

**Definition.** For a branch a and label b, take as slots
the natural numbers n for which a(n) is true. At slot n
put the indexed name for the nth finite ordinal and
give it label b.

**Lemma.** This name is countably branching. If b is
accepted, its value is the branch subset of the collector
at b. In particular all these subsets are ambient values.

**Proof.** Every slot is a natural number with a Boolean
test, and each child has a countably branching certificate.
Read any member of the value at an accepted slot. The
child evaluates to the finite ordinal at that index. It
belongs to the collector, and the slot test selects it for
the branch subset. Conversely, membership of the branch
subset supplies the finite ordinal and the true bit.
Choose that slot. It carries the accepted label and gives
the stated member.
-/

noncomputable def branchPresentedName {P : Type} (b : P) (a : Branch) :
    PresentedName P := by
  let I := {n : Nat // a n = true}
  refine ⟨guarded (fun _ : I => b) (fun n => indexedOrdinal b n.val), ?_⟩
  exact .node (inferInstanceAs (Countable I)) (fun n => indexedOrdinal_countably_branching b n.val)

theorem branch_presented_name_value {P : Type} {A : P → Prop}
    {b : P} (hb : A b) (a : Branch) :
    value A (branchPresentedName b a).val = branchSubset (value A (indexedCollector b)) a := by
  apply ZFSet.ext
  intro z
  rw [value_mem]
  change (∃ i : {n : Nat // a n = true},
    A b ∧ value A (indexedOrdinal b i.val) = z) ↔ _
  rw [branchSubset, ZFSet.mem_sep]
  constructor
  · rintro ⟨⟨n, bit⟩, _, eq⟩
    have e := (indexedOrdinal_value hb n).symm.trans eq
    refine ⟨?_, n, e, bit⟩
    rw [indexedCollector_value hb]
    exact (collectOrd_mem hb z).mpr ⟨n, e⟩
  · rintro ⟨_, n, eq, bit⟩
    exact ⟨⟨n, bit⟩, hb, (indexedOrdinal_value hb n).trans eq⟩

/-!
### 16.147  The ambient collector has no power witness

**Theorem.** For every accepted label, its indexed
collector has no internal power witness in the value
domain of the countably branching names.

**Proof.** Suppose a proposed witness is an ambient value.
By Section 16.145 its member type is countable. Assign
to each branch its subset from Section 16.146. The subset
is admitted and is contained in the collector, so the
internal witness test places it among the members of the
proposed witness. Section 16.115 makes the map injective:
two different branches differ at a finite ordinal. The
branch type is uncountable by Section 12.19. It cannot
inject into the countable member type. This argument
counts the members of the proposed witness while allowing
the whole ambient domain to be uncountable.
-/

theorem branching_ambient_no_collector_power {P : Type} [Preorder P]
    {A : P → Prop} {b : P} (hb : A b) :
    let M := valueDomain A (branchingAmbient P)
    let x := value A (indexedCollector b)
    ¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x := by
  let M := valueDomain A (branchingAmbient P)
  let x := value A (indexedCollector b)
  change ¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x
  rintro ⟨u, hu, reads⟩
  obtain ⟨t, small, rfl⟩ := hu
  let : Countable (value A t).toSet := countably_branching_value_members A small
  have inductive_x : InductiveObject x := by
    change InductiveObject (value A (indexedCollector b))
    rw [indexedCollector_value hb]
    exact collectOrd_inductive hb
  have accepts_branch (a : Branch) : branchSubset x a ∈ value A t := by
    have admitted : branchSubset x a ∈ M :=
      ⟨(branchPresentedName b a).val, (branchPresentedName b a).property,
        branch_presented_name_value hb a⟩
    have contained : containedIn M (branchSubset x a) x := by
      intro z _ hz
      exact ZFSet.subset_def.mp (branch_subset_of x a) hz
    exact (reads _ admitted).mpr contained
  let send : Branch → (value A t).toSet :=
    fun a => ⟨branchSubset x a, accepts_branch a⟩
  have injective : Function.Injective send := by
    intro a c eq
    exact branch_subset_injective inductive_x (congrArg Subtype.val eq)
  exact branches_not_countable injective.countable

/-!
### 16.148  Translate reflection into truth of formulas

Fix a filter meeting every dense set of conditions.
Such a filter is available in orders with a least
condition, for example the natural numbers in their
usual order. This hypothesis lets us compare formula
truth on the roster and on the entire branching ambient
domain with the same selected labels.

**Lemma.** Every child-closed name collection has
uniform truth for this filter.

**Proof.** The filter meets the atomic tests by restricting
its test family. Section 16.28 uses the stronger family to
prepare arbitrary formulas. Apply the truth theorem to
each admitted assignment.

**Theorem.** If the smaller roster densely reflects
witnesses from the larger name collection, then every
formula with parameters from the roster has the same
value-domain truth on both sides.

**Proof.** Translate the first truth claim into a condition
in the common filter that forces the formula. Section
16.73 preserves the forcing test with the same condition
and assignment. Translate back using uniform truth for
the other side. The reverse implication uses the same
equivalence in the opposite direction.
-/

theorem full_generic_uniform_truth {P : Type} [Preorder P]
    {A : P → Prop} (all : RelativeGeneric A Set.univ)
    {T : Set (NameTree P)} (closed : ClosedNames T) : UniformTruth T A := by
  intro f v hv
  exact formula_truth closed (shrink_family all (Set.subset_univ (AtomicTests T)))
    hv (full_preparation all T f v)

theorem reflected_value_truth {P : Type} [Preorder P]
    {A : P → Prop} {T U : Set (NameTree P)}
    (sub : T ⊆ U) (reflects : DenseWitnessReflection T U)
    (small : UniformTruth T A) (large : UniformTruth U A)
    (f : Formula) (v : Nat → NameTree P) (hv : OnDomain T v) :
    TrueAt T A f v ↔ TrueAt U A f v := by
  have agrees := (dense_reflection_iff_forcing_agrees sub).mp reflects
  have inside : OnDomain U v := fun j => sub (hv j)
  constructor
  · intro read
    obtain ⟨p, hp, test⟩ := (small f v hv).mpr read
    exact (large f v inside).mp ⟨p, hp, (agrees f v hv p).mp test⟩
  · intro read
    obtain ⟨p, hp, test⟩ := (large f v inside).mpr read
    exact (small f v hv).mp ⟨p, hp, (agrees f v hv p).mpr test⟩

/-!
### 16.149  The original roster also lacks a witness

**Theorem.** In the original output-and-reflection roster,
use any filter meeting every dense set and any accepted
label. The indexed ordinal collector has no internal
power witness.

**Proof.** Both the collector and any proposed witness
have names in the roster. Begin with the collector name
in every register, then put the alleged witness at
register one. Register zero remains the collector.
By Section 10.42, the witness test is the truth of
the power specification under that assignment. The
roster reflects witnesses from the branching ambient
collection by Section 16.89. Section 16.148 transports the
specification to its value domain. The witness is also
admitted there, so Section 16.147 supplies a contradiction.
This uses the original roster at every step. The extra
diagonal names from Section 16.141 are unnecessary here.
-/

theorem output_reflected_no_collector_power {P : Type} [Preorder P] [Encodable P]
    (p : P) (L : Nat → PresentedName P) {A : P → Prop}
    (all : RelativeGeneric A Set.univ) {b : P} (hb : A b) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    let x := value A (indexedCollector b)
    ¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x := by
  let T := Set.range (outputReflectedRoster L)
  let U := branchingAmbient P
  let x := value A (indexedCollector b)
  change ¬ ∃ u ∈ valueDomain A T, ∀ z ∈ valueDomain A T,
    z ∈ u ↔ containedIn (valueDomain A T) z x
  rintro ⟨u, hu, reads⟩
  obtain ⟨s, hs, rfl⟩ := hu
  have sub : T ⊆ U := output_reflected_subset L
  have reflects : DenseWitnessReflection T U :=
    dense_reflection_of_direct (output_reflected_direct p L)
  have goodT := full_generic_uniform_truth all (output_reflected_children p L)
  have goodU := full_generic_uniform_truth all (branching_ambient_child_closed (P := P))
  have collector : indexedCollector b ∈ T := (output_reflected_local_names p L).2.2 b
  let v : Nat → NameTree P := assign (fun _ => indexedCollector b) 1 s
  have inside : OnDomain T v := assign_domain (fun _ => collector) 1 hs
  have zero : (value A ∘ v) 0 = x := by simp [v, assign, x]
  have one : (value A ∘ v) 1 = value A s := by simp [v, assign]
  have small : TrueAt T A powerSpecF v := by
    apply (power_spec_read _ _).mpr
    rw [zero, one]
    exact reads
  have big := (reflected_value_truth sub reflects goodT goodU powerSpecF v inside).mp small
  have test := (power_spec_read _ _).mp big
  rw [zero, one] at test
  exact branching_ambient_no_collector_power hb ⟨_, ⟨s, sub hs, rfl⟩, test⟩

/-!
### 16.150  Exercise. Every successor round misses a subset

**Problem.** Take the natural numbers in their usual
order, accept every condition and use any seed list.
Prove that the value domain of the original roster
realizes the fragment of Section 16.102. At the indexed
collector with label zero, prove there is an admitted
subset missing from each specified successor round.

**Difficulty.** ★★★★★

**Conceptual hint.** At the least condition every dense
set is reached. Use the same filter for truth on the
roster and the ambient domain.

**Strategy.** Read the forced fragment at condition zero
via uniform truth. For the missing subsets, use the
reverse step from a purported round bound to a power
witness in Section 16.129.

**Solution.** Zero refines every pair of conditions, so
accepting the whole order gives a filter. A dense set
supplies a refinement at zero, and this condition is
accepted. The resulting filter gives uniform truth by
Section 16.148. Apply the joint forcing theorem of
Section 16.102 at zero. The roster is nonempty since
it has an entry at index zero. Thus its value domain
realizes the fragment. Section 16.149 excludes the power
witness at the indexed collector. The collector has a name
in the roster, so Section 16.130 gives an admitted subset
missing from each successor round. The chosen subset
can depend on the round.
-/

theorem nat_all_conditions_generic :
    RelativeGeneric (fun _ : Nat => True) Set.univ := by
  refine ⟨⟨⟨0, trivial⟩, fun _ _ _ _ => trivial, ?_⟩, ?_⟩
  · intro p q _ _
    exact ⟨0, trivial, Nat.zero_le p, Nat.zero_le q⟩
  · intro U _ dense
    obtain ⟨q, hq, _⟩ := dense 0
    exact ⟨q, trivial, hq⟩

theorem original_nat_roster_has_round_gaps (L : Nat → PresentedName Nat) :
    let A : Nat → Prop := fun _ => True
    let T := Set.range (outputReflectedRoster L)
    let M := valueDomain A T
    let x := value A (indexedCollector (0 : Nat))
    Realizes M (RosterFixedPart ∪ SchemaPart) ∧
      ∀ k, ∃ z ∈ M, z ⊆ x ∧ z ∉ valueDomain A (outputRoundRange L (k + 1)) := by
  let A : Nat → Prop := fun _ => True
  let T := Set.range (outputReflectedRoster L)
  have good : UniformTruth T A :=
    full_generic_uniform_truth nat_all_conditions_generic (output_reflected_children 0 L)
  have ne : T.Nonempty := ⟨outputReflectedRoster L 0, 0, rfl⟩
  have collector : indexedCollector (0 : Nat) ∈ T :=
    (output_reflected_local_names 0 L).2.2 0
  refine ⟨realized_at ne (output_reflected_forces_theory 0 L) good trivial, ?_⟩
  exact (roster_no_power_at_iff_round_gaps 0 L nat_all_conditions_generic.1 good collector).mp
    (output_reflected_no_collector_power 0 L nat_all_conditions_generic (b := 0) trivial)

end MathBooks.Forcing
