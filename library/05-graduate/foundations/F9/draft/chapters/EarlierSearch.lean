import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P]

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

end MathBooks.Forcing
