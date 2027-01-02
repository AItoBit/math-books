import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.243  Keep only supported names with admitted values

**Theorem.** Under the all-accepting predicate on the
natural numbers, let an input name have countable
support and value in a transitive domain M. There is
a countable child-closed support for it in which every
name has value belonging to M.

**Proof.** From any countable closed support keep the
names whose values belong to M. The restricted set is
countable by inclusion and still contains the input.
For an admitted name in the support, the original
closure supplies every child. Every child value belongs
to the parent value, since its label is accepted.
Transitivity therefore admits the child value, so the
restriction is closed under children.
-/

theorem name_support_restrict_to_domain {t : NameTree Nat} {M : Domain}
    (support : HasCountableNameSupport t) (tr : TransitiveDomain M)
    (ht : value (fun _ : Nat => True) t ∈ M) :
    ∃ S : Set (NameTree Nat), S.Countable ∧ ClosedNames S ∧ t ∈ S ∧
      ∀ s ∈ S, value (fun _ : Nat => True) s ∈ M := by
  let A : Nat → Prop := fun _ => True
  obtain ⟨S, small, closed, htS⟩ := support
  let U : Set (NameTree Nat) := {u | u ∈ S ∧ value A u ∈ M}
  refine ⟨U, small.mono (fun _ h => h.1), ?_, ⟨htS, ht⟩, fun _ h => h.2⟩
  intro u hu i
  have child_mem : value A (childAt u i) ∈ value A u :=
    (value_mem A u _).mpr ⟨i, trivial, rfl⟩
  exact ⟨closed u hu.1 i, tr _ hu.2 _ child_mem⟩

/-!
### 16.244  Assemble supports for countably many supplied children

**Lemma.** Suppose a sequence of names hits every
child of a parent and every name in the sequence has
countable support. The parent has countable support.

**Proof.** Choose a support for each listed name and
take their countable union. The union is closed under
children because each member lies in one of the
constituent supports. Every child of the parent is
listed, so the union contains all the children.
Insert the parent by Section 16.240. This proof uses
countability of the list and places no restriction on
how many slots repeat an already listed child.
-/

theorem name_support_from_child_list {X : Type} (t : NameTree X)
    (L : Nat → NameTree X) (cover : ∀ i : slots t, ∃ n, L n = childAt t i)
    (supports : ∀ n, HasCountableNameSupport (L n)) : HasCountableNameSupport t := by
  classical
  choose S counts closed member using supports
  let U : Set (NameTree X) := ⋃ n, S n
  have countU : U.Countable := Set.countable_iUnion counts
  have closedU : ClosedNames U := by
    intro u hu i
    obtain ⟨n, inS⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_iUnion.mpr ⟨n, closed n u inS i⟩
  have children : ∀ i : slots t, childAt t i ∈ U := by
    intro i
    obtain ⟨n, eq⟩ := cover i
    rw [← eq]
    exact Set.mem_iUnion.mpr ⟨n, member n⟩
  exact ⟨insert t U, countU.insert _, closed_names_insert_parent closedU t children,
    Set.mem_insert _ _⟩

/-!
### 16.245  Pair, union and trim preserve countable support

**Proposition.** The literal pair of supported inputs
has countable support. Likewise the literal union and
any semantic trim of a supported input have countable
support.

**Proof.** For a pair take the union of the two closed
supports. The Boolean slot chooses one of the admitted
inputs. For a union, each child of the union name is a
grandchild of the original input. Use closure twice in
its original support. A trim only reuses original
children, so one use of closure suffices. In all three
cases add the resulting root to the countable
closed family containing its children.
-/

theorem pair_tree_has_name_support {X : Type} (p : X) {s t : NameTree X}
    (hs : HasCountableNameSupport s) (ht : HasCountableNameSupport t) :
    HasCountableNameSupport (pairTree p s t) := by
  obtain ⟨S, countS, closeS, sS⟩ := hs
  obtain ⟨T, countT, closeT, tT⟩ := ht
  have closed : ClosedNames (S ∪ T) := by
    intro u hu i
    rcases hu with inS | inT
    · exact Or.inl (closeS u inS i)
    · exact Or.inr (closeT u inT i)
  have children : ∀ i : slots (pairTree p s t), childAt (pairTree p s t) i ∈ S ∪ T := by
    intro i
    change Bool at i
    cases i
    · exact Or.inr tT
    · exact Or.inl sS
  exact ⟨_, (countS.union countT).insert _,
    closed_names_insert_parent closed _ children, Set.mem_insert _ _⟩

theorem union_tree_has_name_support {P : Type} [Preorder P] {t : NameTree P}
    (ht : HasCountableNameSupport t) : HasCountableNameSupport (unionTree t) := by
  obtain ⟨S, countS, closed, inS⟩ := ht
  have children : ∀ i : slots (unionTree t), childAt (unionTree t) i ∈ S := by
    intro i
    change PathSlot t at i
    exact closed _ (closed t inS i.1) i.2.1
  exact ⟨_, countS.insert _, closed_names_insert_parent closed _ children, Set.mem_insert _ _⟩

theorem semantic_trim_has_name_support {t : NameTree Nat}
    (ht : HasCountableNameSupport t) (x : ZFSet.{0}) :
    HasCountableNameSupport (semanticTrimNat t x) := by
  obtain ⟨S, countS, closed, inS⟩ := ht
  have children : ∀ i : slots (semanticTrimNat t x), childAt (semanticTrimNat t x) i ∈ S := by
    intro i
    exact closed t inS i.1
  exact ⟨_, countS.insert _, closed_names_insert_parent closed _ children, Set.mem_insert _ _⟩

/-!
### 16.246  Power, search and output need only supported children

**Proposition.** The semantic Power template of a
supported input has countable support. The same holds
for a semantic search with a supported sequence of
supplied names. An original output tree also has
countable support if its witness family is already
countable and child-closed.

**Proof.** For Power list the trims of the input
at the prescribed values, one per natural number.
Section 16.245 supplies their supports. For search
list the supplied names themselves. Every eligible
slot uses one of those names at its second index.
In both cases Section 16.244 applies.

For the original output tree the child name is the
chosen witness of Section 10.62. Its specification
places it in the witness family. Attach the output
root to that family. The construction does not require
a change to the original witness choice.
-/

theorem semantic_power_has_name_support {t : NameTree Nat}
    (ht : HasCountableNameSupport t) (E : Nat → ZFSet.{0}) (p : Nat) :
    HasCountableNameSupport (semanticPowerNat E p t) := by
  apply name_support_from_child_list _ (fun n => semanticTrimNat t (E n))
  · intro j
    change Nat at j
    exact ⟨j, rfl⟩
  · intro j
    exact semantic_trim_has_name_support ht (E j)

theorem semantic_search_has_name_support (E : Nat → ZFSet.{0}) (L : Nat → NameTree Nat)
    (supports : ∀ n, HasCountableNameSupport (L n)) (x : ZFSet.{0}) :
    HasCountableNameSupport (semanticSearchNat E L x) := by
  apply name_support_from_child_list _ L _ supports
  intro j
  exact ⟨j.2.1, rfl⟩

theorem output_tree_has_name_support {P : Type} [Preorder P] {T : Set (NameTree P)}
    (small : T.Countable) (closed : ClosedNames T) (t : NameTree P)
    (f : Formula) (v : Nat → NameTree P) : HasCountableNameSupport (outputTree T t f v) := by
  have children : ∀ i : slots (outputTree T t f v), childAt (outputTree T t f v) i ∈ T := by
    intro i
    exact (picked i).1
  exact ⟨_, small.insert _, closed_names_insert_parent closed _ children, Set.mem_insert _ _⟩

/-!
### 16.247  The exact collector is supported exactly when its children are

**Theorem.** For a fixed natural number b, the literal
ordinal collector has countable support if and only if
each actual check name used at a slot has countable
support.

**Proof.** From a support of the collector, keep the same
set and change the distinguished member to the child
at slot n. For the converse use the actual children
as the listing required by Section 16.244. Each slot
is its own witness. Thus a bound on the number of copies
of a given subtree inside a check name is unnecessary.
-/

theorem literal_collector_support_iff (b : Nat) :
    HasCountableNameSupport (collectOrd b) ↔
      ∀ n : Nat, HasCountableNameSupport (checkName b (finiteOrd n)) := by
  constructor
  · intro h n
    obtain ⟨S, small, closed, root⟩ := h
    exact ⟨S, small, closed, closed (collectOrd b) root n⟩
  · intro supports
    apply name_support_from_child_list (collectOrd b) (fun n => checkName b (finiteOrd n))
    · intro i
      change Nat at i
      exact ⟨i, rfl⟩
    · exact supports

/-!
### 16.248  Exercise. Admit all literal collectors in a common support

**Problem.** Let M be transitive and contain the seeded
ordinal collector value. Assume that for each guard b
and every finite ordinal index n, the specified check
name has countable support. Construct one countable
child-closed family which contains every literal
collector and whose members all have their values in M
under the all-accepting predicate.

**Difficulty.** ★★★★

**Conceptual hint.** First solve the problem for one
guard. The value in M is the same at every guard.

**Strategy.** Combine Sections 16.243, 16.247 and
16.233 before taking the union over guards.

**Solution.** At guard b, Section 16.247 gives a support.
Section 16.233 identifies the evaluated collector with
the specified element of M. Section 16.243 then gives
an admitted support for that collector. Choose one such
support for each b. Their union is countable since the
guards are indexed by the natural numbers. The support
chosen at b puts that collector in the union. An
arbitrary member belongs to some constituent, so the
same constituent supplies both admission of its value
and the inclusion of each of its children in the union.
-/

theorem literal_collectors_common_admitted_support {M : Domain}
    (tr : TransitiveDomain M) (omega : collectedOmega ∈ M)
    (supports : ∀ b n : Nat, HasCountableNameSupport (checkName b (finiteOrd n))) :
    ∃ S : Set (NameTree Nat), S.Countable ∧ ClosedNames S ∧
      (∀ b : Nat, collectOrd b ∈ S) ∧ (∀ t ∈ S, value (fun _ : Nat => True) t ∈ M) := by
  have localFamily (b : Nat) :=
    name_support_restrict_to_domain ((literal_collector_support_iff b).mpr (supports b)) tr
      (show value (fun _ : Nat => True) (collectOrd b) ∈ M by
        rw [nat_collect_ord_value]
        exact omega)
  choose S small closed contains admitted using localFamily
  refine ⟨⋃ b, S b, Set.countable_iUnion small, ?_, ?_, ?_⟩
  · intro t h i
    obtain ⟨b, ht⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨b, closed b t ht i⟩
  · intro b
    exact Set.mem_iUnion.mpr ⟨b, contains b⟩
  · intro t h
    obtain ⟨b, ht⟩ := Set.mem_iUnion.mp h
    exact admitted b t ht

/-!
### 16.249  Schedule supported children without numbering slots

**Definition.** A supported name packages a tree with
evidence of countable support. Choose for each supported
name a sequence as in Section 16.241, and use its entries
as the child requests.

**Lemma.** Each request returns a supported name, and
every literal child occurs at some request index.

**Proof.** The chosen sequence either returns the original
name or returns a tree attached at an actual slot. In
the latter case take the original support with the
chosen child as its distinguished member. The coverage
statement is the second property of the chosen sequence.
In particular, choosing a sequence does not choose a
new representation for any child.
-/

abbrev SupportedName (X : Type) := { t : NameTree X // HasCountableNameSupport t }

noncomputable def supportedChildSequence {X : Type} (t : SupportedName X) :
    Nat → NameTree X :=
  Classical.choose (child_requests_from_countable_support t.property)

theorem supported_child_sequence_spec {X : Type} (t : SupportedName X) :
    (∀ n, supportedChildSequence t n = t.val ∨ Subname (supportedChildSequence t n) t.val) ∧
      ∀ i : slots t.val, ∃ n, supportedChildSequence t n = childAt t.val i :=
  Classical.choose_spec (child_requests_from_countable_support t.property)

noncomputable def supportedChild {X : Type} (t : SupportedName X) (n : Nat) :
    SupportedName X := by
  refine ⟨supportedChildSequence t n, ?_⟩
  rcases (supported_child_sequence_spec t).1 n with keep | ⟨i, child⟩
  · rw [keep]
    exact t.property
  · obtain ⟨S, small, closed, root⟩ := t.property
    rw [← child]
    exact ⟨S, small, closed, closed t.val root i⟩

/-!
### 16.250  A child request preserves value admission

**Lemma.** The supported child request preserves
admission to a transitive domain when all labels are
accepted.

**Proof.** In the retention case reuse the root's
admission. In the child case the slot is accepted, so
the child value belongs to the root value. Transitivity
then gives admission. The argument does not depend on
which sequence was chosen, beyond its two possible
kinds of response.
-/

theorem supported_child_value_admitted {M : Domain} (tr : TransitiveDomain M)
    (t : SupportedName Nat) (n : Nat)
    (ht : value (fun _ : Nat => True) t.val ∈ M) :
    value (fun _ : Nat => True) (supportedChild t n).val ∈ M := by
  change value (fun _ : Nat => True) (supportedChildSequence t n) ∈ M
  rcases (supported_child_sequence_spec t).1 n with keep | ⟨i, child⟩
  · rwa [keep]
  · have member : value (fun _ : Nat => True) (supportedChildSequence t n) ∈
        value (fun _ : Nat => True) t.val :=
      (value_mem (fun _ : Nat => True) t.val _).mpr ⟨i, trivial, congrArg _ child⟩
    exact tr _ ht _ member

/-!
### 16.251  Issue all local operations on supported inputs

**Definition.** Use the same seven operation tags
as in Section 16.220. Tag zero retains an input.
Tag one issues a supported child request. Tags two,
three, four and five build the literal union, pair,
trim and Power templates. Tag six, and every larger
tag, builds the literal search template using the fixed
reserved basis. The proofs of Sections 16.245–16.246
supply the support attached to these outputs.

**Theorem.** Under the same local closure and
first-range hypotheses as in Section 16.234, all the
new requests preserve admission to the source.

**Proof.** Use membership of the input value for
retention and Section 16.250 for the child. Pair and
union evaluate to the two ambient operations. Trim
evaluates to an intersection with the supplied source
entry. The range of the fixed reserved sequence still
equals the source, so its Power template has admitted
value. The final case uses admission of the first-hit
range for the same reserved basis. The cases concerning
values use the same literal templates as Section
16.234 and do not require new semantic hypotheses.
-/

noncomputable def supportRequest (E : Nat → ZFSet.{0})
    (L : Nat → SupportedName Nat) : LocalRequest Nat → SupportedName Nat
  | (0, _, j, _) => L j
  | (1, _, j, k) => supportedChild (L j) k
  | (2, _, j, _) => ⟨unionTree (L j).val, union_tree_has_name_support (L j).property⟩
  | (3, b, j, k) => ⟨pairTree b (L j).val (L k).val,
      pair_tree_has_name_support b (L j).property (L k).property⟩
  | (4, _, j, k) => ⟨semanticTrimNat (L j).val (E k),
      semantic_trim_has_name_support (L j).property (E k)⟩
  | (5, b, j, _) => ⟨semanticPowerNat (reservedValues E) b (L j).val,
      semantic_power_has_name_support (L j).property (reservedValues E) b⟩
  | (_ + 6, _, j, _) => ⟨semanticSearchNat (reservedValues E) (reservedBasis E)
      (value (fun _ : Nat => True) (L j).val), semantic_search_has_name_support _ _
      (fun i => countably_branching_has_name_support
        (coded_membership_countably_branching E 0 (reservedIndex i)))
      (value (fun _ : Nat => True) (L j).val)⟩

theorem support_request_value_inside (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (L : Nat → SupportedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (L i).val ∈ Set.range E)
    (request : LocalRequest Nat) :
    value (fun _ : Nat => True) (supportRequest E L request).val ∈ Set.range E := by
  rcases request with ⟨tag, b, j, k⟩
  match tag with
  | 0 => exact live j
  | 1 => exact supported_child_value_admitted tr _ k (live j)
  | 2 =>
    change value (fun _ : Nat => True) (unionTree (L j).val) ∈ Set.range E
    rw [union_value nat_all_conditions_generic.1]
    exact ambient_union_admitted tr unions (live j)
  | 3 =>
    change value (fun _ : Nat => True) (pairTree b (L j).val (L k).val) ∈ Set.range E
    rw [pair_value (A := fun _ : Nat => True) trivial]
    exact ambient_pair_admitted tr pairs (live j) (live k)
  | 4 =>
    change value (fun _ : Nat => True) (semanticTrimNat (L j).val (E k)) ∈ Set.range E
    rw [nat_semantic_trim_value]
    exact intersections _ (live j) _ ⟨k, rfl⟩
  | 5 =>
    change value (fun _ : Nat => True)
      (semanticPowerNat (reservedValues E) b (L j).val) ∈ Set.range E
    have same := reserved_values_range E
    have result := nat_semantic_power_inside (reservedValues E)
      (by rwa [same]) (by rwa [same]) (by rwa [same]) b (L j).val
      (by rw [same]; exact live j)
    rwa [same] at result
  | n + 6 => exact reserved_search_value_admitted E tr search (live j)

/-!
### 16.252  Close stages by encoding supported requests

**Definition.** Interleave the coded membership names
with the supplied supported names at stage zero. The
coded names have countable support by Section 16.240.
At a successor, decode the proposed request. An
invalid code retains entry zero of the previous stage.
A valid code issues the specified operation from
Section 16.251.

**Lemma.** Each request appears at its encoded index
at the next stage. Every earlier name can be retained
at every later stage.

**Proof.** The encoding followed by decoding recovers
the request. For retention use induction on the stage
inequality. Equality keeps the original index. At a
successor first recover an index at the previous stage
and then issue tag zero at its encoded index.
-/

noncomputable def supportSeed (E : Nat → ZFSet.{0})
    (extra : Nat → SupportedName Nat) (i : Nat) : SupportedName Nat :=
  if i % 2 = 0 then ⟨codedMembershipName E 0 (i / 2),
    countably_branching_has_name_support (coded_membership_countably_branching E 0 (i / 2))⟩
  else extra (i / 2)

theorem support_seed_even (E : Nat → ZFSet.{0}) (extra : Nat → SupportedName Nat)
    (i : Nat) : (supportSeed E extra (2 * i)).val = codedMembershipName E 0 i := by
  have even : (2 * i) % 2 = 0 := by omega
  have index : (2 * i) / 2 = i := by omega
  simp only [supportSeed, ite_true, even, index]

theorem support_seed_odd (E : Nat → ZFSet.{0}) (extra : Nat → SupportedName Nat)
    (i : Nat) : supportSeed E extra (2 * i + 1) = extra i := by
  have odd : (2 * i + 1) % 2 ≠ 0 := by omega
  have index : (2 * i + 1) / 2 = i := by omega
  simp only [supportSeed, ite_false, odd, index]

noncomputable def supportStage (E : Nat → ZFSet.{0})
    (extra : Nat → SupportedName Nat) : Nat → Nat → SupportedName Nat
  | 0 => supportSeed E extra
  | k + 1 => fun n =>
    match Encodable.decode n with
    | none => supportStage E extra k 0
    | some request => supportRequest E (supportStage E extra k) request

theorem support_stage_request (E : Nat → ZFSet.{0}) (extra : Nat → SupportedName Nat)
    (k : Nat) (request : LocalRequest Nat) :
    supportStage E extra (k + 1) (Encodable.encode request) =
      supportRequest E (supportStage E extra k) request := by
  simp only [supportStage, Encodable.encodek]

theorem support_stage_keeps (E : Nat → ZFSet.{0}) (extra : Nat → SupportedName Nat)
    {k l : Nat} (h : k ≤ l) (i : Nat) :
    ∃ j, supportStage E extra l j = supportStage E extra k i := by
  induction h with
  | refl => exact ⟨i, rfl⟩
  | @step l _ ih =>
    obtain ⟨j, eq⟩ := ih
    let request : LocalRequest Nat := (0, 0, j, 0)
    refine ⟨Encodable.encode request, ?_⟩
    rw [support_stage_request]
    exact eq

/-!
### 16.253  Every supported stage has values in the source

**Theorem.** Under the local source and first-range
hypotheses of Section 16.251, if the additional seeds
have admitted values, every supported stage entry
has admitted value.

**Proof.** At stage zero the even entries read off
members of the source range by the coded membership
calculation. The odd entries use the seed assumption.
At a successor the previous stage gives admission for
each input. Failed decoding uses its zero entry and
successful decoding uses the request theorem. The
induction quantifies over every index so the hypothesis
applies simultaneously to both inputs of a pair.
-/

theorem support_stage_admitted (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (extra : Nat → SupportedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (extra i).val ∈ Set.range E)
    (k i : Nat) :
    value (fun _ : Nat => True) (supportStage E extra k i).val ∈ Set.range E := by
  induction k generalizing i with
  | zero =>
    simp only [supportStage, supportSeed]
    split
    · change value (fun _ : Nat => True) (codedMembershipName E 0 (i / 2)) ∈ Set.range E
      rw [coded_membership_value E tr trivial]
      exact ⟨i / 2, rfl⟩
    · exact live _
  | succ k ih =>
    cases row : (Encodable.decode i : Option (LocalRequest Nat)) with
    | none => simpa only [supportStage, row] using ih 0
    | some request =>
      simp only [supportStage, row]
      exact support_request_value_inside E tr pairs unions intersections powers search _ ih request

/-!
### 16.254  Exercise. Read the supported stages as one roster

**Problem.** Suppose the additional supported seeds
have admitted values and the hypotheses of Section
16.253 hold. Use the fixed reservation of first
occurrences to form a sequence of names whose value
domain is the source. Show that it contains the
additional seeds literally, and that its range is
closed under direct children.

**Difficulty.** ★★★★★

**Conceptual hint.** Use the reserved even positions
for values and the proposed odd positions for names.

**Strategy.** Show that every retained name comes
from a stage, including the fallback coded names.
For a child use Section 16.249 to find a request
index, then retain the result of that successor.

**Solution.** Apply the reservation rule of Section
16.215 to the sequence of supported stages with the
support proofs erased from its entries. The earlier
value-domain lemma gives precisely the source range.
The odd entries of stage zero retain the extra seeds
by the admission hypothesis. An element of the roster
either comes from an admitted proposal or is a coded
basis name. The latter already appears at an even
index of stage zero. For a child of a roster member,
choose such a stage occurrence of the parent. The
sequence for that parent contains the literal child.
Encode its request as a successor entry. Section 16.253
admits its value and the reservation rule keeps it in
the final roster. This proves closure using one fixed
sequence, including the case of repeated slots.
-/

noncomputable def supportRoster (E : Nat → ZFSet.{0})
    (extra : Nat → SupportedName Nat) : Nat → NameTree Nat :=
  reservedRoster E (fun k i => (supportStage E extra k i).val)

theorem support_roster_has_stage (E : Nat → ZFSet.{0})
    (extra : Nat → SupportedName Nat) {t : NameTree Nat}
    (ht : t ∈ Set.range (supportRoster E extra)) :
    ∃ k i, (supportStage E extra k i).val = t := by
  obtain ⟨j, rfl⟩ := ht
  unfold supportRoster reservedRoster
  split
  · exact ⟨0, 2 * reservedIndex j, support_seed_even E extra _⟩
  · dsimp only
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨0, 2 * reservedIndex j, support_seed_even E extra _⟩

theorem support_roster_contains_extra (E : Nat → ZFSet.{0})
    (extra : Nat → SupportedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (extra i).val ∈ Set.range E) (i : Nat) :
    (extra i).val ∈ Set.range (supportRoster E extra) := by
  have eq : supportStage E extra 0 (2 * i + 1) = extra i := support_seed_odd E extra i
  rw [← eq]
  apply reserved_roster_retains E _ 0 (2 * i + 1)
  change value (fun _ : Nat => True) (supportStage E extra 0 (2 * i + 1)).val ∈ Set.range E
  rw [eq]
  exact live i

theorem support_roster_request_present (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (extra : Nat → SupportedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (extra i).val ∈ Set.range E)
    (k : Nat) (r : LocalRequest Nat) :
    (supportRequest E (supportStage E extra k) r).val ∈ Set.range (supportRoster E extra) := by
  rw [← support_stage_request]
  exact reserved_roster_retains E _ _ _
    (support_stage_admitted E tr pairs unions intersections powers search extra live _ _)

theorem support_roster_domain_and_children (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (extra : Nat → SupportedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (extra i).val ∈ Set.range E) :
    valueDomain (fun _ : Nat => True) (Set.range (supportRoster E extra)) = Set.range E ∧
      (∀ i, (extra i).val ∈ Set.range (supportRoster E extra)) ∧
      ClosedNames (Set.range (supportRoster E extra)) := by
  refine ⟨reserved_roster_domain E _ tr, support_roster_contains_extra E extra live, ?_⟩
  intro t ht slot
  obtain ⟨k, i, rfl⟩ := support_roster_has_stage E extra ht
  obtain ⟨n, names⟩ := (supported_child_sequence_spec (supportStage E extra k i)).2 slot
  have req := support_roster_request_present E tr pairs unions intersections powers search extra live
    k (1, 0, i, n)
  change supportedChildSequence (supportStage E extra k i) n ∈ Set.range (supportRoster E extra) at req
  rwa [names] at req

/-!
### 16.255  Realize the fixed templates on the supported roster

**Theorem.** Under the hypotheses of Section 16.254,
the same supported roster contains the literal pair,
union, Power, search and trim outputs formed from its
own names.

**Proof.** Each name in the roster occurs at some
stage. For a pair, retain both names up to the maximum
of their stages and issue the binary request there.
A union takes only the stage of its input. Power uses
the value sequence of the actual roster, which is the
fixed reserved sequence by the reservation theorem.
Search uses the coded basis at first occurrences, so
the equality in Section 16.216 identifies the actual
search tree with the requested template, including its
tags and its chosen children. For trim, the value-domain
calculation supplies an index in E for the second
input's value. This index selects the exact trim.
-/

theorem support_roster_templates (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (extra : Nat → SupportedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (extra i).val ∈ Set.range E) :
    PairClosed (Set.range (supportRoster E extra)) ∧
      (∀ t ∈ Set.range (supportRoster E extra), unionTree t ∈ Set.range (supportRoster E extra)) ∧
      PowerClosed (supportRoster E extra) ∧ SearchClosed (supportRoster E extra) ∧
      (∀ t ∈ Set.range (supportRoster E extra), ∀ s ∈ Set.range (supportRoster E extra),
        trimTree (Set.range (supportRoster E extra)) t s ∈ Set.range (supportRoster E extra)) := by
  have request := support_roster_request_present E tr pairs unions intersections powers search extra live
  obtain ⟨domain, _, closed⟩ :=
    support_roster_domain_and_children E tr pairs unions intersections powers search extra live
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p s hs t ht
    obtain ⟨k, i, si⟩ := support_roster_has_stage E extra hs
    obtain ⟨l, j, tj⟩ := support_roster_has_stage E extra ht
    obtain ⟨u, su⟩ := support_stage_keeps E extra (le_max_left k l) i
    obtain ⟨v, tv⟩ := support_stage_keeps E extra (le_max_right k l) j
    rw [← (congrArg Subtype.val su).trans si, ← (congrArg Subtype.val tv).trans tj]
    exact request (max k l) (3, p, u, v)
  · intro t ht
    obtain ⟨k, i, rfl⟩ := support_roster_has_stage E extra ht
    exact request k (2, 0, i, 0)
  · intro p t ht
    obtain ⟨k, i, rfl⟩ := support_roster_has_stage E extra ht
    rw [nat_power_presentation]
    have seq : value (fun _ : Nat => True) ∘ supportRoster E extra = reservedValues E :=
      funext (reserved_roster_value E _ tr)
    rw [seq]
    exact request k (5, p, i, 0)
  · intro t ht
    rw [show selectTree (supportRoster E extra) t =
        semanticSearchNat (reservedValues E) (reservedBasis E) (value (fun _ : Nat => True) t) from
        reserved_literal_search E _ tr closed ht]
    obtain ⟨k, i, rfl⟩ := support_roster_has_stage E extra ht
    exact request k (6, 0, i, 0)
  · intro t ht s hs
    obtain ⟨k, i, rfl⟩ := support_roster_has_stage E extra ht
    have inside : value (fun _ : Nat => True) s ∈ Set.range E := by
      rw [← domain]
      exact ⟨s, hs, rfl⟩
    obtain ⟨n, read⟩ := inside
    rw [nat_trim_presentation, ← read]
    exact request k (4, 0, i, n)

/-!
### 16.256  Exercise. Obtain FixedClosure using only support of collector children

**Problem.** Assume the source hypotheses of Section
16.253, admission of the seeded ordinal collector value,
countable support of the actual check children at
every guard, and Separation on the source. Find a
roster with the exact source value domain, FixedClosure,
and literal cut closure.

**Difficulty.** ★★★★★

**Conceptual hint.** Use the exact collector itself as
a seed. A proof of countable support suffices to add it.

**Strategy.** Apply Sections 16.247 and 16.233 before
using the roster and its literal templates. Transfer
Separation along the equality of domains and use
Section 16.200 for each cut.

**Solution.** At every guard the child support theorem
gives countable support for the literal collector, and
its value is the admitted ordinal collector value.
Use these trees as the extra seeds. Section 16.254
gives the exact domain, inclusion of the collector
family, and child closure. Section 16.255 supplies
the other closure clauses involving fixed templates.
Transfer Separation to the evaluated domain using its
equality with the source. Section 16.200 then gives
literal cuts. The stage construction also accepts a supported seed
with uncountably many copies of one subname whenever
its value is admitted, as suggested by Section 16.242.
The argument requires first-range admission and
leaves open closure under the original output tree
when its witness family changes with the roster.
-/

theorem literal_collectors_supported_fixed_closure (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (omegaInside : collectedOmega ∈ Set.range E)
    (childSupport : ∀ b n : Nat, HasCountableNameSupport (checkName b (finiteOrd n)))
    (separation : SeparationScheme (Set.range E)) :
    ∃ L : Nat → NameTree Nat, valueDomain (fun _ : Nat => True) (Set.range L) = Set.range E ∧
      FixedClosure L ∧ CutClosed (Set.range L) := by
  let extra : Nat → SupportedName Nat := fun b =>
    ⟨collectOrd b, (literal_collector_support_iff b).mpr (childSupport b)⟩
  have live i : value (fun _ : Nat => True) (extra i).val ∈ Set.range E := by
    change value (fun _ : Nat => True) (collectOrd i) ∈ Set.range E
    rwa [nat_collect_ord_value]
  obtain ⟨domain, seeds, closed⟩ :=
    support_roster_domain_and_children E tr pairs unions intersections powers search extra live
  obtain ⟨pairs, unions, powers, searches, trims⟩ :=
    support_roster_templates E tr pairs unions intersections powers search extra live
  have separates : SeparationScheme
      (valueDomain (fun _ : Nat => True) (Set.range (supportRoster E extra))) := by
    rwa [domain]
  exact ⟨supportRoster E extra, domain,
    ⟨closed, pairs, unions, powers, seeds, searches⟩,
    nat_cut_closed_of_trim_and_separation _ closed trims separates⟩

end MathBooks.Forcing
