import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P]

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

end MathBooks.Forcing
