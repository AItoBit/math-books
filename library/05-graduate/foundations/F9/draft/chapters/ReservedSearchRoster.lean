import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.214  Reserve the first occurrence of every value

**Definition.** At position 2n prescribe the source
value E(n). At an odd position read the first coordinate
of the unpairing of its half. The remaining coordinate
is available for coding a stage and an entry.

**Lemma.** The prescribed sequence has the same range
as E, and every odd position has an earlier position
with the same value.

**Proof.** Each index reads a source value. For the
reverse inclusion use its even position. For odd j,
write j = 2q + 1 and n for the first coordinate of
the unpairing of q. The pairing inequality gives
n ≤ q. Hence 2n < j, and at 2n the prescribed value
is again E(n). Thus every first occurrence lies at an
even position.
-/

def reservedIndex (j : Nat) : Nat :=
  if j % 2 = 0 then j / 2 else (Nat.unpair (j / 2)).1

def reservedValues (E : Nat → ZFSet.{0}) (j : Nat) : ZFSet.{0} :=
  E (reservedIndex j)

theorem reserved_index_even (n : Nat) : reservedIndex (2 * n) = n := by
  have parity : (2 * n) % 2 = 0 := by omega
  have half : (2 * n) / 2 = n := by omega
  simp only [reservedIndex, parity, ite_true, half]

theorem reserved_values_range (E : Nat → ZFSet.{0}) :
    Set.range (reservedValues E) = Set.range E := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨reservedIndex i, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨2 * n, congrArg E (reserved_index_even n)⟩

theorem reserved_first_is_even (E : Nat → ZFSet.{0}) {j : Nat}
    (first : FirstOccurrence (reservedValues E) j) : j % 2 = 0 := by
  by_contra odd
  let n := (Nat.unpair (j / 2)).1
  have le : n ≤ j / 2 := Nat.unpair_left_le _
  have lt : 2 * n < j := by omega
  apply first (2 * n) lt
  change E (reservedIndex (2 * n)) = E (reservedIndex j)
  rw [reserved_index_even, reservedIndex, ite_eq_right odd]

/-!
### 16.215  Place generated names only at unreserved positions

**Definition.** The code for a proposal with source
index n, stage k and entry i is twice the code of
the nested pair (n, (k, i)) plus one. At every even
position keep the original coded presentation. At an
odd position use the proposed tree exactly when it
has the prescribed value. Otherwise use the original
presentation there as well.

**Lemma.** Every position has its prescribed value,
and at a first occurrence the name is the original
coded presentation.

**Proof.** At an even position use coded evaluation.
At an odd position either the admission test succeeds,
or coded evaluation applies to the fallback. Section
16.214 puts a first occurrence in the even case.

**Lemma.** Every stage entry whose value is in the
source range is retained somewhere. Pick an index n
for that value and issue the proposal at its odd code.
Unpairing recovers all three coordinates and admission
now succeeds. In particular keeping first occurrences
does not exhaust the places available for new names.
-/

def proposalPosition (n k i : Nat) : Nat :=
  2 * Nat.pair n (Nat.pair k i) + 1

theorem proposal_position_index (n k i : Nat) :
    reservedIndex (proposalPosition n k i) = n := by
  have parity : proposalPosition n k i % 2 ≠ 0 := by unfold proposalPosition; omega
  have half : proposalPosition n k i / 2 = Nat.pair n (Nat.pair k i) := by
    unfold proposalPosition
    omega
  simp only [reservedIndex, ite_eq_right parity, half, Nat.unpair_pair]

noncomputable def reservedBasis (E : Nat → ZFSet.{0}) (j : Nat) : NameTree Nat :=
  codedMembershipName E 0 (reservedIndex j)

noncomputable def reservedRoster (E : Nat → ZFSet.{0})
    (D : Nat → Nat → NameTree Nat) (j : Nat) : NameTree Nat := by
  classical
  exact if j % 2 = 0 then reservedBasis E j else
    let ki := Nat.unpair (Nat.unpair (j / 2)).2
    if value (fun _ : Nat => True) (D ki.1 ki.2) = reservedValues E j then
      D ki.1 ki.2
    else reservedBasis E j

theorem reserved_basis_value (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (j : Nat) :
    value (fun _ : Nat => True) (reservedBasis E j) = reservedValues E j :=
  coded_membership_value E tr (A := fun _ : Nat => True) (b := 0) trivial (reservedIndex j)

theorem reserved_roster_value (E : Nat → ZFSet.{0}) (D : Nat → Nat → NameTree Nat)
    (tr : TransitiveDomain (Set.range E)) (j : Nat) :
    value (fun _ : Nat => True) (reservedRoster E D j) = reservedValues E j := by
  unfold reservedRoster
  split
  · exact reserved_basis_value E tr j
  · dsimp only
    split
    · assumption
    · exact reserved_basis_value E tr j

theorem reserved_roster_fixed (E : Nat → ZFSet.{0}) (D : Nat → Nat → NameTree Nat)
    {j : Nat} (first : FirstOccurrence (reservedValues E) j) :
    reservedRoster E D j = reservedBasis E j := by
  simp only [reservedRoster, reserved_first_is_even E first, ite_true]

theorem reserved_roster_retains (E : Nat → ZFSet.{0}) (D : Nat → Nat → NameTree Nat)
    (k i : Nat) (inside : value (fun _ : Nat => True) (D k i) ∈ Set.range E) :
    D k i ∈ Set.range (reservedRoster E D) := by
  classical
  obtain ⟨n, eq⟩ := inside
  let j := proposalPosition n k i
  have odd : j % 2 ≠ 0 := by dsimp [j, proposalPosition]; omega
  have half : j / 2 = Nat.pair n (Nat.pair k i) := by dsimp [j, proposalPosition]; omega
  have expected : reservedValues E j = E n := congrArg E (proposal_position_index n k i)
  refine ⟨j, ?_⟩
  simp only [reservedRoster, ite_eq_right odd, half, Nat.unpair_pair, expected]
  exact ite_eq_left eq.symm

theorem reserved_roster_has_stage (E : Nat → ZFSet.{0}) (D : Nat → Nat → NameTree Nat)
    (initial : ∀ i, D 0 i = codedMembershipName E 0 i) {t : NameTree Nat}
    (ht : t ∈ Set.range (reservedRoster E D)) : ∃ k i, D k i = t := by
  obtain ⟨j, rfl⟩ := ht
  unfold reservedRoster
  split
  · exact ⟨0, reservedIndex j, initial _⟩
  · dsimp only
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨0, reservedIndex j, initial _⟩

theorem reserved_roster_domain (E : Nat → ZFSet.{0}) (D : Nat → Nat → NameTree Nat)
    (tr : TransitiveDomain (Set.range E)) :
    valueDomain (fun _ : Nat => True) (Set.range (reservedRoster E D)) = Set.range E := by
  rw [← reserved_values_range E]
  ext z
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, eq⟩
    exact ⟨j, (reserved_roster_value E D tr j).symm.trans eq⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, reserved_roster_value E D tr j⟩

/-!
### 16.216  Compute the exact search request before admitting it

**Theorem.** Suppose a reserved roster is child-closed.
For each of its names t the literal search tree is
the semantic template formed with the prescribed
value sequence, the coded basis, and the value of t.

**Proof.** Section 16.212 reads the slot family using
only the input value and the indexed value sequence.
Replace the roster value sequence by the prescribed
one using Section 16.215. An eligible child is at a
first occurrence by Section 16.211. The basis and
the roster use the same tree there by Section 16.215.
Section 16.213 now identifies the two semantic trees.

This fixes the actual children seen by the search,
while leaving later positions available for its output.
-/

theorem reserved_literal_search (E : Nat → ZFSet.{0}) (D : Nat → Nat → NameTree Nat)
    (tr : TransitiveDomain (Set.range E)) (closed : ClosedNames (Set.range (reservedRoster E D)))
    {t : NameTree Nat} (ht : t ∈ Set.range (reservedRoster E D)) :
    selectTree (reservedRoster E D) t =
      semanticSearchNat (reservedValues E) (reservedBasis E) (value (fun _ : Nat => True) t) := by
  rw [nat_search_presentation _ closed ht]
  have values : value (fun _ : Nat => True) ∘ reservedRoster E D = reservedValues E :=
    funext (reserved_roster_value E D tr)
  rw [values]
  exact semantic_search_first_occurrence_congr _ (fun _ h => reserved_roster_fixed E D h) _

/-!
### 16.217  The semantic search value contains exactly the first hits

**Theorem.** Suppose a sequence E enumerates a transitive
domain, an input x lies in the domain, and the supplied
names read E at every position. The semantic search
tree reads exactly the range of first hits for x.

**Proof.** For a member of its value, unpack its slot.
The first index gives a block in x, and the second
index is its first hit. Evaluation of the supplied name
gives the claimed member.

Conversely, a block b of x lies in the domain by
transitivity. Choose a position m that reads b.
For a first hit at n, use the semantic slot (m,n,0).
There is no selection restriction on zero, and its
child reads the selected value. These implications
give the membership test defining the range.
-/

theorem semantic_search_value (E : Nat → ZFSet.{0}) (B : Nat → NameTree Nat)
    (tr : TransitiveDomain (Set.range E)) {x : ZFSet.{0}} (hx : x ∈ Set.range E)
    (read : ∀ i, value (fun _ : Nat => True) (B i) = E i) :
    FirstRange E x (value (fun _ : Nat => True) (semanticSearchNat E B x)) := by
  let A : Nat → Prop := fun _ => True
  intro z
  constructor
  · intro yes
    obtain ⟨d, _, eq⟩ := (value_mem A _ z).mp yes
    change Σ m : Nat, Σ n : Nat, {_q : Nat // E m ∈ x ∧ FirstIn E (E m) n} at d
    change value A (B d.2.1) = z at eq
    exact ⟨E d.1, d.2.2.property.1, d.2.1, d.2.2.property.2,
      (read d.2.1).symm.trans eq⟩
  · rintro ⟨b, hb, n, first, eq⟩
    obtain ⟨m, bm⟩ := tr x hx b hb
    apply (value_mem A _ z).mpr
    exact ⟨⟨m, n, ⟨0, bm.symm ▸ hb, bm.symm ▸ first⟩⟩, trivial, (read n).trans eq⟩

theorem first_range_value_unique {E : Nat → ZFSet.{0}} {x y z : ZFSet.{0}}
    (hy : FirstRange E x y) (hz : FirstRange E x z) : y = z :=
  ZFSet.ext fun a => (hy a).trans (hz a).symm

/-!
### 16.218  Finite input families give admitted search values

The next step separates the size of the family from the
sizes of its blocks. Even an infinite block contributes
at most one value.

**Definition.** For one block choose the entry at the
least hitting index when a hit exists. Use the empty
set as a fallback for this auxiliary function only.
The actual search tree has no slot for a block with
no hit, so it does not contribute the fallback.

**Theorem.** If the family x is finite and all enumerated
values lie in a domain closed under the empty set and
insertion, its first-hit range lies in that domain.

**Proof.** Every member of the range equals the selected
entry for a block of x. The least index used by the
auxiliary function agrees with the witness index by
Section 10.94. Thus the range is a subset of the image
of a finite set and is finite. Each member is admitted
because the witness supplies an enumeration position.
Section 16.108, which builds finite collections from
the empty set and insertion, admits the range.
-/

noncomputable def selectedAtLeast (E : Nat → ZFSet.{0}) (b : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if h : ∃ n, E n ∈ b then E (Nat.find h) else ∅

theorem selected_at_least_first {E : Nat → ZFSet.{0}} {b : ZFSet.{0}} {n : Nat}
    (hit : FirstIn E b n) : selectedAtLeast E b = E n := by
  classical
  have someHit : ∃ k, E k ∈ b := ⟨n, hit.1⟩
  have first : FirstIn E b (Nat.find someHit) :=
    ⟨Nat.find_spec someHit, fun _ hj => Nat.find_min someHit hj⟩
  rw [selectedAtLeast, dite_eq_left someHit, first_in_unique first hit]

theorem finite_first_range_admitted {M : Domain} {E : Nat → ZFSet.{0}}
    (contained : Set.range E ⊆ M) (empty : (∅ : ZFSet.{0}) ∈ M)
    (insertClosed : ∀ a ∈ M, ∀ b ∈ M, insert a b ∈ M)
    {x y : ZFSet.{0}} (small : x.toSet.Finite) (reads : FirstRange E x y) :
    y ∈ M := by
  apply finite_collection_admitted M empty insertClosed y
  · apply (small.image (selectedAtLeast E)).subset
    intro z hz
    obtain ⟨b, hb, n, first, eq⟩ := (reads z).mp hz
    exact ⟨b, hb, (selected_at_least_first first).trans eq⟩
  · intro z hz
    obtain ⟨_, _, n, _, eq⟩ := (reads z).mp hz
    exact contained ⟨n, eq⟩

/-!
### 16.219  Isolate the admission obligation for arbitrary searches

**Definition.** A sequence admits its first ranges if
each set in its range has an admitted set whose members
are exactly its first hits. This property concerns the
particular sequence. Merely having a transversal for
a separated family does not give the first-hit range
of that sequence.

**Lemma.** For the reserved profile the semantic search
value is admitted whenever the input value is admitted
and the reserved profile admits its first ranges.

**Proof.** Section 16.217 identifies the computed range,
and the hypothesis supplies an admitted range with the
same membership test. Their equality is Section 16.217's
uniqueness result. The equality between the reserved
and original source ranges lets us state admission in
the original domain.

**Lemma.** Conversely, literal search closure on a
child-closed roster implies admission of its first
ranges, for its own sequence of evaluated values.

**Proof.** Choose a roster name for the input value.
The literal search is in the roster. By Section 10.100
its value has the required first-hit membership test.
As a roster value it lies in the range of the evaluated
sequence.
-/

def FirstRangesInside (E : Nat → ZFSet.{0}) : Prop :=
  ∀ x ∈ Set.range E, ∃ y ∈ Set.range E, FirstRange E x y

theorem reserved_search_value_admitted (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (search : FirstRangesInside (reservedValues E))
    {x : ZFSet.{0}} (hx : x ∈ Set.range E) :
    value (fun _ : Nat => True) (semanticSearchNat (reservedValues E) (reservedBasis E) x)
      ∈ Set.range E := by
  have same := reserved_values_range E
  have h : x ∈ Set.range (reservedValues E) := by rwa [same]
  obtain ⟨y, hy, reads⟩ := search x h
  have actual := semantic_search_value (reservedValues E) (reservedBasis E)
    (by rwa [same]) h (reserved_basis_value E tr)
  rw [first_range_value_unique actual reads]
  rwa [same] at hy

theorem search_closed_admits_first_ranges {L : Nat → NameTree Nat}
    (closed : ClosedNames (Set.range L)) (search : SearchClosed L) :
    FirstRangesInside (value (fun _ : Nat => True) ∘ L) := by
  let A : Nat → Prop := fun _ => True
  intro x hx
  obtain ⟨i, rfl⟩ := hx
  have inside : L i ∈ Set.range L := ⟨i, rfl⟩
  obtain ⟨j, eq⟩ := search _ inside
  refine ⟨value A (selectTree L (L i)), ⟨j, congrArg (value A) eq⟩, ?_⟩
  exact select_value (full_generic_uniform_truth nat_all_conditions_generic closed) closed inside

/-!
### 16.220  Add search to the stage construction

**Lemma.** The reserved semantic search has countable
slots and countably branching children.

**Proof.** Its slots are two natural-number indices and
a condition in a subtype of the natural numbers. The
child is a coded basis name, so Section 16.204 supplies
its presentation.

**Construction.** Keep request tags zero through four
from Section 16.205. At tag five construct Power using
the new reserved sequence. A larger tag constructs a
semantic search using the coded basis. The latter
request needs the input value and its stage index.
A successful decoding uses the corresponding request;
a failed decoding keeps entry zero of the prior stage.

As before, well-formed requests are recovered at their
codes. Retention supplies a common stage for inputs
formed at different times.
-/

theorem reserved_search_countably_branching (E : Nat → ZFSet.{0}) (x : ZFSet.{0}) :
    CountablyBranching (semanticSearchNat (reservedValues E) (reservedBasis E) x) := by
  let I := Σ m : Nat, Σ n : Nat,
    {_q : Nat // reservedValues E m ∈ x ∧ FirstIn (reservedValues E) (reservedValues E m) n}
  refine .node (inferInstanceAs (Countable I)) ?_
  intro d
  change I at d
  exact coded_membership_countably_branching E 0 (reservedIndex d.2.1)

noncomputable def reservedRequest (E : Nat → ZFSet.{0})
    (L : Nat → PresentedName Nat) : LocalRequest Nat → PresentedName Nat
  | (0, b, i, j) => saturatingRequest E L (0, b, i, j)
  | (1, b, i, j) => saturatingRequest E L (1, b, i, j)
  | (2, b, i, j) => saturatingRequest E L (2, b, i, j)
  | (3, b, i, j) => saturatingRequest E L (3, b, i, j)
  | (4, b, i, j) => saturatingRequest E L (4, b, i, j)
  | (5, p, i, _) => ⟨semanticPowerNat (reservedValues E) p (L i).val,
      semantic_power_countably_branching (L i).property (reservedValues E) p⟩
  | (_ + 6, _, i, _) => ⟨semanticSearchNat (reservedValues E) (reservedBasis E)
      (value (fun _ : Nat => True) (L i).val), reserved_search_countably_branching E _⟩

noncomputable def reservedStage (E : Nat → ZFSet.{0}) : Nat → Nat → PresentedName Nat
  | 0 => fun i => ⟨codedMembershipName E 0 i, coded_membership_countably_branching E 0 i⟩
  | k + 1 => fun n =>
    match Encodable.decode n with
    | none => reservedStage E k 0
    | some request => reservedRequest E (reservedStage E k) request

theorem reserved_stage_request (E : Nat → ZFSet.{0}) (k : Nat)
    (request : LocalRequest Nat) :
    reservedStage E (k + 1) (Encodable.encode request) =
      reservedRequest E (reservedStage E k) request := by
  simp only [reservedStage, Encodable.encodek]

theorem reserved_stage_retained (E : Nat → ZFSet.{0}) {k l : Nat} (h : k ≤ l)
    (i : Nat) : ∃ j, reservedStage E l j = reservedStage E k i := by
  induction h with
  | refl => exact ⟨i, rfl⟩
  | @step l _ ih =>
    obtain ⟨j, hj⟩ := ih
    let request : LocalRequest Nat := (0, 0, j, 0)
    refine ⟨Encodable.encode request, ?_⟩
    rw [reserved_stage_request]
    exact hj

/-!
### 16.221  Preserve the source while issuing the new request

**Theorem.** Assume the local source closure properties
of Section 16.206 and first-range admission for the
reserved sequence. Every reserved stage entry has value
in the source domain.

**Proof.** The coded seed calculation proves the base.
For a successor, use the earlier stage for failed
decoding and retention. A child uses transitivity and
restriction to a selected slot. Pairing and Union use
the ambient witness conversions of Sections 16.202 and
16.203. The trim value is an intersection. The Power
template reads an internal witness, because the new
reserved sequence still enumerates the source.
Finally Section 16.219 admits the semantic search value.
All steps use the same domain.

In particular, at every encoded request the resulting
name is present literally in the final roster. Apply
Section 16.215 to the admitted value of that stage
entry.
-/

theorem reserved_stage_admitted (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (k i : Nat) : value (fun _ : Nat => True) (reservedStage E k i).val ∈ Set.range E := by
  induction k generalizing i with
  | zero =>
    change value (fun _ : Nat => True) (codedMembershipName E 0 i) ∈ Set.range E
    rw [coded_membership_value E tr trivial]
    exact ⟨i, rfl⟩
  | succ k ih =>
    cases row : (Encodable.decode i : Option (LocalRequest Nat)) with
    | none => simpa only [reservedStage, row] using ih 0
    | some request =>
      rcases request with ⟨tag, b, j, l⟩
      simp only [reservedStage, row]
      match tag with
      | 0 => exact ih j
      | 1 => exact listed_child_value_admitted tr _ l (ih j)
      | 2 =>
        change value (fun _ : Nat => True) (unionTree (reservedStage E k j).val) ∈ Set.range E
        rw [union_value nat_all_conditions_generic.1]
        exact ambient_union_admitted tr unions (ih j)
      | 3 =>
        change value (fun _ : Nat => True)
          (pairTree b (reservedStage E k j).val (reservedStage E k l).val) ∈ Set.range E
        rw [pair_value (A := fun _ : Nat => True) trivial]
        exact ambient_pair_admitted tr pairs (ih j) (ih l)
      | 4 =>
        change value (fun _ : Nat => True)
          (semanticTrimNat (reservedStage E k j).val (E l)) ∈ Set.range E
        rw [nat_semantic_trim_value]
        exact intersections _ (ih j) _ ⟨l, rfl⟩
      | 5 =>
        change value (fun _ : Nat => True)
          (semanticPowerNat (reservedValues E) b (reservedStage E k j).val) ∈ Set.range E
        have same := reserved_values_range E
        have inside := nat_semantic_power_inside (reservedValues E)
          (by rwa [same]) (by rwa [same]) (by rwa [same]) b
          (reservedStage E k j).val (by rw [same]; exact ih j)
        rwa [same] at inside
      | n + 6 => exact reserved_search_value_admitted E tr search (ih j)

noncomputable def searchRoster (E : Nat → ZFSet.{0}) : Nat → NameTree Nat :=
  reservedRoster E (fun k i => (reservedStage E k i).val)

theorem reserved_request_listed (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (k : Nat) (request : LocalRequest Nat) :
    (reservedRequest E (reservedStage E k) request).val ∈ Set.range (searchRoster E) := by
  rw [← reserved_stage_request]
  exact reserved_roster_retains E _ _ _
    (reserved_stage_admitted E tr pairs unions intersections powers search _ _)

/-!
### 16.222  The reserved roster keeps the local closures

**Theorem.** Under the assumptions of Section 16.221,
the reserved roster has exactly the source value domain
and its range is closed under children, pairs and unions.

**Proof.** Section 16.215 gives exact value-domain
equality and says that each roster entry occurs at a
stage. For a child, encode an optional slot that hits
that child. For a pair, move the two inputs to the
maximum of their stages by retention. For a union, use
the one input's stage. In each case use the corresponding
request and the literal admission result of Section
16.221. This proof includes choices of all relevant
natural-number codes.
-/

theorem search_roster_domain (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) :
    valueDomain (fun _ : Nat => True) (Set.range (searchRoster E)) = Set.range E :=
  reserved_roster_domain E _ tr

theorem search_roster_has_stage (E : Nat → ZFSet.{0}) {t : NameTree Nat}
    (ht : t ∈ Set.range (searchRoster E)) : ∃ k i, (reservedStage E k i).val = t :=
  reserved_roster_has_stage E (fun k i => (reservedStage E k i).val) (fun _ => rfl) ht

theorem search_roster_local_closures (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E)) :
    ClosedNames (Set.range (searchRoster E)) ∧ PairClosed (Set.range (searchRoster E)) ∧
      ∀ t ∈ Set.range (searchRoster E), unionTree t ∈ Set.range (searchRoster E) := by
  have request := reserved_request_listed E tr pairs unions intersections powers search
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, i, rfl⟩ := search_roster_has_stage E ht
    intro slot
    obtain ⟨j, hit⟩ := listedChild_hits (reservedStage E k i) slot
    rw [← hit]
    exact request k (1, 0, i, j)
  · intro p s hs t ht
    obtain ⟨k, i, si⟩ := search_roster_has_stage E hs
    obtain ⟨l, j, tj⟩ := search_roster_has_stage E ht
    obtain ⟨u, su⟩ := reserved_stage_retained E (le_max_left k l) i
    obtain ⟨v, tv⟩ := reserved_stage_retained E (le_max_right k l) j
    rw [← (congrArg Subtype.val su).trans si, ← (congrArg Subtype.val tv).trans tj]
    exact request (max k l) (3, p, u, v)
  · intro t ht
    obtain ⟨k, i, rfl⟩ := search_roster_has_stage E ht
    exact request k (2, 0, i, 0)

/-!
### 16.223  Admit the prescribed literal search together with Power

**Theorem.** On the same reserved roster there is literal
closure under trims, Power and search.

**Proof.** For a trim choose a stage for the first name
and a source index reading the value of the second name.
The tag-four request is its literal trim by Section
16.189. Power uses its tag-five template, whose indexed
values are exactly the values of the reserved roster.

For search choose a stage for its input. Tag six
uses the reserved sequence and the coded basis.
Section 16.216 identifies this tree with the literal
search of the final roster, using child closure from
Section 16.222. Section 16.221 lists the request
literally. No new roster has been chosen for search.
-/

theorem search_roster_template_closures (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E)) :
    PowerClosed (searchRoster E) ∧ SearchClosed (searchRoster E) ∧
      ∀ t ∈ Set.range (searchRoster E), ∀ s ∈ Set.range (searchRoster E),
        trimTree (Set.range (searchRoster E)) t s ∈ Set.range (searchRoster E) := by
  have request := reserved_request_listed E tr pairs unions intersections powers search
  have closed := (search_roster_local_closures E tr pairs unions intersections powers search).1
  refine ⟨?_, ?_, ?_⟩
  · intro p t ht
    obtain ⟨k, i, rfl⟩ := search_roster_has_stage E ht
    rw [nat_power_presentation]
    have seq : value (fun _ : Nat => True) ∘ searchRoster E = reservedValues E :=
      funext (reserved_roster_value E _ tr)
    rw [seq]
    exact request k (5, p, i, 0)
  · intro t ht
    rw [show selectTree (searchRoster E) t =
        semanticSearchNat (reservedValues E) (reservedBasis E) (value (fun _ : Nat => True) t) from
        reserved_literal_search E _ tr closed ht]
    obtain ⟨k, i, rfl⟩ := search_roster_has_stage E ht
    exact request k (6, 0, i, 0)
  · intro t ht s hs
    obtain ⟨k, i, rfl⟩ := search_roster_has_stage E ht
    have inside : value (fun _ : Nat => True) s ∈ Set.range E := by
      rw [← search_roster_domain E tr]
      exact ⟨s, hs, rfl⟩
    obtain ⟨n, read⟩ := inside
    rw [nat_trim_presentation, ← read]
    exact request k (4, 0, i, n)

/-!
### 16.224  Exercise. Combine literal search and cuts on the reserved roster

**Problem.** Assume the local source properties and the
first-range admission hypothesis of Section 16.221.
Assume also Separation in the source domain. Show that
one reserved roster has the exact source value domain
and literal closures under children, pairing, union,
Power, search and cuts.

**Difficulty.** ★★★★★

**Conceptual hint.** Cut closure can follow from the
trim closure of the final roster.

**Strategy.** First transport Separation along the
exact equality of value domains. Keep the roster
fixed while using the result of Section 16.200.

**Solution.** Sections 16.222 and 16.223 give the exact
domain and all the listed closures except the one for
cuts. Their trim theorem has precisely the form
needed by Section 16.200. The Separation scheme holds
on the value domain by exact equality. Section 16.200
therefore supplies all cuts there without changing
the sequence of names.

This implication does not discharge first-range
admission for an arbitrary source reading. It also
leaves the exact collecting and output clauses of
Section 16.27 as separate obligations.
-/

theorem search_roster_with_cuts (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (separation : SeparationScheme (Set.range E)) :
    let L := searchRoster E
    valueDomain (fun _ : Nat => True) (Set.range L) = Set.range E ∧
      ClosedNames (Set.range L) ∧ PairClosed (Set.range L) ∧
      (∀ t ∈ Set.range L, unionTree t ∈ Set.range L) ∧
      PowerClosed L ∧ SearchClosed L ∧ CutClosed (Set.range L) := by
  obtain ⟨children, pairClosed, unionClosed⟩ :=
    search_roster_local_closures E tr pairs unions intersections powers search
  obtain ⟨powerClosed, searchClosed, trims⟩ :=
    search_roster_template_closures E tr pairs unions intersections powers search
  have domain := search_roster_domain E tr
  have separates : SeparationScheme
      (valueDomain (fun _ : Nat => True) (Set.range (searchRoster E))) := by
    rwa [domain]
  exact ⟨domain, children, pairClosed, unionClosed, powerClosed, searchClosed,
    nat_cut_closed_of_trim_and_separation _ children trims separates⟩

/-!
### 16.225  Reserving positions does not change the first-hit values

**Lemma.** Source index n is a first hit precisely when
2n is a first hit in the reserved profile.

**Proof.** If the reserved hit is first at 2n, every
earlier source entry appears at its earlier even
position. Its failure follows from firstness. Conversely,
if j < 2n, then the source index prescribed at j is
at most j/2, in both the even and odd cases. It is
therefore less than n. The failure of all earlier
source entries proves the failure of every earlier
reserved one. Even positions read the original values,
so the hit at n is preserved.

**Corollary.** For any input family the two sequences
have exactly the same range of first hits. Every
reserved first hit lies at an even position by Sections
16.211 and 16.214; halve that position and apply the
lemma. To transfer an original hit into the reserved
sequence, double its position. The domain equality
from Section 16.214 consequently transfers the
first-range admission hypothesis in both directions.
-/

theorem reserved_first_even_iff {E : Nat → ZFSet.{0}} {b : ZFSet.{0}} (n : Nat) :
    FirstIn (reservedValues E) b (2 * n) ↔ FirstIn E b n := by
  have even (i : Nat) : reservedValues E (2 * i) = E i :=
    congrArg E (reserved_index_even i)
  constructor
  · intro hit
    refine ⟨even n ▸ hit.1, ?_⟩
    intro i hi member
    have earlier : 2 * i < 2 * n := by omega
    exact hit.2 _ earlier ((even i).symm ▸ member)
  · intro hit
    refine ⟨(even n).symm ▸ hit.1, ?_⟩
    intro j hj member
    have bound : reservedIndex j ≤ j / 2 := by
      unfold reservedIndex
      split
      · exact le_rfl
      · exact Nat.unpair_left_le _
    have earlier : reservedIndex j < n := by omega
    exact hit.2 _ earlier member

theorem reserved_first_range_iff {E : Nat → ZFSet.{0}} {x y : ZFSet.{0}} :
    FirstRange (reservedValues E) x y ↔ FirstRange E x y := by
  have hits (z : ZFSet.{0}) :
      (∃ b ∈ x, ∃ j, FirstIn (reservedValues E) b j ∧ reservedValues E j = z) ↔
      ∃ b ∈ x, ∃ n, FirstIn E b n ∧ E n = z := by
    constructor
    · rintro ⟨b, hb, j, first, eq⟩
      have parity := reserved_first_is_even E (first_in_is_first_occurrence first)
      have double : 2 * (j / 2) = j := by omega
      rw [← double] at first eq
      exact ⟨b, hb, j / 2, (reserved_first_even_iff _).mp first,
        (congrArg E (reserved_index_even (j / 2))).symm.trans eq⟩
    · rintro ⟨b, hb, n, first, eq⟩
      exact ⟨b, hb, 2 * n, (reserved_first_even_iff _).mpr first,
        (congrArg E (reserved_index_even n)).trans eq⟩
  exact ⟨fun h z => (h z).trans (hits z), fun h z => (h z).trans (hits z).symm⟩

theorem reserved_first_ranges_inside_iff (E : Nat → ZFSet.{0}) :
    FirstRangesInside (reservedValues E) ↔ FirstRangesInside E := by
  unfold FirstRangesInside
  rw [reserved_values_range E]
  exact ⟨fun h x hx => let ⟨y, hy, spec⟩ := h x hx
      ⟨y, hy, reserved_first_range_iff.mp spec⟩,
    fun h x hx => let ⟨y, hy, spec⟩ := h x hx
      ⟨y, hy, reserved_first_range_iff.mpr spec⟩⟩

/-!
### 16.226  Replacement admits the output value of a partial function

**Theorem.** In a child-closed natural-number roster,
assume Replacement in its value domain. For an admitted
input and parameters, if the relation is single valued
on the input, the value of the literal output tree
belongs to that domain.

**Proof.** Read the parameter values in the domain.
Replacement supplies an admitted image. By Section
10.67 the actual output tree reads an exact image of
the same partial function, using the all-accepting
filter. Section 10.60 identifies the two images by
extensionality. Hence the output value is admitted.

This proves a value statement for single-valued tests.
It gives no equality of name trees and does not apply
Replacement to an unrestricted relation.
-/

theorem nat_replacement_admits_output_value {T : Set (NameTree Nat)}
    (closed : ClosedNames T)
    (replacement : ReplacementScheme (valueDomain (fun _ : Nat => True) T))
    {t : NameTree Nat} (ht : t ∈ T) (f : Formula) {v : Nat → NameTree Nat}
    (hv : OnDomain T v)
    (single : SingleOn (valueDomain (fun _ : Nat => True) T) f
      (value (fun _ : Nat => True) ∘ v) (value (fun _ : Nat => True) t)) :
    value (fun _ : Nat => True) (outputTree T t f v) ∈ valueDomain (fun _ : Nat => True) T := by
  let A : Nat → Prop := fun _ => True
  have good : UniformTruth T A := full_generic_uniform_truth nat_all_conditions_generic closed
  obtain ⟨w, hw, spec⟩ := replacement f (value A ∘ v)
    (fun i => ⟨v i, hv i, rfl⟩) (value A t) ⟨t, ht, rfl⟩ single
  have read := output_image nat_all_conditions_generic.1 good closed ht hv single
  rw [image_unique read spec]
  exact hw

/-!
### 16.227  Separate the output slot family from its witnesses

**Definition.** On the same output slot type of Section
10.62, choose an arbitrary child name at each slot.
A witness assignment is valid when the chosen child
belongs to the roster and satisfies the forced relation
at that slot.

**Lemma.** For an admitted input, an admitted parameter
assignment and a child-closed roster, every valid
chosen child satisfies the interpreted relation under
the all-accepting filter.

**Proof.** The input child and the chosen output name
both belong to the roster. Thus the two updates leave
an admitted assignment. Read forcing at the indicated
condition by Section 16.199. Finally Section 9.4
commutes evaluation with the two assignments.
-/

def OutputWitnessesNat (T : Set (NameTree Nat)) (t : NameTree Nat) (f : Formula)
    (v : Nat → NameTree Nat) (w : OutputSlot T t f v → NameTree Nat) : Prop :=
  ∀ d, w d ∈ T ∧ forcesFormula T f (assign (assign v 0 (childAt t d.1)) 1 (w d)) d.2.val

def outputWithWitnessesNat (T : Set (NameTree Nat)) (t : NameTree Nat) (f : Formula)
    (v : Nat → NameTree Nat) (w : OutputSlot T t f v → NameTree Nat) : NameTree Nat :=
  guarded (fun d : OutputSlot T t f v => d.2.val) w

theorem nat_output_witness_reads {T : Set (NameTree Nat)}
    (closed : ClosedNames T) {t : NameTree Nat} (ht : t ∈ T)
    (f : Formula) {v : Nat → NameTree Nat} (hv : OnDomain T v)
    {w : OutputSlot T t f v → NameTree Nat} (valid : OutputWitnessesNat T t f v w)
    (d : OutputSlot T t f v) :
    Relates (valueDomain (fun _ : Nat => True) T) f (value (fun _ : Nat => True) ∘ v)
      (value (fun _ : Nat => True) (childAt t d.1)) (value (fun _ : Nat => True) (w d)) := by
  have on := assign_domain (assign_domain hv 0 (closed t ht d.1)) 1 (valid d).1
  have test := (nat_roster_forcing_read T closed f _ on d.2.val).mp (valid d).2
  rw [value_assign, value_assign] at test
  exact test

/-!
### 16.228  For a partial function the output value is independent of valid choices

**Theorem.** If the relation is single valued on the
input, any two valid witness assignments give output
trees with equal values.

**Proof.** At any slot both chosen names give related
values by Section 16.227. The literal input child
contributes a member of the input value, since its
guard is accepted. Both candidate values belong to the
domain because their names are admitted. Single
valuedness makes the two values equal.

Both output trees have exactly the same slot type and
labels. A membership test uses a slot and its child
value. Use the same slot in the other tree and replace
its child value by the equality just obtained. The
reverse implication uses the same equality in the
opposite direction. Extensionality of sets completes
the calculation.
-/

theorem nat_output_witness_values_congr {T : Set (NameTree Nat)}
    (closed : ClosedNames T) {t : NameTree Nat} (ht : t ∈ T)
    (f : Formula) {v : Nat → NameTree Nat} (hv : OnDomain T v)
    {w u : OutputSlot T t f v → NameTree Nat}
    (hw : OutputWitnessesNat T t f v w) (hu : OutputWitnessesNat T t f v u)
    (single : SingleOn (valueDomain (fun _ : Nat => True) T) f
      (value (fun _ : Nat => True) ∘ v) (value (fun _ : Nat => True) t)) :
    value (fun _ : Nat => True) (outputWithWitnessesNat T t f v w) =
      value (fun _ : Nat => True) (outputWithWitnessesNat T t f v u) := by
  let A : Nat → Prop := fun _ => True
  have child (d : OutputSlot T t f v) : value A (w d) = value A (u d) :=
    single _ ((value_mem A t _).mpr ⟨d.1, trivial, rfl⟩)
      _ ⟨w d, (hw d).1, rfl⟩ _ ⟨u d, (hu d).1, rfl⟩
      (nat_output_witness_reads closed ht f hv hw d)
      (nat_output_witness_reads closed ht f hv hu d)
  apply ZFSet.ext
  intro z
  rw [value_mem, value_mem]
  constructor
  · rintro ⟨d, _, eq⟩
    change value A (w d) = z at eq
    exact ⟨d, trivial, (child d).symm.trans eq⟩
  · rintro ⟨d, _, eq⟩
    change value A (u d) = z at eq
    exact ⟨d, trivial, (child d).trans eq⟩

/-!
### 16.229  Exercise. Equal output values can conceal different children

**Problem.** Suppose a nonempty natural-number roster
is closed under children and pairs. Give two different
valid output trees for the same identity test and input
that have equal values.

**Difficulty.** ★★★★★

**Conceptual hint.** Change the common root guard of a
diagonal pair without changing its two child values.

**Strategy.** Use the two diagonal pairs as alternate
names for the same input member. A further diagonal
pair around the first name supplies the input tree.

**Solution.** Fix an admitted seed. The two diagonal
pairs at guards zero and one lie in the roster. They
are distinct: the second has no root slot labelled
zero while the first does. With every guard accepted,
both read the same singleton. The further diagonal
pair at zero is admitted and both its children are
the first name.

At every output slot, the first name and the second
name both pass the identity test, because both read
the actual child value. Using either as a constant
witness assignment gives a valid output. At one slot
over a first child and condition zero, the first
output has a child that is the first name. Every
child of the second output is the second name. Since
these names differ, the two complete output trees
differ. The identity relation is single valued and
Section 16.228 gives equality of the evaluated outputs.
-/

theorem distinct_nat_pair_guards (s : NameTree Nat) :
    pairTree (0 : Nat) s s ≠ pairTree 1 s s := by
  intro eq
  have hasZero : ∃ j : slots (pairTree (0 : Nat) s s), labelAt (pairTree (0 : Nat) s s) j = 0 :=
    ⟨true, rfl⟩
  rw [eq] at hasZero
  obtain ⟨j, no⟩ := hasZero
  change (1 : Nat) = 0 at no
  omega

theorem nat_identity_output_distinct_choices {T : Set (NameTree Nat)}
    (closed : ClosedNames T) (pairs : PairClosed T) (s : NameTree Nat) (hs : s ∈ T) :
    ∃ (t : NameTree Nat) (_ht : t ∈ T) (v : Nat → NameTree Nat) (_hv : OnDomain T v)
      (w u : OutputSlot T t (.equal 0 1) v → NameTree Nat),
      OutputWitnessesNat T t (.equal 0 1) v w ∧ OutputWitnessesNat T t (.equal 0 1) v u ∧
        outputWithWitnessesNat T t (.equal 0 1) v w ≠ outputWithWitnessesNat T t (.equal 0 1) v u ∧
        value (fun _ : Nat => True) (outputWithWitnessesNat T t (.equal 0 1) v w) =
        value (fun _ : Nat => True) (outputWithWitnessesNat T t (.equal 0 1) v u) := by
  let A : Nat → Prop := fun _ => True
  let a := pairTree (0 : Nat) s s
  let b := pairTree (1 : Nat) s s
  let t := pairTree (0 : Nat) a a
  let v : Nat → NameTree Nat := fun _ => s
  have ha : a ∈ T := pairs _ _ hs _ hs
  have hb : b ∈ T := pairs _ _ hs _ hs
  have ht : t ∈ T := pairs _ _ ha _ ha
  have hv : OnDomain T v := fun _ => hs
  have values : value A a = value A b := by
    change value A (pairTree (0 : Nat) s s) = value A (pairTree (1 : Nat) s s)
    rw [pair_value (A := A) trivial, pair_value (A := A) trivial]
  have evalChild (j : slots t) : childAt t j = a := by
    change Bool at j
    cases j <;> rfl
  have forced (y : NameTree Nat) (hy : y ∈ T) (eq : value A a = value A y)
      (j : slots t) (p : Nat) :
      forcesFormula T (.equal 0 1) (assign (assign v 0 (childAt t j)) 1 y) p := by
    have on := assign_domain (assign_domain hv 0 (closed t ht j)) 1 hy
    apply (nat_roster_forcing_read T closed _ _ on p).mpr
    rw [value_assign, value_assign, evalChild]
    exact (diagonal_read _ _ _ _).mpr eq
  let w : OutputSlot T t (.equal 0 1) v → NameTree Nat := fun _ => a
  let u : OutputSlot T t (.equal 0 1) v → NameTree Nat := fun _ => b
  have hw : OutputWitnessesNat T t (.equal 0 1) v w :=
    fun d => ⟨ha, forced a ha rfl d.1 d.2.val⟩
  have hu : OutputWitnessesNat T t (.equal 0 1) v u :=
    fun d => ⟨hb, forced b hb values d.1 d.2.val⟩
  have single : SingleOn (valueDomain A T) (.equal 0 1) (value A ∘ v) (value A t) := by
    intro z _ y _ y' _ rel rel'
    exact ((diagonal_read _ _ _ _).mp rel).symm.trans ((diagonal_read _ _ _ _).mp rel')
  refine ⟨t, ht, v, hv, w, u, hw, hu, ?_,
    nat_output_witness_values_congr closed ht (.equal 0 1) hv hw hu single⟩
  intro eq
  let slot : OutputSlot T t (.equal 0 1) v :=
    ⟨true, ⟨0, le_rfl, a, ha, forced a ha rfl true 0⟩⟩
  have sub : Subname a (outputWithWitnessesNat T t (.equal 0 1) v w) := ⟨slot, rfl⟩
  rw [eq] at sub
  obtain ⟨d, e⟩ := sub
  change b = a at e
  exact distinct_nat_pair_guards s e.symm

end MathBooks.Forcing
