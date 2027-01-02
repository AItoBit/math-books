import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.202  Read the ambient pair inside a transitive domain

**Lemma.** In a transitive domain with the internal
pairing property, the actual unordered pair of any two
admitted sets belongs to the domain.

**Proof.** Obtain the internal witness. Every member of
that witness belongs to the domain by transitivity.
Every member of the ambient pair is one of the inputs
and is therefore also admitted. The witness test can
be applied in both directions. Extensionality then
identifies the witness with the ambient pair.

The same calculation applies to a diagonal pair.
The disjunction in its membership test becomes a
single equality. Thus internally admitted pairing
also admits the ambient singleton of each input.
-/

theorem ambient_pair_admitted {M : Domain} (tr : TransitiveDomain M)
    (pairs : PairsInside M) {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) :
    ({x, y} : ZFSet.{0}) ∈ M := by
  obtain ⟨w, hw, spec⟩ := pairs x hx y hy
  have eq : w = {x, y} := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      exact (spec z (tr w hw z hz)).mp hz
    · intro hz
      have inside : z ∈ M := hz.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
      exact (spec z inside).mpr hz
  exact eq ▸ hw

theorem ambient_singleton_admitted {M : Domain} (tr : TransitiveDomain M)
    (pairs : PairsInside M) {x : ZFSet.{0}} (hx : x ∈ M) :
    ({x} : ZFSet.{0}) ∈ M := by
  simpa only [ZFSet.pair_eq_singleton] using ambient_pair_admitted tr pairs hx hx

/-!
### 16.203  Read the ambient union inside the same domain

**Lemma.** In a transitive domain satisfying the internal
union property, the ambient union of each admitted set
also belongs to the domain.

**Proof.** Let u be an internal witness for x. If z
belongs to u, transitivity admits z, so the witness
test gives an intermediate set y with z in y and y in x.
Conversely an ambient intermediate set y is admitted
because it belongs to x. Then its member z is admitted
by a second application of transitivity. The witness
test consequently puts z in u. Extensionality completes
the calculation.

At an admitted empty input the ambient union is empty.
There is no intermediate set, which is exactly the
failure required by the membership test.
-/

theorem ambient_union_admitted {M : Domain} (tr : TransitiveDomain M)
    (unions : UnionsInside M) {x : ZFSet.{0}} (hx : x ∈ M) :
    ZFSet.sUnion x ∈ M := by
  obtain ⟨u, hu, spec⟩ := unions x hx
  have eq : u = ZFSet.sUnion x := by
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_sUnion]
    constructor
    · intro hz
      obtain ⟨y, _, hy, hzy⟩ := (spec z (tr u hu z hz)).mp hz
      exact ⟨y, hy, hzy⟩
    · rintro ⟨y, hy, hzy⟩
      have yInside := tr x hx y hy
      exact (spec z (tr y yInside z hzy)).mpr ⟨y, yInside, hy, hzy⟩
  exact eq ▸ hu

theorem ambient_union_of_empty :
    ZFSet.sUnion (∅ : ZFSet.{0}) = ∅ := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y, hy, _⟩
    exact (ZFSet.notMem_empty y hy).elim
  · exact fun hz => (ZFSet.notMem_empty z hz).elim

/-!
### 16.204  Present the coded seeds and the two value templates

A presentation supplies countability evidence for every
slot family. The coded seed for E(n) of Section 16.176
has a subtype of natural numbers as its slot type.
Well-founded induction on membership in E(n) supplies
the presentations for each child.

The semantic trim of Section 16.189 uses a subtype of
the product of the old slots and the natural-number
conditions. Its child at such a slot is a child already
presented by the input. The semantic Power template of
Section 16.190 has natural-number slots and these trims
as its children. The logical tests may be undecidable;
countability uses only the types in which the indices lie.
-/

theorem coded_membership_countably_branching (E : Nat → ZFSet.{0})
    (b i : Nat) : CountablyBranching (codedMembershipName E b i) := by
  let rel : Nat → Nat → Prop := fun j k => E j ∈ E k
  have wf : WellFounded rel := InvImage.wf E ZFSet.mem_wf
  refine wf.induction (C := fun j => CountablyBranching (codedMembershipName E b j)) i ?_
  intro n ih
  rw [coded_membership_name_unfold]
  refine .node (inferInstanceAs (Countable {j : Nat // E j ∈ E n})) ?_
  intro j
  change {k : Nat // E k ∈ E n} at j
  exact ih j.val j.property

theorem semantic_trim_countably_branching {t : NameTree Nat}
    (ht : CountablyBranching t) (y : ZFSet.{0}) :
    CountablyBranching (semanticTrimNat t y) := by
  let : Countable (slots t) := countably_branching_slots ht
  let I := Σ i : slots t,
    {q : Nat // q ≤ labelAt t i ∧ value (fun _ : Nat => True) (childAt t i) ∈ y}
  refine .node (inferInstanceAs (Countable I)) ?_
  intro j
  change I at j
  exact countably_branching_child ht j.1

theorem semantic_power_countably_branching {t : NameTree Nat}
    (ht : CountablyBranching t) (E : Nat → ZFSet.{0}) (p : Nat) :
    CountablyBranching (semanticPowerNat E p t) := by
  refine .node (inferInstanceAs (Countable Nat)) ?_
  intro j
  change Nat at j
  exact semantic_trim_countably_branching ht (E j)

/-!
### 16.205  Interleave child, pair, union, trim, and power requests

**Definition.** A request carries a tag, a guard, and
two data indices. Tag zero keeps an entry. Tag one
uses the optional slot enumeration of Section 16.54
to request a child. Tag two takes a union. Tag three
takes a pair of earlier entries at the stated guard.
Tag four uses the second data index in the source
enumeration to request a trim. Larger tags request the
power template at the given guard. Power uses the
fixed repeated sequence of Section 16.194.

**Construction.** Stage zero consists of coded names
at guard zero. At each successor stage decode the
index as a request on the preceding stage. A failed
decoding returns entry zero of that stage.

Keeping all earlier entries allows a pair request to
use two names originally obtained at different stages.
The two inputs can first be moved to a common stage.
-/

noncomputable def saturatingRequest (E : Nat → ZFSet.{0})
    (L : Nat → PresentedName Nat) : LocalRequest Nat → PresentedName Nat
  | (0, b, i, j) => localOutput L (0, b, i, j)
  | (1, b, i, j) => localOutput L (1, b, i, j)
  | (2, b, i, j) => localOutput L (2, b, i, j)
  | (3, b, i, j) => localOutput L (3, b, i, j)
  | (4, _, i, j) => ⟨semanticTrimNat (L i).val (E j),
      semantic_trim_countably_branching (L i).property (E j)⟩
  | (_ + 5, p, i, _) => ⟨semanticPowerNat (repeatedPowerValues E) p (L i).val,
      semantic_power_countably_branching (L i).property (repeatedPowerValues E) p⟩

noncomputable def saturatedStage (E : Nat → ZFSet.{0}) : Nat → Nat → PresentedName Nat
  | 0 => fun i => ⟨codedMembershipName E 0 i, coded_membership_countably_branching E 0 i⟩
  | k + 1 => fun n =>
    match Encodable.decode n with
    | none => saturatedStage E k 0
    | some request => saturatingRequest E (saturatedStage E k) request

theorem saturated_stage_request (E : Nat → ZFSet.{0}) (k : Nat)
    (request : LocalRequest Nat) :
    saturatedStage E (k + 1) (Encodable.encode request) =
      saturatingRequest E (saturatedStage E k) request := by
  simp only [saturatedStage, Encodable.encodek]

theorem saturated_stage_retained (E : Nat → ZFSet.{0}) {k l : Nat} (h : k ≤ l)
    (i : Nat) : ∃ j, saturatedStage E l j = saturatedStage E k i := by
  induction h with
  | refl => exact ⟨i, rfl⟩
  | @step l _ ih =>
    obtain ⟨j, hj⟩ := ih
    let request : LocalRequest Nat := (0, 0, j, 0)
    refine ⟨Encodable.encode request, ?_⟩
    rw [saturated_stage_request]
    exact hj

/-!
### 16.206  Every new request preserves the value domain

A child request either keeps its input or returns a
literal child. In the latter case the all-accepting
selector puts the child value in its parent value.
Transitivity therefore admits the result.

**Theorem.** Assume transitivity, ambient intersections,
internal Pairing, Union, and Power for the range of E.
Every stage entry has value in that range.

**Proof.** Coded evaluation supplies the base stage.
At a successor stage examine the decoded tag. Retention
and failure use the induction hypothesis. Children use
the preceding transitivity argument. The union and pair
evaluations are admitted by Sections 16.202 and 16.203.
Trims use the ambient intersection property. Powers
use Section 16.193 and the equality of ranges for the
fixed repeated value sequence. This completes the
induction uniformly for every request index.
-/

theorem listed_child_value_admitted {M : Domain} (tr : TransitiveDomain M)
    (t : PresentedName Nat) (i : Nat)
    (ht : value (fun _ : Nat => True) t.val ∈ M) :
    value (fun _ : Nat => True) (listedChild t i).val ∈ M := by
  let : Countable (slots t.val) := countably_branching_slots t.property
  let pick := Classical.choose (exists_surjective_nat (Option (slots t.val)))
  cases get : pick i with
  | none =>
    have read : Classical.choose (exists_surjective_nat (Option (slots t.val))) i = none := get
    simpa only [listedChild, read] using ht
  | some j =>
    have child : (listedChild t i).val = childAt t.val j := by
      have read : Classical.choose (exists_surjective_nat (Option (slots t.val))) i = some j := get
      simp only [listedChild, read]
    rw [child]
    apply tr _ ht
    apply (value_mem (fun _ : Nat => True) t.val _).mpr
    exact ⟨j, trivial, rfl⟩

theorem saturated_stage_admitted (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (k i : Nat) :
    value (fun _ : Nat => True) (saturatedStage E k i).val ∈ Set.range E := by
  induction k generalizing i with
  | zero =>
    change value (fun _ : Nat => True) (codedMembershipName E 0 i) ∈ Set.range E
    rw [coded_membership_value E tr trivial]
    exact ⟨i, rfl⟩
  | succ k ih =>
    cases row : (Encodable.decode i : Option (LocalRequest Nat)) with
    | none => simpa only [saturatedStage, row] using ih 0
    | some request =>
      rcases request with ⟨tag, b, j, l⟩
      simp only [saturatedStage, row]
      match tag with
      | 0 => exact ih j
      | 1 => exact listed_child_value_admitted tr _ l (ih j)
      | 2 =>
        change value (fun _ : Nat => True) (unionTree (saturatedStage E k j).val) ∈ Set.range E
        rw [union_value nat_all_conditions_generic.1]
        exact ambient_union_admitted tr unions (ih j)
      | 3 =>
        change value (fun _ : Nat => True)
          (pairTree b (saturatedStage E k j).val (saturatedStage E k l).val) ∈ Set.range E
        rw [pair_value (A := fun _ : Nat => True) trivial]
        exact ambient_pair_admitted tr pairs (ih j) (ih l)
      | 4 =>
        change value (fun _ : Nat => True)
          (semanticTrimNat (saturatedStage E k j).val (E l)) ∈ Set.range E
        rw [nat_semantic_trim_value]
        exact intersections _ (ih j) _ ⟨l, rfl⟩
      | n + 5 =>
        change value (fun _ : Nat => True)
          (semanticPowerNat (repeatedPowerValues E) b (saturatedStage E k j).val) ∈ Set.range E
        have same := repeated_power_values_range E
        have inside := nat_semantic_power_inside (repeatedPowerValues E)
          (by rwa [same]) (by rwa [same]) (by rwa [same]) b
          (saturatedStage E k j).val (by rw [same]; exact ih j)
        rwa [same] at inside

/-!
### 16.207  Turn six kinds of requests into one literal roster

**Definition.** At the code of (n, k, i) accept the
proposed stage entry if its value equals E(n). Otherwise
use the coded seed for E(n); at a failed decoding use
the seed for E(0). This is the same admission rule
as Section 16.195 with a larger request language.

**Lemma.** The roster has the fixed repeated value
sequence, and every roster entry is a stage entry.
Indeed the value test guarantees the prescribed value
on acceptance. Both fallbacks occur at stage zero and
read the prescribed sets.

**Lemma.** Every stage entry whose value is admitted
is actually present in the roster. Choose an original
position n for that value. At the code of (n, k, i) its
proposal passes the value test. In particular every
well-formed successor request with admitted output has
its literal output in the roster.
-/

noncomputable def saturatedRoster (E : Nat → ZFSet.{0}) (j : Nat) : NameTree Nat := by
  classical
  exact match (Encodable.decode j : Option (Nat × Nat × Nat)) with
    | none => codedMembershipName E 0 0
    | some (n, k, i) =>
      if value (fun _ : Nat => True) (saturatedStage E k i).val = E n then
        (saturatedStage E k i).val
      else codedMembershipName E 0 n

theorem saturated_roster_value (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (i : Nat) :
    value (fun _ : Nat => True) (saturatedRoster E i) = repeatedPowerValues E i := by
  classical
  cases row : (Encodable.decode i : Option (Nat × Nat × Nat)) with
  | none =>
    simpa only [saturatedRoster, repeatedPowerValues, row] using
      coded_membership_value E tr (A := fun _ : Nat => True) (b := 0) trivial 0
  | some data =>
    rcases data with ⟨n, k, j⟩
    simp only [saturatedRoster, repeatedPowerValues, row]
    split
    · assumption
    · exact coded_membership_value E tr (A := fun _ : Nat => True) (b := 0) trivial n

theorem saturated_roster_has_stage (E : Nat → ZFSet.{0}) {t : NameTree Nat}
    (ht : t ∈ Set.range (saturatedRoster E)) :
    ∃ k i, (saturatedStage E k i).val = t := by
  classical
  obtain ⟨n, rfl⟩ := ht
  cases row : (Encodable.decode n : Option (Nat × Nat × Nat)) with
  | none => exact ⟨0, 0, by simp only [saturatedStage, saturatedRoster, row]⟩
  | some data =>
    rcases data with ⟨v, k, i⟩
    by_cases e : value (fun _ : Nat => True) (saturatedStage E k i).val = E v
    · exact ⟨k, i, by simp only [saturatedRoster, row, ite_eq_left e]⟩
    · exact ⟨0, v, by simp only [saturatedStage, saturatedRoster, row, ite_eq_right e]⟩

theorem saturated_stage_listed (E : Nat → ZFSet.{0}) (k i : Nat)
    (inside : value (fun _ : Nat => True) (saturatedStage E k i).val ∈ Set.range E) :
    (saturatedStage E k i).val ∈ Set.range (saturatedRoster E) := by
  classical
  obtain ⟨n, eq⟩ := inside
  refine ⟨Encodable.encode (n, k, i), ?_⟩
  simp only [saturatedRoster, Encodable.encodek, ite_eq_left eq.symm]

/-!
### 16.208  Close the local constructors together

**Theorem.** Under the hypotheses of Section 16.206,
the saturated roster has exactly the source value
domain. Its range is closed under literal children,
pairs and unions.

**Proof.** Each roster position reads its prescribed
value, and the prescribed sequence enumerates exactly
the source. For each requested child, take a stage
entry for the parent and a slot code given by Section
16.54. A tag-one request then produces the literal
child. For a pair take stages for the two inputs and
retain them up to the maximum of those stages. The
tag-three request there produces the requested tree.
The tag-two union request needs only the stage of its
one input. In every case Section 16.206 admits the
value of the output, so Section 16.207 puts its name
in the roster.
-/

theorem saturated_roster_value_domain (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) :
    valueDomain (fun _ : Nat => True) (Set.range (saturatedRoster E)) = Set.range E := by
  rw [← repeated_power_values_range E]
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, eq⟩
    exact ⟨i, (saturated_roster_value E tr i).symm.trans eq⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, saturated_roster_value E tr i⟩

theorem saturated_request_listed (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (k : Nat) (request : LocalRequest Nat) :
    (saturatingRequest E (saturatedStage E k) request).val ∈ Set.range (saturatedRoster E) := by
  rw [← saturated_stage_request]
  exact saturated_stage_listed E _ _
    (saturated_stage_admitted E tr pairs unions intersections powers _ _)

theorem saturated_roster_local_closures (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) :
    ClosedNames (Set.range (saturatedRoster E)) ∧ PairClosed (Set.range (saturatedRoster E)) ∧
      ∀ t ∈ Set.range (saturatedRoster E), unionTree t ∈ Set.range (saturatedRoster E) := by
  have request := saturated_request_listed E tr pairs unions intersections powers
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, i, rfl⟩ := saturated_roster_has_stage E ht
    intro slot
    obtain ⟨j, hit⟩ := listedChild_hits (saturatedStage E k i) slot
    rw [← hit]
    exact request k (1, 0, i, j)
  · intro p s hs t ht
    obtain ⟨k, i, si⟩ := saturated_roster_has_stage E hs
    obtain ⟨l, j, tj⟩ := saturated_roster_has_stage E ht
    obtain ⟨u, su⟩ := saturated_stage_retained E (le_max_left k l) i
    obtain ⟨v, tv⟩ := saturated_stage_retained E (le_max_right k l) j
    rw [← (congrArg Subtype.val su).trans si, ← (congrArg Subtype.val tv).trans tj]
    exact request (max k l) (3, p, u, v)
  · intro t ht
    obtain ⟨k, i, rfl⟩ := saturated_roster_has_stage E ht
    exact request k (2, 0, i, 0)

/-!
### 16.209  The enlarged roster still contains the literal power trees

**Theorem.** In the same roster, every literal trim and
every literal Power name are present.

**Proof.** Use a stage for the first input in a trim.
Its second input has value in the source by Section
16.208. Pick a source index reading that value. The
tag-four request produces the literal trim by Section
16.189. For Power, a tag-five request uses the fixed
repeated value sequence. This sequence is the list of
values of the new roster position by position, by
Section 16.207. Section 16.190 therefore identifies the
output with the exact Power tree for the new roster.
The argument uses no permanence claim about the old
roster's presentations.
-/

theorem saturated_roster_trim_and_power (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) :
    PowerClosed (saturatedRoster E) ∧
      ∀ t ∈ Set.range (saturatedRoster E), ∀ s ∈ Set.range (saturatedRoster E),
        trimTree (Set.range (saturatedRoster E)) t s ∈ Set.range (saturatedRoster E) := by
  have request := saturated_request_listed E tr pairs unions intersections powers
  constructor
  · intro p t ht
    obtain ⟨k, i, rfl⟩ := saturated_roster_has_stage E ht
    rw [nat_power_presentation]
    have seq : value (fun _ : Nat => True) ∘ saturatedRoster E = repeatedPowerValues E :=
      funext (saturated_roster_value E tr)
    rw [seq]
    exact request k (5, p, i, 0)
  · intro t ht s hs
    obtain ⟨k, i, rfl⟩ := saturated_roster_has_stage E ht
    have inside : value (fun _ : Nat => True) s ∈ Set.range E := by
      rw [← saturated_roster_value_domain E tr]
      exact ⟨s, hs, rfl⟩
    obtain ⟨n, read⟩ := inside
    rw [nat_trim_presentation, ← read]
    exact request k (4, 0, i, n)

/-!
### 16.210  Exercise. Obtain five literal closures in one reading

**Problem.** Produce a countable transitive reading of
the displayed fixed theory and schemes, and a roster
over the natural-number conditions whose value domain
is exactly that reading. Require simultaneous literal
closure under children, pairs, unions, Power, and cuts.

**Difficulty.** ★★★★★

**Conceptual hint.** Use the countable reading of Section
16.175. The roster changes the objects used to name
sets without changing which sets are obtained.

**Strategy.** Read Pairing, Union, and Power theorems
of the language in the source domain. Use the fixed
enumeration of its sets in Section 16.205 and save
Separation for the very end.

**Solution.** Take the countable transitive reading
and choose an enumeration of its nonempty domain.
The sentences for Pairing, Union and Power give the
three internal closure properties. Section 16.198
supplies ambient intersections. Apply Sections 16.208
and 16.209 to this enumeration. The resulting roster
has exactly the source value domain. It already contains
literal trims of its entries, so apply Section 16.200
with the Separation scheme of the same domain. This
gives every literal cut without changing the roster.

The conclusion leaves the particular ordinal collector
of Section 10.49 and the search and output constructions
open. For the latter constructions the choice or order
of an actual name can matter, even when its value is
already present.
-/

theorem book_theory_has_local_saturated_roster :
    ∃ (M : Domain) (L : Nat → NameTree Nat),
      M.Countable ∧ TransitiveDomain M ∧ Realizes M (FixedPart ∪ SchemaPart) ∧
      valueDomain (fun _ : Nat => True) (Set.range L) = M ∧
      ClosedNames (Set.range L) ∧ PairClosed (Set.range L) ∧
      (∀ t ∈ Set.range L, unionTree t ∈ Set.range L) ∧
      PowerClosed L ∧ CutClosed (Set.range L) := by
  obtain ⟨M, small, tr, model⟩ := countable_transitive_fixed_theory_reading
  obtain ⟨b, hb⟩ := model.1
  let a : Nat → ZFSet.{0} := fun _ => b
  have pairIn : pairingF ∈ FixedPart ∪ SchemaPart := Or.inl (Or.inr (Or.inl rfl))
  have unionIn : unionF ∈ FixedPart ∪ SchemaPart := Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  have powerIn : powerF ∈ FixedPart ∪ SchemaPart :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have pairs := (pairing_read M a).mp (model.2 a (fun _ => hb) pairingF pairIn)
  have unions := (union_read M a).mp (model.2 a (fun _ => hb) unionF unionIn)
  have powers := (power_read M a).mp (model.2 a (fun _ => hb) powerF powerIn)
  obtain ⟨E, rangeEq⟩ := small.exists_eq_range model.1
  have eTr : TransitiveDomain (Set.range E) := by rwa [← rangeEq]
  have ePairs : PairsInside (Set.range E) := by rwa [← rangeEq]
  have eUnions : UnionsInside (Set.range E) := by rwa [← rangeEq]
  have eInter : IntersectionsInside (Set.range E) := by
    rw [← rangeEq]
    exact intersections_from_theory tr model
  have ePower : PowersInside (Set.range E) := by rwa [← rangeEq]
  have exactDomain := (saturated_roster_value_domain E eTr).trans rangeEq.symm
  obtain ⟨children, pairClosed, unionClosed⟩ :=
    saturated_roster_local_closures E eTr ePairs eUnions eInter ePower
  obtain ⟨powerClosed, trims⟩ :=
    saturated_roster_trim_and_power E eTr ePairs eUnions eInter ePower
  have separation : SeparationScheme
      (valueDomain (fun _ : Nat => True) (Set.range (saturatedRoster E))) := by
    rw [exactDomain]
    exact separation_from_displayed_theory model
  exact ⟨M, saturatedRoster E, small, tr, model, exactDomain,
    children, pairClosed, unionClosed, powerClosed,
    nat_cut_closed_of_trim_and_separation _ children trims separation⟩

/-!
### 16.211  A first hit uses a first occurrence of its value

**Definition.** Position n is a first occurrence in a
sequence E if no earlier position has value E(n).

**Lemma.** A first hit in a set is a first occurrence.
If an earlier position had the same value it would
also belong to the set, contradicting firstness.

**Lemma.** At the singleton of E(n), the converse holds.
The entry n is an element of this singleton. An earlier
entry could belong to it only by having the same
value. Consequently the singleton tests exactly which
positions can occur as first hits for some set.
-/

def FirstOccurrence (E : Nat → ZFSet.{0}) (n : Nat) : Prop :=
  ∀ j < n, E j ≠ E n

theorem first_in_is_first_occurrence {E : Nat → ZFSet.{0}} {b : ZFSet.{0}} {n : Nat}
    (hit : FirstIn E b n) : FirstOccurrence E n := by
  intro j hj eq
  exact hit.2 j hj (eq ▸ hit.1)

theorem singleton_first_iff_first_occurrence (E : Nat → ZFSet.{0}) (n : Nat) :
    FirstIn E ({E n} : ZFSet.{0}) n ↔ FirstOccurrence E n := by
  refine ⟨first_in_is_first_occurrence, ?_⟩
  intro first
  refine ⟨ZFSet.mem_singleton.mpr rfl, ?_⟩
  intro j hj member
  exact first j hj (ZFSet.mem_singleton.mp member)

/-!
### 16.212  Read the search slots in the natural-number order

**Lemma.** Fix an admitted input t of a child-closed
roster L. At any condition p, a search slot with indices
m and n is eligible exactly when the value of L(m)
is a block in the value of t and n is its first hit
in the indexed value sequence.

**Proof.** The search assignment lies in the roster by
Section 10.98. Section 16.199 reads the forced search
test as the evaluation of its formula. Section 10.98
identifies this evaluation with the membership and
first-hit tests. The resulting condition is independent
of p.

**Definition.** The semantic search tree takes a value
sequence, a supplied name at each position, and the
value of the input. Its slots are the two indices and
an arbitrary condition satisfying the tests just read.
Its child is the supplied name at the second index.
-/

theorem nat_search_test_read (L : Nat → NameTree Nat)
    (closed : ClosedNames (Set.range L)) {t : NameTree Nat} (ht : t ∈ Set.range L)
    (m n p : Nat) :
    forcesFormula (Set.range L) (firstTest n) (searchEnv L t m) p ↔
      value (fun _ : Nat => True) (L m) ∈ value (fun _ : Nat => True) t ∧
        FirstIn (value (fun _ : Nat => True) ∘ L) (value (fun _ : Nat => True) (L m)) n := by
  exact (nat_roster_forcing_read _ closed _ _ (search_on ht m) p).trans
    (first_test_read L t (fun _ : Nat => True) n m)

def semanticSearchNat (E : Nat → ZFSet.{0}) (names : Nat → NameTree Nat)
    (x : ZFSet.{0}) : NameTree Nat :=
  guarded
    (fun d : Σ m : Nat, Σ n : Nat, {_p : Nat // E m ∈ x ∧ FirstIn E (E m) n} =>
      d.2.2.val)
    (fun d => names d.2.1)

theorem nat_search_presentation (L : Nat → NameTree Nat)
    (closed : ClosedNames (Set.range L)) {t : NameTree Nat} (ht : t ∈ Set.range L) :
    selectTree L t =
      semanticSearchNat (value (fun _ : Nat => True) ∘ L) L (value (fun _ : Nat => True) t) := by
  let A : Nat → Prop := fun _ => True
  have table :
      (fun (m n p : Nat) => forcesFormula (Set.range L) (firstTest n) (searchEnv L t m) p) =
      fun m n _ => value A (L m) ∈ value A t ∧ FirstIn (value A ∘ L) (value A (L m)) n := by
    funext m n p
    exact propext (nat_search_test_read L closed ht m n p)
  let tree (test : Nat → Nat → Nat → Prop) : NameTree Nat :=
    guarded (fun d : Σ m : Nat, Σ n : Nat, {p : Nat // test m n p} => d.2.2.val)
      (fun d => L d.2.1)
  exact congrArg tree table

/-!
### 16.213  Exercise. Changing only later copies preserves the literal search

**Problem.** Suppose two child-closed rosters L and K
have identical value sequences. Suppose also that L(n)
and K(n) are the same literal tree at every first
occurrence in this sequence. Let t be an admitted
input in L and u an admitted input in K, of equal
value. Prove that the two search trees are identical.

**Difficulty.** ★★★★★

**Conceptual hint.** Equality of value sequences fixes
the slot tests, but it does not by itself identify
the child trees.

**Strategy.** Use the semantic presentation of Section
16.212 first. Then apply the first-occurrence result
to the second index of an eligible slot.

**Solution.** The semantic trees have the same slots
and the same guards because their value sequences and
input values coincide. An eligible slot carries the
proof that its second index is a first hit. Section
16.211 turns this into a first-occurrence certificate.
The hypothesis on literal representatives identifies
the children at that index. Equality of the two child
functions proves equality of the guarded trees.

This explains which reserved positions must be kept
fixed before issuing literal search requests. It
does not by itself put the resulting search tree
into the range of either roster.
-/

theorem semantic_search_first_occurrence_congr (E : Nat → ZFSet.{0})
    {L K : Nat → NameTree Nat} (h : ∀ n, FirstOccurrence E n → L n = K n)
    (x : ZFSet.{0}) :
    semanticSearchNat E L x = semanticSearchNat E K x := by
  unfold semanticSearchNat
  congr 1
  funext slot
  exact h slot.2.1 (first_in_is_first_occurrence slot.2.2.property.2)

theorem literal_search_first_occurrence_congr {L K : Nat → NameTree Nat}
    (lClosed : ClosedNames (Set.range L)) (kClosed : ClosedNames (Set.range K))
    (same : value (fun _ : Nat => True) ∘ L = value (fun _ : Nat => True) ∘ K)
    (fixed : ∀ n, FirstOccurrence (value (fun _ : Nat => True) ∘ L) n → L n = K n)
    {t u : NameTree Nat} (ht : t ∈ Set.range L) (hu : u ∈ Set.range K)
    (input : value (fun _ : Nat => True) t = value (fun _ : Nat => True) u) :
    selectTree L t = selectTree K u := by
  rw [nat_search_presentation L lClosed ht, nat_search_presentation K kClosed hu, ← same, input]
  exact semantic_search_first_occurrence_congr _ fixed _

end MathBooks.Forcing
