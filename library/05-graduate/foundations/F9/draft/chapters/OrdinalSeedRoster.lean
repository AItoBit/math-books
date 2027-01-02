import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.230  A membership collapse fixes a transitive seed

Let a list of ambient sets be coded by points of a
small type. Pull membership back along their value
map. If the list contains a transitive domain S,
the collapse does not change any point's value in S.

**Proof.** Induct down the pulled-back membership
relation. Fix a point a whose value belongs to S.
A member of its collapsed value comes from a predecessor
b. The ambient value of b is in S by transitivity, so
the induction hypothesis identifies its collapsed value
with that ambient value. Conversely any member of the
ambient value of a belongs to S. The inclusion of S
in the coded range supplies its predecessor b, and
the induction hypothesis again identifies the two values.
Extensionality proves the assertion. This argument
does not require the entire coded domain to be transitive.
-/

theorem collapse_fixes_transitive_seed {I : Type} (e : I → ZFSet.{0})
    {S : Domain} (tr : TransitiveDomain S) (covered : S ⊆ Set.range e)
    (a : I) (inside : e a ∈ S) :
    membershipCollapse (InvImage.wf e ZFSet.mem_wf) a = e a := by
  let r : I → I → Prop := fun x y => e x ∈ e y
  let wf : WellFounded r := InvImage.wf e ZFSet.mem_wf
  change membershipCollapse wf a = e a
  refine wf.induction
    (C := fun a => e a ∈ S → membershipCollapse wf a = e a) a ?_ inside
  intro x ih hx
  apply ZFSet.ext
  intro z
  rw [membership_collapse_mem]
  constructor
  · rintro ⟨y, rel, read⟩
    have eq := ih y rel (tr _ hx _ rel)
    exact (eq.symm.trans read) ▸ rel
  · intro mem
    have hz := tr _ hx _ mem
    obtain ⟨y, iy⟩ := covered hz
    have rel : r y x := by change e y ∈ e x; rwa [iy]
    exact ⟨y, rel, (ih y rel (iy.symm ▸ hz)).trans iy⟩

/-!
### 16.231  Build a countable reading without losing the seed

**Theorem.** A transitive ambient reading with a
nonempty countable transitive subdomain S has a
countable transitive reading containing S.

**Proof.** Enumerate S and start the witness hull
with that enumeration. Its members satisfy the theory
by Section 16.171. Use the first positions as codes.
Pulling ambient membership back makes the relation
well founded. The witness-hull extensionality result
makes it extensional because every hull element has
such a code. Transport the theory along the injective
value map and collapse the relation as in Section
16.174.

The hull keeps every seed value. The preceding
section fixes each of these values in the collapse,
so the resulting transitive range contains all of S.
Its countability follows from the countability of the
index subtype.
-/

theorem source_hull_keeps_transitive_reading_seed {M S : Domain} {Γ : Set Formula}
    (transitive : TransitiveDomain M) (ambient : Realizes M Γ)
    (small : S.Countable) (nonempty : S.Nonempty)
    (seedTransitive : TransitiveDomain S) (seedInside : S ⊆ M) :
    ∃ N : Domain, N.Countable ∧ TransitiveDomain N ∧ Realizes N Γ ∧ S ⊆ N := by
  obtain ⟨seed, rangeEq⟩ := small.exists_eq_range nonempty
  have inside : ParametersIn M seed := fun j => seedInside (rangeEq.symm ▸ ⟨j, rfl⟩)
  let L := sourceHullList M seed
  let e : SourceHullIndex L → ZFSet.{0} := fun n => L n.val
  let r : SourceHullIndex L → SourceHullIndex L → Prop := fun x y => e x ∈ e y
  let wf : WellFounded r := InvImage.wf e ZFSet.mem_wf
  have extensional : ∀ x y, (∀ z, r z x ↔ r z y) → x = y := by
    intro x y same
    apply source_hull_index_injective L
    apply source_hull_extensional M seed inside transitive _ ⟨x.val, rfl⟩ _ ⟨y.val, rfl⟩
    intro z hz
    obtain ⟨n, read⟩ := source_hull_first_index L hz
    rw [← read]
    exact same n
  have model := source_hull_realizes M seed inside ambient
  have range_e : Set.range e = Set.range L := source_hull_index_range L
  have valid (v : Nat → SourceHullIndex L) (f : Formula) (hf : f ∈ Γ) :
      evaluateMembershipRelation r f v := by
    apply (embedded_membership_reads e (source_hull_index_injective L) f v).mpr
    rw [range_e]
    exact model.2 _ (fun j => ⟨(v j).val, rfl⟩) f hf
  obtain ⟨first, _⟩ := source_hull_first_index L (z := L 0) ⟨0, rfl⟩
  obtain ⟨trN, reads⟩ := membership_collapse_realizes wf extensional first Γ valid
  refine ⟨Set.range (membershipCollapse wf), Set.countable_range _, trN, reads, ?_⟩
  have covered : S ⊆ Set.range e := by
    rw [range_e, rangeEq]
    exact source_hull_keeps_seed M seed
  intro z hz
  obtain ⟨j, eq⟩ := covered hz
  exact ⟨j, (collapse_fixes_transitive_seed e seedTransitive covered j (eq.symm ▸ hz)).trans eq⟩

/-!
### 16.232  Preserve the actual finite ordinals and their collector

**Construction.** Seed the ambient reading with the
set of finite ordinals together with their collector.
The seed is countable and nonempty. It is transitive
because a member of the collector is finite and the
finite ordinals themselves form a transitive domain.

**Corollary.** The displayed fixed sentences and schemes
have a countable transitive reading containing the
actual ordinal collector value and every finite ordinal.

**Proof.** Use the ambient reading of Section 16.32
and apply Section 16.231 with this seed. The two
containment conclusions are the two parts of the seed.
No identification of literal name presentations follows
from this argument about set values.
-/

noncomputable def ordinalReadingSeed : Domain := insert collectedOmega finitePart

theorem ordinal_reading_seed_transitive : TransitiveDomain ordinalReadingSeed := by
  intro x hx z hz
  rcases Set.mem_insert_iff.mp hx with eq | finite
  · rw [eq] at hz
    exact Set.mem_insert_of_mem _ ((mem_collected_omega z).mp hz)
  · exact Set.mem_insert_of_mem _ (finitePart_transitive x finite z hz)

theorem book_reading_contains_ordinals :
    ∃ M : Domain, M.Countable ∧ TransitiveDomain M ∧ Realizes M (FixedPart ∪ SchemaPart) ∧
      collectedOmega ∈ M ∧ ∀ n, finiteOrd n ∈ M := by
  have small : ordinalReadingSeed.Countable := (Set.countable_range finiteOrd).insert _
  have nonempty : ordinalReadingSeed.Nonempty :=
    ⟨collectedOmega, Set.mem_insert _ _⟩
  obtain ⟨M, c, tr, model, incl⟩ :=
    source_hull_keeps_transitive_reading_seed (M := Set.univ)
      (fun _ _ _ _ => trivial) ambient_reading small nonempty
      ordinal_reading_seed_transitive (fun _ _ => trivial)
  exact ⟨M, c, tr, model, incl (Set.mem_insert _ _),
    fun n => incl (Set.mem_insert_of_mem _ ⟨n, rfl⟩)⟩

/-!
### 16.233  The literal collector has the same value at every guard

**Lemma.** Under the all-accepting predicate the literal
collector at any natural-number guard evaluates to the
seeded collector value.

**Proof.** In both cases the membership test says that
the member is a finite ordinal. Section 10.49 reads
the literal collector under selection, and Section
16.117 reads the seeded value. Extensionality identifies
the outputs. Hence every such collector value is inside
any source domain that contains the seeded value.

The countable branching of its exact check-name
presentations is a separate condition. Section 16.53
gives countably branching indexed presentations with
the same evaluated value.
-/

theorem nat_collect_ord_value (b : Nat) :
    value (fun _ : Nat => True) (collectOrd b) = collectedOmega :=
  ZFSet.ext fun z => (collectOrd_mem (B := fun _ : Nat => True) (b := b) trivial z).trans
    (mem_collected_omega z).symm

/-!
### 16.234  Request evaluation depends only on admitted values

**Lemma.** Take any sequence of countably branching
names all of whose values lie in the source range.
Under the local closure and search admission assumptions
of Section 16.221, every reserved request has an
admitted value.

**Proof.** Read the tag. A retention or child request
uses the admitted input and, for a child, transitivity.
Union and Pairing give the ambient operations by
Sections 16.202 and 16.203. A trim reads an intersection.
For Power, use that the reserved profile still has the
source range. The last tag gives the admitted first-hit
range. No hypothesis about the stages that produced the
input names is needed.
-/

theorem reserved_request_value_inside (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (L : Nat → PresentedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (L i).val ∈ Set.range E)
    (request : LocalRequest Nat) :
    value (fun _ : Nat => True) (reservedRequest E L request).val ∈ Set.range E := by
  rcases request with ⟨tag, b, j, l⟩
  match tag with
  | 0 => exact live j
  | 1 => exact listed_child_value_admitted tr _ l (live j)
  | 2 =>
    change value (fun _ : Nat => True) (unionTree (L j).val) ∈ Set.range E
    rw [union_value nat_all_conditions_generic.1]
    exact ambient_union_admitted tr unions (live j)
  | 3 =>
    change value (fun _ : Nat => True) (pairTree b (L j).val (L l).val) ∈ Set.range E
    rw [pair_value (A := fun _ : Nat => True) trivial]
    exact ambient_pair_admitted tr pairs (live j) (live l)
  | 4 =>
    change value (fun _ : Nat => True) (semanticTrimNat (L j).val (E l)) ∈ Set.range E
    rw [nat_semantic_trim_value]
    exact intersections _ (live j) _ ⟨l, rfl⟩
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
### 16.235  Interleave an additional list of seed names

**Construction.** Keep the original coded seed at each
even index of stage zero. At an odd index put the
corresponding member of an additional list of presented
names. Use the same reserved requests at all subsequent
stages. This interleaving concerns stages, while the
even positions in the final roster still have the
original fixed meaning from Section 16.215.

**Lemma.** If the additional seed values belong to the
source, every stage name has admitted value. At stage
zero read the chosen seed list, and at a later stage
apply Section 16.234 to its input stage. An undecodable
request keeps an earlier entry. Retention gives every
old entry a position at each later stage.
-/

noncomputable def interleavedSeed (E : Nat → ZFSet.{0})
    (extra : Nat → PresentedName Nat) (i : Nat) : PresentedName Nat :=
  if i % 2 = 0 then ⟨codedMembershipName E 0 (i / 2),
    coded_membership_countably_branching E 0 (i / 2)⟩ else extra (i / 2)

theorem interleaved_seed_even (E : Nat → ZFSet.{0}) (extra : Nat → PresentedName Nat)
    (i : Nat) : (interleavedSeed E extra (2 * i)).val = codedMembershipName E 0 i := by
  have p : (2 * i) % 2 = 0 := by omega
  have d : (2 * i) / 2 = i := by omega
  simp only [interleavedSeed, p, ite_true, d]

theorem interleaved_seed_odd (E : Nat → ZFSet.{0}) (extra : Nat → PresentedName Nat)
    (i : Nat) : interleavedSeed E extra (2 * i + 1) = extra i := by
  have p : (2 * i + 1) % 2 ≠ 0 := by omega
  have d : (2 * i + 1) / 2 = i := by omega
  simp only [interleavedSeed, ite_eq_right p, d]

noncomputable def interleavedStage (E : Nat → ZFSet.{0})
    (extra : Nat → PresentedName Nat) : Nat → Nat → PresentedName Nat
  | 0 => interleavedSeed E extra
  | k + 1 => fun n =>
    match Encodable.decode n with
    | none => interleavedStage E extra k 0
    | some request => reservedRequest E (interleavedStage E extra k) request

theorem interleaved_stage_request (E : Nat → ZFSet.{0}) (extra : Nat → PresentedName Nat)
    (k : Nat) (request : LocalRequest Nat) :
    interleavedStage E extra (k + 1) (Encodable.encode request) =
      reservedRequest E (interleavedStage E extra k) request := by
  simp only [interleavedStage, Encodable.encodek]

theorem interleaved_stage_keeps (E : Nat → ZFSet.{0}) (extra : Nat → PresentedName Nat)
    {k l : Nat} (h : k ≤ l) (i : Nat) :
    ∃ j, interleavedStage E extra l j = interleavedStage E extra k i := by
  induction h with
  | refl => exact ⟨i, rfl⟩
  | @step l _ ih =>
    obtain ⟨j, hj⟩ := ih
    let request : LocalRequest Nat := (0, 0, j, 0)
    refine ⟨Encodable.encode request, ?_⟩
    rw [interleaved_stage_request]
    exact hj

theorem interleaved_stage_admitted (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (extra : Nat → PresentedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (extra i).val ∈ Set.range E)
    (k i : Nat) :
    value (fun _ : Nat => True) (interleavedStage E extra k i).val ∈ Set.range E := by
  induction k generalizing i with
  | zero =>
    simp only [interleavedStage, interleavedSeed]
    split
    · change value (fun _ : Nat => True) (codedMembershipName E 0 (i / 2)) ∈ Set.range E
      rw [coded_membership_value E tr trivial]
      exact ⟨i / 2, rfl⟩
    · exact live _
  | succ k ih =>
    cases row : (Encodable.decode i : Option (LocalRequest Nat)) with
    | none => simpa only [interleavedStage, row] using ih 0
    | some request =>
      simp only [interleavedStage, row]
      exact reserved_request_value_inside E tr pairs unions intersections powers search _ ih request

/-!
### 16.236  Extra seeds survive without changing reserved positions

**Definition.** Form the roster by applying the admission
rule of Section 16.215 to the interleaved stages.

**Lemmas.** Its value domain is exactly the source.
It contains every extra seed with admitted value, and
every literal successor request under the hypotheses
of Section 16.235. Every final roster name occurs at
a stage.

**Proof.** The domain calculation is Section 16.215.
Use odd indices at stage zero to retain the extra
seeds. Encode a successor request and use its admitted
stage value in the retention rule. Conversely an
accepted proposal already comes from a stage. Its
fallback is a coded basis name, which appears at an
even index of stage zero.
-/

noncomputable def interleavedRoster (E : Nat → ZFSet.{0})
    (extra : Nat → PresentedName Nat) : Nat → NameTree Nat :=
  reservedRoster E (fun k i => (interleavedStage E extra k i).val)

theorem interleaved_roster_domain (E : Nat → ZFSet.{0})
    (extra : Nat → PresentedName Nat) (tr : TransitiveDomain (Set.range E)) :
    valueDomain (fun _ : Nat => True) (Set.range (interleavedRoster E extra)) =
      Set.range E :=
  reserved_roster_domain E _ tr

theorem interleaved_roster_has_stage (E : Nat → ZFSet.{0})
    (extra : Nat → PresentedName Nat) {t : NameTree Nat}
    (ht : t ∈ Set.range (interleavedRoster E extra)) :
    ∃ k i, (interleavedStage E extra k i).val = t := by
  obtain ⟨j, rfl⟩ := ht
  unfold interleavedRoster reservedRoster
  split
  · exact ⟨0, 2 * reservedIndex j, interleaved_seed_even E extra _⟩
  · dsimp only
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨0, 2 * reservedIndex j, interleaved_seed_even E extra _⟩

theorem interleaved_roster_contains_extra (E : Nat → ZFSet.{0})
    (extra : Nat → PresentedName Nat) (i : Nat)
    (live : value (fun _ : Nat => True) (extra i).val ∈ Set.range E) :
    (extra i).val ∈ Set.range (interleavedRoster E extra) := by
  have eq : interleavedStage E extra 0 (2 * i + 1) = extra i :=
    interleaved_seed_odd E extra i
  rw [← eq]
  exact reserved_roster_retains E _ 0 (2 * i + 1) (by rwa [eq])

theorem interleaved_request_present (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (extra : Nat → PresentedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (extra i).val ∈ Set.range E)
    (k : Nat) (request : LocalRequest Nat) :
    (reservedRequest E (interleavedStage E extra k) request).val ∈
      Set.range (interleavedRoster E extra) := by
  rw [← interleaved_stage_request]
  exact reserved_roster_retains E _ _ _
    (interleaved_stage_admitted E tr pairs unions intersections powers search extra live _ _)

/-!
### 16.237  Literal closure is compatible with the extra seeds

**Theorem.** Under the source hypotheses of Sections
16.221 and 16.235 the interleaved roster has literal
child, pair, union, Power, trim and search closure.

**Proof.** A child is obtained by an optional-slot code.
A binary request uses retention to place both inputs
in the same stage, and a union uses its input's stage.
Each request belongs to the final roster by Section
16.236. For Power the reserved value sequence is the
actual roster profile. For a trim the second name's
value comes from a source position. For search the
coded basis still occupies the first occurrences,
so Section 16.216 gives the same literal tree as the
reserved request. These are all assertions about the
one interleaved roster.
-/

theorem interleaved_roster_local_closures (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (extra : Nat → PresentedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (extra i).val ∈ Set.range E) :
    ClosedNames (Set.range (interleavedRoster E extra)) ∧
      PairClosed (Set.range (interleavedRoster E extra)) ∧
      (∀ t ∈ Set.range (interleavedRoster E extra), unionTree t ∈
        Set.range (interleavedRoster E extra)) := by
  have request := interleaved_request_present E tr pairs unions intersections powers search extra live
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, i, rfl⟩ := interleaved_roster_has_stage E extra ht
    intro slot
    obtain ⟨j, hit⟩ := listedChild_hits (interleavedStage E extra k i) slot
    rw [← hit]
    exact request k (1, 0, i, j)
  · intro p s hs t ht
    obtain ⟨k, i, si⟩ := interleaved_roster_has_stage E extra hs
    obtain ⟨l, j, tj⟩ := interleaved_roster_has_stage E extra ht
    obtain ⟨u, su⟩ := interleaved_stage_keeps E extra (le_max_left k l) i
    obtain ⟨v, tv⟩ := interleaved_stage_keeps E extra (le_max_right k l) j
    rw [← (congrArg Subtype.val su).trans si, ← (congrArg Subtype.val tv).trans tj]
    exact request (max k l) (3, p, u, v)
  · intro t ht
    obtain ⟨k, i, rfl⟩ := interleaved_roster_has_stage E extra ht
    exact request k (2, 0, i, 0)

theorem interleaved_roster_template_closures (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (extra : Nat → PresentedName Nat)
    (live : ∀ i, value (fun _ : Nat => True) (extra i).val ∈ Set.range E) :
    PowerClosed (interleavedRoster E extra) ∧ SearchClosed (interleavedRoster E extra) ∧
      ∀ t ∈ Set.range (interleavedRoster E extra), ∀ s ∈ Set.range (interleavedRoster E extra),
        trimTree (Set.range (interleavedRoster E extra)) t s ∈
          Set.range (interleavedRoster E extra) := by
  have request := interleaved_request_present E tr pairs unions intersections powers search extra live
  have closed := (interleaved_roster_local_closures E tr pairs unions intersections powers search extra live).1
  refine ⟨?_, ?_, ?_⟩
  · intro p t ht
    obtain ⟨k, i, rfl⟩ := interleaved_roster_has_stage E extra ht
    rw [nat_power_presentation]
    have seq : value (fun _ : Nat => True) ∘ interleavedRoster E extra = reservedValues E :=
      funext (reserved_roster_value E _ tr)
    rw [seq]
    exact request k (5, p, i, 0)
  · intro t ht
    rw [show selectTree (interleavedRoster E extra) t =
        semanticSearchNat (reservedValues E) (reservedBasis E) (value (fun _ : Nat => True) t) from
        reserved_literal_search E _ tr closed ht]
    obtain ⟨k, i, rfl⟩ := interleaved_roster_has_stage E extra ht
    exact request k (6, 0, i, 0)
  · intro t ht s hs
    obtain ⟨k, i, rfl⟩ := interleaved_roster_has_stage E extra ht
    have inside : value (fun _ : Nat => True) s ∈ Set.range E := by
      rw [← interleaved_roster_domain E extra tr]
      exact ⟨s, hs, rfl⟩
    obtain ⟨n, read⟩ := inside
    rw [nat_trim_presentation, ← read]
    exact request k (4, 0, i, n)

/-!
### 16.238  Exercise. Obtain FixedClosure with the specified literal collectors

**Problem.** Suppose a source enumeration satisfies the
local and first-range hypotheses and contains the actual
ordinal collector value. Assume that each literal
collector has a countably branching presentation, and
that Separation holds on the source. Obtain the exact
source domain, every clause of FixedClosure and literal
cut closure on a single roster.

**Difficulty.** ★★★★★

**Conceptual hint.** The extra seed condition concerns
the literal trees, while the admission check concerns
only their values.

**Strategy.** Use the specified collector at each guard
as an extra seed. Verify its value, then use the
interleaved roster's trim closure and transport Separation.

**Solution.** Section 16.233 puts the value of every
specified collector in the source. Present each literal
tree with the branching hypothesis and put the resulting
list among the extra seeds. Section 16.236 retains each
one. Together with the literal closures of Section
16.237 this proves FixedClosure. The value-domain equality
transports Separation, and the trim theorem gives cuts
by Section 16.200.

The theorem accounts for the specified collector itself,
subject to the branching hypothesis. It leaves the proof
of that hypothesis for the chosen check-name construction,
first-range admission for an arbitrary source and the
literal output clause open.
-/

theorem interleaved_literal_collectors_fixed_closure (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (search : FirstRangesInside (reservedValues E))
    (omegaInside : collectedOmega ∈ Set.range E)
    (branching : ∀ b : Nat, CountablyBranching (collectOrd b))
    (separation : SeparationScheme (Set.range E)) :
    ∃ L : Nat → NameTree Nat, valueDomain (fun _ : Nat => True) (Set.range L) = Set.range E ∧
      FixedClosure L ∧ CutClosed (Set.range L) := by
  let extra : Nat → PresentedName Nat := fun b => ⟨collectOrd b, branching b⟩
  have live i : value (fun _ : Nat => True) (extra i).val ∈ Set.range E := by
    change value (fun _ : Nat => True) (collectOrd i) ∈ Set.range E
    rwa [nat_collect_ord_value]
  obtain ⟨closed, pairClosed, unionClosed⟩ :=
    interleaved_roster_local_closures E tr pairs unions intersections powers search extra live
  obtain ⟨powerClosed, searchClosed, trims⟩ :=
    interleaved_roster_template_closures E tr pairs unions intersections powers search extra live
  have domain := interleaved_roster_domain E extra tr
  have separates : SeparationScheme
      (valueDomain (fun _ : Nat => True) (Set.range (interleavedRoster E extra))) := by
    rwa [domain]
  exact ⟨interleavedRoster E extra, domain,
    ⟨closed, pairClosed, unionClosed, powerClosed,
      fun b => interleaved_roster_contains_extra E extra b (live b), searchClosed⟩,
    nat_cut_closed_of_trim_and_separation _ closed trims separates⟩

/-!
### 16.239  Branching of the collector is independent of its guard

**Lemma.** For a fixed pre-set presentation, changing
the common label of its constant tree preserves and
reflects countable branching.

**Proof.** Induct on the pre-set. Both roots have the
same slot type. Its countability in one tree therefore
supplies countability for the other. At each slot the
induction hypothesis transfers the evidence for the
child. The two directions are the same calculation with
the labels exchanged.

**Corollary.** For the literal ordinal collector the
root slots are the natural numbers. Countable branching
is therefore equivalent to the corresponding property
for the actual check name of each finite ordinal.
Testing these check names at guard zero suffices for
all guards by the lemma. This reduces the remaining
presentation question to the selected representatives
of the finite ordinals.
-/

theorem constant_tree_branching_iff {a b : Nat} (x : PSet.{0}) :
    CountablyBranching (constantTree a x) ↔ CountablyBranching (constantTree b x) := by
  induction x with
  | mk J f ih =>
    rw [constantTree, constantTree]
    constructor
    · intro h
      have small : Countable J := countably_branching_slots h
      exact .node small (fun i => (ih i).mp (countably_branching_child h i))
    · intro h
      have small : Countable J := countably_branching_slots h
      exact .node small (fun i => (ih i).mpr (countably_branching_child h i))

theorem literal_collector_branching_iff (b : Nat) :
    CountablyBranching (collectOrd b) ↔
      ∀ n : Nat, CountablyBranching (checkName b (finiteOrd n)) := by
  constructor
  · intro h n
    exact countably_branching_child h n
  · intro h
    exact .node (inferInstanceAs (Countable Nat)) h

theorem literal_collectors_branching_iff_at_zero :
    (∀ b : Nat, CountablyBranching (collectOrd b)) ↔
      ∀ n : Nat, CountablyBranching (checkName (0 : Nat) (finiteOrd n)) := by
  constructor
  · intro all
    exact (literal_collector_branching_iff 0).mp (all 0)
  · intro zero b
    apply (literal_collector_branching_iff b).mpr
    intro n
    exact (constant_tree_branching_iff (a := 0) (b := b) (finiteOrd n).out).mp (zero n)

/-!
### 16.240  Countable support counts trees rather than slots

**Definition.** A name has countable support if it
belongs to some countable family closed under children.

**Lemma.** A child-closed family stays child-closed when
one adds a parent all of whose children were present.

**Theorem.** A countably branching tree has countable
support. At each child use the induction hypothesis
to choose a countable closed support. The union over
its countably many slots is countable and closed under
children: a member comes from some support and stays
in that support when one takes a child. Add the root
using the lemma. This argument explains exactly where
the stronger slot-counting condition was used.
-/

def HasCountableNameSupport {X : Type} (t : NameTree X) : Prop :=
  ∃ S : Set (NameTree X), S.Countable ∧ ClosedNames S ∧ t ∈ S

theorem closed_names_insert_parent {X : Type} {S : Set (NameTree X)}
    (closed : ClosedNames S) (t : NameTree X) (children : ∀ i : slots t, childAt t i ∈ S) :
    ClosedNames (insert t S) := by
  intro u hu i
  rcases Set.mem_insert_iff.mp hu with rfl | present
  · exact Set.mem_insert_of_mem _ (children i)
  · exact Set.mem_insert_of_mem _ (closed u present i)

theorem countably_branching_has_name_support {X : Type} {t : NameTree X}
    (small : CountablyBranching t) : HasCountableNameSupport t := by
  induction t using name_induction with
  | step J guard children ih =>
    let _ : Countable J := countably_branching_slots small
    have old (j : J) : HasCountableNameSupport (children j) :=
      ih j (countably_branching_child small j)
    choose S counts closed contains using old
    let U : Set (NameTree X) := ⋃ j, S j
    have countU : U.Countable := Set.countable_iUnion counts
    have closedU : ClosedNames U := by
      intro u hu i
      obtain ⟨j, inJ⟩ := Set.mem_iUnion.mp hu
      exact Set.mem_iUnion.mpr ⟨j, closed j u inJ i⟩
    refine ⟨insert (guarded guard children) U, countU.insert _,
      closed_names_insert_parent closedU _ ?_, Set.mem_insert _ _⟩
    intro i
    exact Set.mem_iUnion.mpr ⟨i, contains i⟩

/-!
### 16.241  A countable support supplies every distinct child request

**Lemma.** A name with countable support has a sequence
of requests hitting every actual child. Each request
either retains the original name or returns one of its
children.

**Proof.** Enumerate the chosen closed support, which
is nonempty because it contains the parent. At each
position keep the enumerated entry if it is literally
a child. On failure return the parent. Every child
lies in the support by closure, and at its index the
test succeeds. This construction allows an uncountable
slot type when only countably many distinct children
occur. The test uses classical choice and has no
decidability requirement.
-/

theorem child_requests_from_countable_support {X : Type} {t : NameTree X}
    (support : HasCountableNameSupport t) :
    ∃ r : Nat → NameTree X, (∀ n, r n = t ∨ Subname (r n) t) ∧
      ∀ i : slots t, ∃ n, r n = childAt t i := by
  classical
  obtain ⟨S, small, closed, ht⟩ := support
  obtain ⟨E, rangeEq⟩ := small.exists_eq_range ⟨t, ht⟩
  let r : Nat → NameTree X := fun n => if Subname (E n) t then E n else t
  refine ⟨r, ?_, ?_⟩
  · intro n
    by_cases h : Subname (E n) t
    · exact Or.inr (by simpa only [r, ite_eq_left h] using h)
    · exact Or.inl (by simp only [r, ite_eq_right h])
  · intro i
    have inside : childAt t i ∈ S := closed t ht i
    obtain ⟨n, eq⟩ : childAt t i ∈ Set.range E := rangeEq ▸ inside
    have h : Subname (E n) t := ⟨i, eq.symm⟩
    exact ⟨n, by simpa only [r, ite_eq_left h] using eq⟩

/-!
### 16.242  Exercise. Repeated slots do not require new names

**Problem.** Find a name with countable support whose
slots are uncountable, and compare its value with that
of a tree having one slot.

**Difficulty.** ★★★★

**Conceptual hint.** Repeat the very same child at
every slot.

**Strategy.** Use the repeated-leaf tree of Section
16.61. List the parent and leaf as its support, and
apply the value calculation of that section.

**Solution.** The two-element family of the parent
and its leaf is closed under children: every parent
slot leads to the leaf and the leaf has no slots.
The parent has the type of infinite binary branches
as its root slot type, so it is not countably branching.
The value agrees with the one-slot gate because both
produce the same selected leaf value and differ only
in its number of presentations. Thus the support
condition is genuinely weaker than slot countability.
-/

theorem repeated_leaf_has_name_support {X : Type} (p : X) :
    HasCountableNameSupport (repeatedLeaf p) ∧
      ¬ CountablyBranching (repeatedLeaf p) ∧
      ∀ A : X → Prop, value A (repeatedLeaf p) = value A (gate p (leaf X)) := by
  have leafClosed : ClosedNames ({leaf X} : Set (NameTree X)) := by
    intro t ht i
    obtain rfl : t = leaf X := Set.mem_singleton_iff.mp ht
    change Empty at i
    exact i.elim
  refine ⟨⟨insert (repeatedLeaf p) {leaf X}, (Set.countable_singleton _).insert _,
    closed_names_insert_parent leafClosed _ (fun _ => Set.mem_singleton _), Set.mem_insert _ _⟩,
    ?_, fun A => repeatedLeaf_value A p⟩
  intro h
  exact branches_not_countable (countably_branching_slots h)

end MathBooks.Forcing
