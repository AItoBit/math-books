import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.167  Schedule witnesses in the ambient membership domain

Section 16.166 can collapse a small well-founded source
that already satisfies a theory. We now construct such a
source from an ambient reading. The starting list contains
objects, and each successor list supplies witnesses needed
for formulas with parameters from the preceding list.

**Definition.** A request consists of a formula script,
a finite list of parameter positions and the index of the
register to be assigned. Decode the script and pad the
parameter list with zero. If the resulting existential is
true in the ambient domain, select one ambient witness.
Otherwise return the first entry. The next list decodes
natural numbers as either old positions or requests.
An invalid code also returns the first entry.

**Lemma.** The next list retains every old entry and stays
in the ambient domain whenever the old list stays there.

**Proof.** The code of an old position decodes to that
position, so it represents the same object. At a request
with a witness, the chosen object's membership is part of
the witness specification. In every fallback case the
first old entry already belongs to the domain.
-/

noncomputable def sourceHullWitness (M : Domain) (base : Nat → ZFSet.{0})
    (q : Query Nat) : ZFSet.{0} := by
  classical
  exact if h : ∃ z ∈ M, evaluateFormula M (parseScript q.1)
    (assign (base ∘ pad 0 q.2.1) q.2.2 z)
    then Classical.choose h else base 0

theorem source_hull_witness_spec (M : Domain) (base : Nat → ZFSet.{0})
    (q : Query Nat)
    (h : ∃ z ∈ M, evaluateFormula M (parseScript q.1)
      (assign (base ∘ pad 0 q.2.1) q.2.2 z)) :
    sourceHullWitness M base q ∈ M ∧
      evaluateFormula M (parseScript q.1)
        (assign (base ∘ pad 0 q.2.1) q.2.2 (sourceHullWitness M base q)) := by
  classical
  unfold sourceHullWitness
  rw [dite_eq_left h]
  exact Classical.choose_spec h

noncomputable def sourceHullNext (M : Domain) (base : Nat → ZFSet.{0})
    (n : Nat) : ZFSet.{0} :=
  match (Encodable.decode n : Option (Nat ⊕ Query Nat)) with
  | none => base 0
  | some (.inl k) => base k
  | some (.inr q) => sourceHullWitness M base q

theorem source_hull_next (M : Domain) (base : Nat → ZFSet.{0})
    (inside : ParametersIn M base) :
    Set.range base ⊆ Set.range (sourceHullNext M base) ∧ ParametersIn M (sourceHullNext M base) := by
  constructor
  · rintro _ ⟨k, rfl⟩
    exact ⟨Encodable.encode (.inl k : Nat ⊕ Query Nat),
      by simp only [sourceHullNext, Encodable.encodek]⟩
  · intro n
    cases eq : (Encodable.decode n : Option (Nat ⊕ Query Nat)) with
    | none => simpa only [sourceHullNext, eq] using inside 0
    | some request =>
      cases request with
      | inl k => simpa only [sourceHullNext, eq] using inside k
      | inr q =>
        rw [sourceHullNext, eq]
        classical
        by_cases hit : ∃ z ∈ M, evaluateFormula M (parseScript q.1)
          (assign (base ∘ pad 0 q.2.1) q.2.2 z)
        · exact (source_hull_witness_spec M base q hit).1
        · simpa only [sourceHullWitness, dite_eq_right hit] using inside 0

/-!
### 16.168  Put the stages in one list

**Definition.** Iterate the witness operation from a given
seed list. Read a pair of natural numbers as a stage number
and a position in that stage, with the first seed as
fallback. The resulting range is the witness hull.

**Theorem.** The stage ranges increase, stay in the ambient
domain and have union equal to the hull. The hull contains
each seed and is nonempty.

**Proof.** The successor inclusion is the old-entry part
of Section 16.167. Iterate it to get the inclusion for any
two ordered stages. The ambient membership proof is by
induction on the stage number using the other part of the
same result. To read a hull entry, decode a pair and use
its stage, or use stage zero in the fallback case.
Conversely any stage entry occurs at the code of its pair.
In particular, stage zero is part of the hull and its first
entry is a distinguished point.
-/

noncomputable def sourceHullStage (M : Domain) (seed : Nat → ZFSet.{0}) :
    Nat → Nat → ZFSet.{0}
  | 0 => seed
  | k + 1 => sourceHullNext M (sourceHullStage M seed k)

noncomputable def sourceHullList (M : Domain) (seed : Nat → ZFSet.{0})
    (n : Nat) : ZFSet.{0} :=
  match (Encodable.decode n : Option (Nat × Nat)) with
  | none => seed 0
  | some (k, j) => sourceHullStage M seed k j

theorem source_hull_stage_inside (M : Domain) (seed : Nat → ZFSet.{0})
    (inside : ParametersIn M seed) (k : Nat) :
    ParametersIn M (sourceHullStage M seed k) := by
  induction k with
  | zero => exact inside
  | succ k ih => exact (source_hull_next M (sourceHullStage M seed k) ih).2

theorem source_hull_stages_increase (M : Domain) (seed : Nat → ZFSet.{0})
    (inside : ParametersIn M seed) :
    Monotone (fun k => Set.range (sourceHullStage M seed k)) :=
  monotone_nat_of_le_succ fun k =>
    (source_hull_next M (sourceHullStage M seed k) (source_hull_stage_inside M seed inside k)).1

theorem mem_source_hull_list (M : Domain) (seed : Nat → ZFSet.{0}) (x : ZFSet.{0}) :
    x ∈ Set.range (sourceHullList M seed) ↔
      ∃ k, x ∈ Set.range (sourceHullStage M seed k) := by
  constructor
  · rintro ⟨n, rfl⟩
    cases e : (Encodable.decode n : Option (Nat × Nat)) with
    | none => exact ⟨0, 0, by simp only [sourceHullList, e, sourceHullStage]⟩
    | some ij =>
      rcases ij with ⟨i, j⟩
      exact ⟨i, j, by simp only [sourceHullList, e]⟩
  · rintro ⟨k, j, eq⟩
    exact ⟨Encodable.encode (k, j), by simpa only [sourceHullList, Encodable.encodek] using eq⟩

theorem source_hull_inside (M : Domain) (seed : Nat → ZFSet.{0})
    (inside : ParametersIn M seed) : Set.range (sourceHullList M seed) ⊆ M := by
  intro z hz
  obtain ⟨k, j, rfl⟩ := (mem_source_hull_list M seed z).mp hz
  exact source_hull_stage_inside M seed inside k j

theorem source_hull_keeps_seed (M : Domain) (seed : Nat → ZFSet.{0}) :
    Set.range seed ⊆ Set.range (sourceHullList M seed) :=
  fun _ hz => (mem_source_hull_list M seed _).mpr ⟨0, hz⟩

/-!
### 16.169  Exercise. Use one stage for finitely many parameters

**Problem.** Let every entry of an assignment belong to
the witness hull. For a prescribed length n, show there is
one stage containing all entries at positions below n.
Show how to give their positions in the enumeration of that
stage by a finite list.

**Difficulty.** ★★★★

**Conceptual hint.** Extending the prefix by one position
introduces a second stage bound. Use the larger bound.

**Strategy.** Prove the common-stage statement by induction
on n, and replace values outside the prefix by the zeroth
entry of the selected stage before invoking Section 9.31.

**Solution.** The empty prefix imposes no tests. For a
successor prefix, take the stage for the old prefix and
some stage for its new entry. The maximum contains both
by monotonicity. Every bounded index now has a value in
the range of that common list. Extend this partial
assignment to a full one by using the zeroth entry
outside the prefix. The finite prefix coding lemma now
supplies a list of positions. Reading those positions
recovers every value at an index below n.
-/

theorem source_hull_common_stage (M : Domain) (seed : Nat → ZFSet.{0})
    (inside : ParametersIn M seed) {v : Nat → ZFSet.{0}}
    (params : ParametersIn (Set.range (sourceHullList M seed)) v) (n : Nat) :
    ∃ k, ∀ j < n, v j ∈ Set.range (sourceHullStage M seed k) := by
  induction n with
  | zero => exact ⟨0, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨k, old⟩ := ih
    obtain ⟨l, fresh⟩ := (mem_source_hull_list M seed (v n)).mp (params n)
    refine ⟨max k l, fun j hj => ?_⟩
    have mono := source_hull_stages_increase M seed inside
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with less | rfl
    · exact mono (le_max_left k l) (old j less)
    · exact mono (le_max_right k l) fresh

theorem source_hull_common_prefix (M : Domain) (seed : Nat → ZFSet.{0})
    (inside : ParametersIn M seed) {v : Nat → ZFSet.{0}}
    (params : ParametersIn (Set.range (sourceHullList M seed)) v) (n : Nat) :
    ∃ (k : Nat) (indices : List Nat), ∀ j < n, v j = sourceHullStage M seed k (pad 0 indices j) := by
  obtain ⟨k, common⟩ := source_hull_common_stage M seed inside params n
  let base := sourceHullStage M seed k
  let adjusted := fun j => if j < n then v j else base 0
  have available : ∀ j, adjusted j ∈ Set.range base := by
    intro j
    by_cases hj : j < n
    · simpa only [adjusted, if_pos hj] using common j hj
    · exact ⟨0, by simp only [adjusted, if_neg hj]⟩
  obtain ⟨indices, read⟩ := cover_prefix base 0 n adjusted available
  exact ⟨k, indices, fun j hj => by simpa only [adjusted, if_pos hj, base] using read j hj⟩

/-!
### 16.170  Witnesses are present for all finite scripts

**Definition.** A subdomain reflects witnesses if an
ambient existential with parameters from that subdomain
can be witnessed there while evaluating its body in the
ambient domain.

**Theorem.** The witness hull reflects all such witnesses.

**Proof.** Use the width of the body formula as the
prefix length in Section 16.169. Its code of positions
therefore agrees with the original assignment on all free
registers. Replacing the designated register by the same
candidate witness preserves agreement. Formula locality
then gives the same ambient witness test for the coded
request. The chosen value passes the test and occurs in
the next stage as the entry of that request. It belongs to
the hull, and locality transfers its truth back to the
original assignment.
-/

def ReflectsMembershipWitnesses (N M : Domain) : Prop :=
  ∀ (f : Formula) (i : Nat) (v : Nat → ZFSet.{0}), ParametersIn N v →
    (∃ z ∈ M, evaluateFormula M f (assign v i z)) →
      ∃ z ∈ N, evaluateFormula M f (assign v i z)

theorem source_hull_reflects (M : Domain) (seed : Nat → ZFSet.{0})
    (inside : ParametersIn M seed) :
    ReflectsMembershipWitnesses (Set.range (sourceHullList M seed)) M := by
  intro f i v params
  rintro ⟨y, hy, truth⟩
  obtain ⟨k, indices, readPrefix⟩ := source_hull_common_prefix M seed inside params (width f)
  let base := sourceHullStage M seed k
  let q : Query Nat := (script f, indices, i)
  have agree : Agrees f v (base ∘ pad 0 indices) :=
    fun j hj => readPrefix j (free_lt hj)
  have available : ∃ z ∈ M,
      evaluateFormula M (parseScript q.1) (assign (base ∘ pad 0 q.2.1) q.2.2 z) := by
    refine ⟨y, hy, ?_⟩
    change evaluateFormula M (parseScript (script f)) (assign (base ∘ pad 0 indices) i y)
    rw [parse_script]
    exact (evaluation_agrees M (agrees_write agree i y)).mp truth
  let z := sourceHullWitness M base q
  have read := (source_hull_witness_spec M base q available).2
  have present : z ∈ Set.range (sourceHullStage M seed (k + 1)) := by
    exact ⟨Encodable.encode (.inr q : Nat ⊕ Query Nat), by
      simp only [sourceHullStage, sourceHullNext, Encodable.encodek, base, z]⟩
  refine ⟨z, (mem_source_hull_list M seed z).mpr ⟨k + 1, present⟩, ?_⟩
  change evaluateFormula M (parseScript (script f)) (assign (base ∘ pad 0 indices) i z) at read
  rw [parse_script] at read
  exact (evaluation_agrees M (agrees_write agree i z)).mpr read

/-!
### 16.171  Move the entire theory into the witness hull

**Theorem.** If the smaller domain is included in the
ambient one and reflects witnesses, then every formula
with parameters in the smaller domain has the same truth
value in both domains.

**Proof.** Induct on the formula with the assignment
arbitrary. The membership relation and equality in an
atomic formula compare the assigned sets themselves. The
conjunction and negation cases follow from the induction
equivalences. A witness in the smaller domain is ambient
by inclusion. For the other direction, reflect the
ambient witness test into the smaller domain. In both
directions the induction hypothesis applies because
inserting a member of the smaller domain preserves
admissibility of the assignment.

**Corollary.** For any ambient reading, a seed list
in that domain yields a hull that realizes the same
theory. If the ambient domain is transitive, the hull's
membership relation is extensional within the hull.

**Proof.** Use the first seed for nonemptiness. For every
hull assignment the inclusion makes it an ambient
assignment. The formula equivalence then transfers the
ambient reading of each assumption. For extensionality
use the instance of that same equivalence for the
extensionality sentence. The ambient domain satisfies
the sentence by Section 10.1. The sentence's semantic
criterion compares predecessor sets inside the hull.
It therefore gives internal extensionality even when
the hull itself is not transitive.
-/

theorem membership_witness_test {N M : Domain} (sub : N ⊆ M)
    (reflects : ReflectsMembershipWitnesses N M)
    (f : Formula) (v : Nat → ZFSet.{0}) (params : ParametersIn N v) :
    evaluateFormula N f v ↔ evaluateFormula M f v := by
  induction f generalizing v with
  | member i j => rfl
  | equal i j => rfl
  | both f g ihf ihg => exact and_congr (ihf v params) (ihg v params)
  | neg f ih => exact not_congr (ih v params)
  | someAt i f ih =>
    have admissible (z : ZFSet.{0}) (hz : z ∈ N) : ParametersIn N (assign v i z) := by
      intro j
      by_cases equal : j = i
      · subst j
        rw [assigned]
        exact hz
      · rw [unassigned _ _ equal]
        exact params j
    rw [evaluateFormula, evaluateFormula]
    constructor
    · rintro ⟨z, hz, trueInN⟩
      exact ⟨z, sub hz, (ih _ (admissible z hz)).mp trueInN⟩
    · intro ambient
      obtain ⟨z, hz, trueInM⟩ := reflects f i v params ambient
      exact ⟨z, hz, (ih _ (admissible z hz)).mpr trueInM⟩

theorem source_hull_realizes (M : Domain) (seed : Nat → ZFSet.{0})
    (inside : ParametersIn M seed) {Γ : Set Formula}
    (model : Realizes M Γ) : Realizes (Set.range (sourceHullList M seed)) Γ := by
  have sub := source_hull_inside M seed inside
  have reflects := source_hull_reflects M seed inside
  refine ⟨⟨seed 0, source_hull_keeps_seed M seed ⟨0, rfl⟩⟩, ?_⟩
  intro v params f hf
  exact (membership_witness_test sub reflects f v params).mpr
    (model.2 v (fun j => sub (params j)) f hf)

theorem source_hull_extensional (M : Domain) (seed : Nat → ZFSet.{0})
    (inside : ParametersIn M seed) (transitive : TransitiveDomain M) :
    let N := Set.range (sourceHullList M seed)
    ∀ x ∈ N, ∀ y ∈ N, SameMembers N x y → x = y := by
  let N := Set.range (sourceHullList M seed)
  let v : Nat → ZFSet.{0} := fun _ => seed 0
  have params : ParametersIn N v := fun _ => source_hull_keeps_seed M seed ⟨0, rfl⟩
  have read := membership_witness_test (source_hull_inside M seed inside)
    (source_hull_reflects M seed inside) extensionalityF v params
  exact (extensionality_read N v).mp (read.mpr (extensionality_holds transitive v))

/-!
### 16.172  Replace each hull element by its first position

The same ambient set can occur many times in the list.
Using all positions as points would give distinct codes
with identical predecessors. To use the extensional
collapse, keep just the first position of each value.

**Definition.** A first-position code is an index n such
that every index with the value at n is at least n. Give
the codes the membership relation obtained by comparing
their listed values.

**Lemma.** The map from first-position codes to listed
values is one-to-one and has the full listed range.

**Proof.** If the values agree, apply minimality in both
directions to get equal natural numbers. The proof fields
of the subtype then agree automatically. To represent any
listed value, use the least natural number at which it
occurs. Its minimality gives the code and its occurrence
at that position gives the desired value. Conversely the
value of every code was already in the original list.
-/

abbrev SourceHullIndex (L : Nat → ZFSet.{0}) :=
  {n : Nat // ∀ j, L j = L n → n ≤ j}

theorem source_hull_index_injective (L : Nat → ZFSet.{0}) :
    Function.Injective (fun n : SourceHullIndex L => L n.val) := by
  intro a b equal
  exact Subtype.ext (le_antisymm (a.2 b.val equal.symm) (b.2 a.val equal))

theorem source_hull_first_index (L : Nat → ZFSet.{0}) {z : ZFSet.{0}}
    (present : z ∈ Set.range L) : ∃ n : SourceHullIndex L, L n.val = z := by
  classical
  have seen : ∃ n : Nat, L n = z := present
  have reached : L (Nat.find seen) = z := Nat.find_spec seen
  refine ⟨⟨Nat.find seen, ?_⟩, reached⟩
  intro j eq
  exact Nat.find_min' seen (eq.trans reached)

theorem source_hull_index_range (L : Nat → ZFSet.{0}) :
    Set.range (fun n : SourceHullIndex L => L n.val) = Set.range L := by
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n.val, rfl⟩
  · exact source_hull_first_index L

/-!
### 16.173  Exercise. Read a formula through its representative map

**Problem.** Let e be an injective map from a small type
to sets. Put the pullback of membership on the source
type. Show that formulas with a source assignment have
the same truth when read on the range with the mapped
assignment. Identify where injectivity is used.

**Difficulty.** ★★★★

**Conceptual hint.** For the existential case the domain
is the range, so every target witness has a preimage.

**Strategy.** Induct on the formula. When assigning a
witness in a register, compare the two assignments first
at that register and then at every other register.

**Solution.** Membership is the definition of the source
relation. Equality of points implies equality of their
images, and equality of images reflects back by
injectivity. Conjunction and negation inherit the
induction equivalences. The mapped update agrees with
updating the mapped assignment by the mapped witness.
Use that identity for the body of an existential. In
the forward direction map the source witness. In the
reverse direction choose a preimage of the member of
the range. Injectivity was needed for equality, not for
finding a preimage in the existential case.
-/

theorem embedded_membership_reads {α : Type} (e : α → ZFSet.{0})
    (injective : Function.Injective e) (f : Formula) (v : Nat → α) :
    evaluateMembershipRelation (fun x y => e x ∈ e y) f v ↔
      evaluateFormula (Set.range e) f (e ∘ v) := by
  induction f generalizing v with
  | member i j => rfl
  | equal i j => exact ⟨fun h => congrArg e h, fun h => injective h⟩
  | both f g ihf ihg => exact and_congr (ihf v) (ihg v)
  | neg f ih => exact not_congr (ih v)
  | someAt i f ih =>
    change (∃ x : α, evaluateMembershipRelation (fun x y => e x ∈ e y) f (assign v i x)) ↔
      ∃ z ∈ Set.range e, evaluateFormula (Set.range e) f (assign (e ∘ v) i z)
    have update (x : α) : assign (e ∘ v) i (e x) = e ∘ assign v i x := by
      funext j
      by_cases equal : j = i <;> simp [assign, Function.comp_apply, equal]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨e x, ⟨x, rfl⟩, ?_⟩
      rw [update]
      exact (ih (assign v i x)).mp hx
    · rintro ⟨z, ⟨x, rfl⟩, hz⟩
      refine ⟨x, (ih (assign v i x)).mpr ?_⟩
      rw [← update]
      exact hz

/-!
### 16.174  Collapse the coded hull to a countable reading

**Theorem.** A theory with a transitive ambient reading
has a countable transitive reading.

**Proof.** Repeat an ambient member in the seed list and
build the hull. Sections 16.170–16.171 give a reading
and predecessor extensionality in the hull. Use the
first-position codes for the members of the hull.
Pulling ambient membership back along the value map
preserves well-foundedness. To see extensionality on the
codes, assume two codes have the same coded predecessors.
Every member of the hull has a code, so their two values
have the same predecessors inside the hull. The internal
extensionality criterion makes those values equal, and
injectivity of the value map makes the codes equal.

By Section 16.173 the theory holds at every assignment
of codes. The code of the first list value gives a
point. Apply Section 16.166 to obtain a transitive
reading by collapse. Its range is countable because the
codes form a subtype of the natural numbers.
-/

theorem source_hull_countable_transitive_reading {M : Domain} {Γ : Set Formula}
    (transitive : TransitiveDomain M) (ambient : Realizes M Γ) :
    ∃ N : Domain, N.Countable ∧ TransitiveDomain N ∧ Realizes N Γ := by
  obtain ⟨a, ha⟩ := ambient.1
  let seed : Nat → ZFSet.{0} := fun _ => a
  have inside : ParametersIn M seed := fun _ => ha
  let L := sourceHullList M seed
  let e : SourceHullIndex L → ZFSet.{0} := fun n => L n.val
  let r : SourceHullIndex L → SourceHullIndex L → Prop := fun x y => e x ∈ e y
  have wf : WellFounded r := InvImage.wf e ZFSet.mem_wf
  have extensional : ∀ x y, (∀ z, r z x ↔ r z y) → x = y := by
    intro x y same
    apply source_hull_index_injective L
    apply source_hull_extensional M seed inside transitive _ ⟨x.val, rfl⟩ _ ⟨y.val, rfl⟩
    intro z hz
    obtain ⟨n, read⟩ := source_hull_first_index L hz
    rw [← read]
    exact same n
  have model := source_hull_realizes M seed inside ambient
  have range_eq : Set.range e = Set.range L := source_hull_index_range L
  have valid (v : Nat → SourceHullIndex L) (f : Formula) (hf : f ∈ Γ) :
      evaluateMembershipRelation r f v := by
    apply (embedded_membership_reads e (source_hull_index_injective L) f v).mpr
    rw [range_eq]
    exact model.2 _ (fun j => ⟨(v j).val, rfl⟩) f hf
  obtain ⟨first, _⟩ := source_hull_first_index L (z := L 0) ⟨0, rfl⟩
  exact ⟨Set.range (membershipCollapse wf), Set.countable_range _,
    membership_collapse_realizes wf extensional first Γ valid⟩

/-!
### 16.175  A positive construction for the book's fixed theory

**Example.** The fixed theory together with both schemes
from Section 16.25 has a countable transitive reading in
the ambient set universe used in this development.

**Proof.** Section 16.32 supplies an ambient reading on
the whole domain, which is transitive because it contains
every set of the ambient universe. Apply Section 16.174.
This constructs a countable reading of that specific
theory. It does not construct an enumeration of forcing
names whose range is closed under the three literal
operations of Section 16.27. Those are requirements on
the source names and on the chosen interpretation of
forcing formulas, beyond existence of a reading.
-/

theorem countable_transitive_fixed_theory_reading :
    ∃ N : Domain, N.Countable ∧ TransitiveDomain N ∧ Realizes N (FixedPart ∪ SchemaPart) := by
  have transitive : TransitiveDomain Set.univ := fun _ _ _ _ => trivial
  exact source_hull_countable_transitive_reading transitive ambient_reading

end MathBooks.Forcing
