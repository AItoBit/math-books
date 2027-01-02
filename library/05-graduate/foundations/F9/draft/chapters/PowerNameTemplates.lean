import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.188  Read an atomic membership test at a prescribed condition

In the ordinary natural-number order, let the selector
accept every condition. The atomic tests can be read on
the family of all names. This family is closed under
children, and the selector meets every dense test by
Section 16.150.

**Lemma.** For any two natural-number names and any
condition p, forced membership at p agrees with
membership of the two values.

**Proof.** Section 8.31 gives equivalence between value
membership and the existence of an accepted forcing
condition. If p forces membership it supplies that
witness. Conversely move a witness down to zero by
persistence. For each q below p, zero refines q and
still forces membership. Density closure at p gives
the desired assertion.
-/

theorem nat_forced_membership_read (s t : NameTree Nat) (p : Nat) :
    ForcedMem p s t ↔
      value (fun _ : Nat => True) s ∈ value (fun _ : Nat => True) t := by
  let T : Set (NameTree Nat) := Set.univ
  have closed : ClosedNames T := fun _ _ _ => trivial
  have test : MemTruth (fun _ : Nat => True) s t :=
    (atomic_truth closed
      (shrink_family nat_all_conditions_generic (Set.subset_univ (AtomicTests T)))
      (Set.mem_univ s) (Set.mem_univ t)).1
  constructor
  · intro h
    exact test.mp ⟨p, trivial, h⟩
  · intro h
    obtain ⟨q, _, forced⟩ := test.mpr h
    have zero := mem_persistent forced (Nat.zero_le q)
    exact mem_closure (fun r _ => ⟨0, zero, Nat.zero_le r⟩)

/-!
### 16.189  Replace each trim test without changing the tree

**Definition.** A trim template takes a tree and a test
of its old slots and the proposed new guards. Each new
slot records an old slot i and a new guard q. It exists
when q refines the old guard and the test succeeds.
Its child is the old child at i.

For the ordinary order on the natural numbers, take the
test that the old child value belongs to a given set y.
This specifies a tree using y in place of a name for y.

**Theorem.** For any family of names T and names t and s,
trimming t by s gives literally this template with
y equal to the value of s.

**Proof.** The atomic formula in the trim is membership
of register zero in register one. Updating register zero
puts the old child there and leaves the name s in
register one. Section 16.188 replaces the forced test by
value membership at each q. Propositional extensionality
identifies the tests and hence the whole slot specification.
The new guard and child functions are the same in
the two descriptions.
-/

def testTrimNat (t : NameTree Nat) (test : slots t → Nat → Prop) : NameTree Nat :=
  guarded
    (fun d : Σ i : slots t, {q : Nat // q ≤ labelAt t i ∧ test i q} => d.2.val)
    (fun d => childAt t d.1)

def semanticTrimNat (t : NameTree Nat) (y : ZFSet.{0}) : NameTree Nat :=
  testTrimNat t (fun i _ => value (fun _ : Nat => True) (childAt t i) ∈ y)

theorem nat_trim_presentation (T : Set (NameTree Nat)) (t s : NameTree Nat) :
    trimTree T t s = semanticTrimNat t (value (fun _ : Nat => True) s) := by
  have tests :
      (fun (i : slots t) (q : Nat) =>
        forcesFormula T (.member 0 1) (assign (fun _ => s) 0 (childAt t i)) q) =
      (fun i _ =>
        value (fun _ : Nat => True) (childAt t i) ∈ value (fun _ : Nat => True) s) := by
    funext i q
    apply propext
    change ForcedMem q (assign (fun _ => s) 0 (childAt t i) 0)
      (assign (fun _ => s) 0 (childAt t i) 1) ↔ _
    rw [assigned, unassigned _ _ (by decide : (1 : Nat) ≠ 0)]
    exact nat_forced_membership_read (childAt t i) s q
  change testTrimNat t (fun i q =>
    forcesFormula T (.member 0 1) (assign (fun _ => s) 0 (childAt t i)) q) = _
  unfold semanticTrimNat
  exact congrArg (testTrimNat t) tests

/-!
### 16.190  What must remain fixed in a power request?

**Definition.** Given a sequence E of ambient sets, put
a slot at every natural-number index in the power
template. Label each slot by p, and at slot j use the
trim template for t tested against E(j).

**Theorem.** For every name enumeration L, its power tree
over the ordinary natural-number order is the power
template for the sequence of values of L. Consequently,
replacing entries by names with the same value at each
index preserves the literal power tree.

**Proof.** Match the two roots at each index. Section
16.189 identifies the two children there, while their
guards are both p. The constructor applied to these equal
child functions gives the first identity. For the second,
the pointwise equality of the value sequences identifies
the trim templates at each index in the same way.

This statement keeps the order of the values fixed.
A later closure construction would need a way to add
new presentations without changing that indexed
sequence.
-/

def semanticPowerNat (E : Nat → ZFSet.{0}) (p : Nat) (t : NameTree Nat) :
    NameTree Nat :=
  guarded (fun _ : Nat => p) (fun j => semanticTrimNat t (E j))

theorem nat_power_presentation (L : Nat → NameTree Nat) (p : Nat) (t : NameTree Nat) :
    powerTree L p t = semanticPowerNat (value (fun _ : Nat => True) ∘ L) p t := by
  exact congrArg (guarded (fun _ : Nat => p))
    (funext fun j => nat_trim_presentation (Set.range L) t (L j))

theorem nat_power_unchanged_under_representatives (L K : Nat → NameTree Nat)
    (same : ∀ j, value (fun _ : Nat => True) (L j) = value (fun _ : Nat => True) (K j))
    (p : Nat) (t : NameTree Nat) : powerTree L p t = powerTree K p t := by
  rw [nat_power_presentation L, nat_power_presentation K]
  exact congrArg (fun E => semanticPowerNat E p t) (funext same)

/-!
### 16.191  Exercise. A changed guard with the same power tree

**Problem.** Let one roster consist constantly of the
leaf with a gate at zero and the other of the leaf with
a gate at one. Prove that their first trees differ,
while their power constructions agree at every input
tree and condition.

**Difficulty.** ★★★★

**Conceptual hint.** Compare a root label to distinguish
the two names. Then evaluate both names using the
selector that accepts both labels.

**Strategy.** The same child at the unique slot gives
the same singleton value. Apply the pointwise criterion
of Section 16.190.

**Solution.** The root of the first name has label zero
at its sole slot. An equality of names would force the
root of the second name to have the same label, contrary
to its label one. Both gates read the singleton of the
leaf value because the two guards are accepted. Thus
the two sequences of values agree everywhere. The
literal power trees agree by Section 16.190, even
though their index zero presents different names.
-/

theorem changed_guard_same_power_template :
    let L := fun _ : Nat => gate (0 : Nat) (leaf Nat)
    let K := fun _ : Nat => gate (1 : Nat) (leaf Nat)
    L 0 ≠ K 0 ∧ ∀ p t, powerTree L p t = powerTree K p t := by
  let L := fun _ : Nat => gate (0 : Nat) (leaf Nat)
  let K := fun _ : Nat => gate (1 : Nat) (leaf Nat)
  change L 0 ≠ K 0 ∧ ∀ p t, powerTree L p t = powerTree K p t
  constructor
  · intro eq
    have labels : ∀ i : slots (L 0), labelAt (L 0) i = 0 := fun _ => rfl
    rw [eq] at labels
    exact Nat.succ_ne_zero 0 (labels ())
  · intro p t
    apply nat_power_unchanged_under_representatives
    intro j
    apply ZFSet.ext
    intro z
    rw [value_mem, value_mem]
    change (∃ i : Unit, True ∧ value (fun _ : Nat => True) (leaf Nat) = z) ↔
        (∃ i : Unit, True ∧ value (fun _ : Nat => True) (leaf Nat) = z)
    rfl

/-!
### 16.192  Read one such template

**Lemma.** The value of the trim template for t tested
against y is the intersection of the value of t with y.

**Proof.** A selected trim slot uses an old slot i.
Its child value supplies membership in the value of t,
since the all-accepting selector also accepts the old
guard. The template's test gives membership in y.
Conversely take a member z of both sets. Its membership
in the value of t supplies the old slot i. Use the old
guard itself as the new guard, by reflexivity. Membership
in y supplies the test and the same child reads z.
-/

theorem nat_semantic_trim_value (t : NameTree Nat) (y : ZFSet.{0}) :
    value (fun _ : Nat => True) (semanticTrimNat t y) =
      value (fun _ : Nat => True) t ∩ y := by
  let A : Nat → Prop := fun _ => True
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_inter]
  constructor
  · intro hz
    obtain ⟨d, _, eq⟩ := (value_mem A _ z).mp hz
    change Σ i : slots t, {q : Nat // q ≤ labelAt t i ∧ value A (childAt t i) ∈ y} at d
    change value A (childAt t d.1) = z at eq
    exact ⟨(value_mem A t z).mpr ⟨d.1, trivial, eq⟩, eq ▸ d.2.property.2⟩
  · rintro ⟨inside, hit⟩
    obtain ⟨i, _, eq⟩ := (value_mem A t z).mp inside
    have test : value A (childAt t i) ∈ y := by
      rw [eq]
      exact hit
    exact (value_mem A _ z).mpr
      ⟨⟨i, ⟨labelAt t i, le_rfl, test⟩⟩, trivial, eq⟩

/-!
### 16.193  The relative power witness is a value of the template

**Definition.** A domain has ambient intersections if
the intersection of every two admitted sets belongs to
the domain.

**Theorem.** Suppose M is transitive, has ambient
intersections and has internal power witnesses. Let E
enumerate M. If the value of t belongs to M, the value
of its power template over E belongs to M.

**Proof.** Let u be an internal power witness for the
value x of t. Compare arbitrary ambient members.
Every member of the template value is an intersection
of x with an enumerated set. By the intersection
hypothesis it belongs to M and is a subset of x.
Section 10.37 converts that subset statement into
internal containment, so the member belongs to u.

Conversely every member z of u belongs to M by
transitivity. The witness property and Section 10.37
give that z is a subset of x. Choose an enumeration
position for z. At that slot the trim reads the
intersection of x with z, which is z. Thus the template
reads exactly u.
-/

def IntersectionsInside (M : Domain) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, x ∩ y ∈ M

theorem nat_semantic_power_inside (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E))
    (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (p : Nat) (t : NameTree Nat)
    (ht : value (fun _ : Nat => True) t ∈ Set.range E) :
    value (fun _ : Nat => True) (semanticPowerNat E p t) ∈ Set.range E := by
  let A : Nat → Prop := fun _ => True
  obtain ⟨u, hu, spec⟩ := powers _ ht
  have eq : value A (semanticPowerNat E p t) = u := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨j, _, eq⟩ := (value_mem A _ z).mp hz
      change Nat at j
      change value A (semanticTrimNat t (E j)) = z at eq
      rw [nat_semantic_trim_value] at eq
      rw [← eq]
      have inside := intersections _ ht (E j) ⟨j, rfl⟩
      apply (spec _ inside).mpr
      apply (contained_iff tr inside).mpr
      intro w hw
      exact (ZFSet.mem_inter.mp hw).1
    · intro hz
      have inside := tr u hu z hz
      have small := (contained_iff tr inside).mp ((spec z inside).mp hz)
      obtain ⟨j, atIndex⟩ := inside
      apply (value_mem A _ z).mpr
      refine ⟨j, trivial, ?_⟩
      change value A (semanticTrimNat t (E j)) = z
      rw [nat_semantic_trim_value, atIndex]
      exact ZFSet.inter_eq_right_of_subset small
  rw [eq]
  exact hu

/-!
### 16.194  Reserve an index for each presentation of a value

**Definition.** Decode an index as a triple (n, k, i).
Its prescribed value is E(n), independently of the
other two coordinates. A failed decoding prescribes
E(0). This sequence has the same range as E: every
value is read from the first coordinate, and each
original index n is available at the code of (n, 0, 0).

**Construction.** At stage zero use the coded names
for E with guard zero. Use the other two coordinates
of a request for input and data. A tag zero retains
a name, a tag one trims that name at a set in E, and
any larger tag constructs a power template at the
specified guard. The power template uses the fixed
sequence of prescribed values. A failed request
retains entry zero.

**Lemma.** Under the hypotheses of Section 16.193,
the value of every stage entry belongs to the source
range. At stage zero use Section 16.177. At a later
stage retention and a failed request use the preceding
stage. A trim uses ambient intersection by Section
16.192. A power uses Section 16.193 since the prescribed
sequence has exactly the source range.
-/

def repeatedPowerValues (E : Nat → ZFSet.{0}) (j : Nat) : ZFSet.{0} :=
  match (Encodable.decode j : Option (Nat × Nat × Nat)) with
  | none => E 0
  | some (n, _, _) => E n

theorem repeated_power_values_range (E : Nat → ZFSet.{0}) :
    Set.range (repeatedPowerValues E) = Set.range E := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    cases row : (Encodable.decode i : Option (Nat × Nat × Nat)) with
    | none => exact ⟨0, by simp only [repeatedPowerValues, row]⟩
    | some rowData =>
      rcases rowData with ⟨n, k, j⟩
      exact ⟨n, by simp only [repeatedPowerValues, row]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨Encodable.encode (n, (0 : Nat), (0 : Nat)),
      by simp only [repeatedPowerValues, Encodable.encodek]⟩

noncomputable def powerTemplateStage (E : Nat → ZFSet.{0}) : Nat → Nat → NameTree Nat
  | 0 => codedMembershipName E 0
  | k + 1 => fun j =>
    match (Encodable.decode j : Option (Nat × Nat × Nat)) with
    | none => powerTemplateStage E k 0
    | some (0, i, _) => powerTemplateStage E k i
    | some (1, i, n) => semanticTrimNat (powerTemplateStage E k i) (E n)
    | some (_ + 2, i, p) => semanticPowerNat (repeatedPowerValues E) p (powerTemplateStage E k i)

theorem power_template_stage_inside (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E))
    (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (k i : Nat) :
    value (fun _ : Nat => True) (powerTemplateStage E k i) ∈ Set.range E := by
  induction k generalizing i with
  | zero =>
    rw [powerTemplateStage, coded_membership_value E tr trivial]
    exact ⟨i, rfl⟩
  | succ k ih =>
    cases row : (Encodable.decode i : Option (Nat × Nat × Nat)) with
    | none => simpa only [powerTemplateStage, row] using ih 0
    | some data =>
      rcases data with ⟨tag, j, n⟩
      cases tag with
      | zero => simpa only [powerTemplateStage, row] using ih j
      | succ tag =>
        cases tag with
        | zero =>
          simp only [powerTemplateStage, row]
          rw [nat_semantic_trim_value]
          exact intersections _ (ih j) (E n) ⟨n, rfl⟩
        | succ tag =>
          simp only [powerTemplateStage, row]
          have same := repeated_power_values_range E
          have out := nat_semantic_power_inside (repeatedPowerValues E)
            (by rwa [same]) (by rwa [same]) (by rwa [same]) n
            (powerTemplateStage E k j) (by rw [same]; exact ih j)
          rwa [same] at out

/-!
### 16.195  Keep every prescribed value and retain every stage entry

**Definition.** At the index for (n, k, i), propose stage
entry i from stage k. Use it if it reads E(n). Otherwise
use the original name for E(n). At a failed decoding
use the original name for E(0).

**Lemma.** The value at every index is precisely the
prescribed value. By Section 16.177 each fallback reads
the prescribed set, and an accepted proposal passes
the equality test.

**Lemma.** Every stage entry whose value is in the
source range is present literally in the roster. Choose
n witnessing that value in the source enumeration,
then use the code of (n, k, i). The equality test at
that index succeeds.
-/

noncomputable def powerTemplateRoster (E : Nat → ZFSet.{0}) (j : Nat) : NameTree Nat := by
  classical
  exact match (Encodable.decode j : Option (Nat × Nat × Nat)) with
    | none => codedMembershipName E 0 0
    | some (n, k, i) =>
      if value (fun _ : Nat => True) (powerTemplateStage E k i) = E n then
        powerTemplateStage E k i
      else codedMembershipName E 0 n

theorem power_template_roster_value (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (i : Nat) :
    value (fun _ : Nat => True) (powerTemplateRoster E i) = repeatedPowerValues E i := by
  classical
  cases row : (Encodable.decode i : Option (Nat × Nat × Nat)) with
  | none =>
    simpa only [powerTemplateRoster, repeatedPowerValues, row] using
      coded_membership_value E tr (A := fun _ : Nat => True) (b := 0) trivial 0
  | some data =>
    rcases data with ⟨n, k, j⟩
    simp only [powerTemplateRoster, repeatedPowerValues, row]
    split
    · assumption
    · exact coded_membership_value E tr (A := fun _ : Nat => True) (b := 0) trivial n

theorem power_template_stage_listed (E : Nat → ZFSet.{0}) (k i : Nat)
    (inside : value (fun _ : Nat => True) (powerTemplateStage E k i) ∈ Set.range E) :
    powerTemplateStage E k i ∈ Set.range (powerTemplateRoster E) := by
  classical
  obtain ⟨n, eq⟩ := inside
  refine ⟨Encodable.encode (n, k, i), ?_⟩
  simp only [powerTemplateRoster, Encodable.encodek, ite_eq_left eq.symm]

theorem power_template_roster_has_stage (E : Nat → ZFSet.{0}) {t : NameTree Nat}
    (ht : t ∈ Set.range (powerTemplateRoster E)) :
    ∃ k i, powerTemplateStage E k i = t := by
  classical
  obtain ⟨n, rfl⟩ := ht
  cases row : (Encodable.decode n : Option (Nat × Nat × Nat)) with
  | none => exact ⟨0, 0, by simp only [powerTemplateStage, powerTemplateRoster, row]⟩
  | some data =>
    rcases data with ⟨v, k, i⟩
    by_cases eq : value (fun _ : Nat => True) (powerTemplateStage E k i) = E v
    · exact ⟨k, i, by simp only [powerTemplateRoster, row, ite_eq_left eq]⟩
    · exact ⟨0, v, by simp only [powerTemplateStage, powerTemplateRoster, row, ite_eq_right eq]⟩

/-!
### 16.196  Exercise. Close the literal Power operation over one roster

**Problem.** With the hypotheses of Section 16.193,
prove that the roster of Section 16.195 has exactly
the original value domain and is literally closed under
the power construction at every condition.

**Difficulty.** ★★★★★

**Conceptual hint.** Distinguish the fixed sequence of
values from the stages of growing name presentations.

**Strategy.** Locate a roster name at some stage,
including when it came from a fallback. Build its
power template at the next stage. Identify that
template with the power tree using the final roster.

**Solution.** The value at each roster position is
prescribed by Section 16.195. Those prescribed values
have the original range by Section 16.194, so the
value domain is exact. Each roster entry is either
a genuine stage entry or an original coded name, which
is a stage zero entry. For a name at stage k request a
power template at stage k+1. Its value belongs to the
source range by Section 16.194, so Section 16.195
lists it literally. Section 16.190 identifies the
power tree for the final roster with the template
used at that stage, because every final index kept its
prescribed value.
-/

theorem power_template_roster_exact (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E))
    (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) :
    valueDomain (fun _ : Nat => True) (Set.range (powerTemplateRoster E)) = Set.range E ∧
      PowerClosed (powerTemplateRoster E) := by
  classical
  let A : Nat → Prop := fun _ => True
  constructor
  · rw [← repeated_power_values_range E]
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, read⟩
      exact ⟨i, (power_template_roster_value E tr i).symm.trans read⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, power_template_roster_value E tr i⟩
  · intro p t ht
    obtain ⟨k, i, rfl⟩ := power_template_roster_has_stage E ht
    rw [nat_power_presentation]
    have seq : value A ∘ powerTemplateRoster E = repeatedPowerValues E :=
      funext (power_template_roster_value E tr)
    change semanticPowerNat (value A ∘ powerTemplateRoster E) p
      (powerTemplateStage E k i) ∈ Set.range (powerTemplateRoster E)
    rw [seq]
    let j := Encodable.encode ((2 : Nat), i, p)
    have output : powerTemplateStage E (k + 1) j =
        semanticPowerNat (repeatedPowerValues E) p (powerTemplateStage E k i) := by
      simp only [j, powerTemplateStage, Encodable.encodek]
    rw [← output]
    exact power_template_stage_listed E _ _
      (power_template_stage_inside E tr intersections powers _ _)

/-!
### 16.197  The same roster contains children and literal trims

A retained tree has the children it had at the
preceding stage. A trim has only children of its input.
The children of a power template are themselves trim
templates, so these too can be requested one at a time.

**Theorem.** Under the hypotheses of Section 16.193,
the final roster is closed under children. It also
contains the literal trim of any two admitted names.

**Proof.** Induct on the stage of a parent. The child
of a seed is another seed indexed by the membership
slot of Section 16.176. Retention and failed requests
use the induction hypothesis. For a trim the old
child is covered by the same hypothesis. For a power
template choose an original position for the prescribed
value at the slot. Request the corresponding trim of
the input. This child is now a stage entry and belongs
to the final roster by Sections 16.194 and 16.195.

For literal trim closure, choose a stage for the first
name and a source position for the value of the
second. Request that trim at the next stage.
Section 16.189 identifies the resulting name with
the literal construction over the final roster.
-/

theorem power_template_roster_children (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E))
    (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) :
    ClosedNames (Set.range (powerTemplateRoster E)) := by
  let T := Set.range (powerTemplateRoster E)
  have every (k : Nat) :
      ∀ i, ∀ j : slots (powerTemplateStage E k i),
        childAt (powerTemplateStage E k i) j ∈ T := by
    induction k with
    | zero =>
      intro i
      rw [powerTemplateStage, coded_membership_name_unfold]
      intro j
      change {n : Nat // E n ∈ E i} at j
      exact power_template_stage_listed E 0 j.val
        (power_template_stage_inside E tr intersections powers 0 j.val)
    | succ k ih =>
      intro i
      cases row : (Encodable.decode i : Option (Nat × Nat × Nat)) with
      | none =>
        have tree : powerTemplateStage E (k + 1) i = powerTemplateStage E k 0 := by
          simp only [powerTemplateStage, row]
        rw [tree]
        exact ih 0
      | some code =>
        rcases code with ⟨tag, n, data⟩
        cases tag with
        | zero =>
          have tree : powerTemplateStage E (k + 1) i = powerTemplateStage E k n := by
            simp only [powerTemplateStage, row]
          rw [tree]
          exact ih n
        | succ tag =>
          cases tag with
          | zero =>
            have tree : powerTemplateStage E (k + 1) i =
                semanticTrimNat (powerTemplateStage E k n) (E data) := by
              simp only [powerTemplateStage, row]
            rw [tree]
            intro j
            exact ih n j.1
          | succ tag =>
            have tree : powerTemplateStage E (k + 1) i =
                semanticPowerNat (repeatedPowerValues E) data (powerTemplateStage E k n) := by
              simp only [powerTemplateStage, row]
            rw [tree]
            intro j
            change Nat at j
            have listed : repeatedPowerValues E j ∈ Set.range E := by
              rw [← repeated_power_values_range E]
              exact ⟨j, rfl⟩
            obtain ⟨v, eq⟩ := listed
            change semanticTrimNat (powerTemplateStage E k n) (repeatedPowerValues E j) ∈ T
            rw [← eq]
            let req := Encodable.encode ((1 : Nat), n, v)
            have built : powerTemplateStage E (k + 1) req =
                semanticTrimNat (powerTemplateStage E k n) (E v) := by
              simp only [req, powerTemplateStage, Encodable.encodek]
            rw [← built]
            exact power_template_stage_listed E _ _
              (power_template_stage_inside E tr intersections powers _ _)
  intro t ht
  obtain ⟨k, i, rfl⟩ := power_template_roster_has_stage E ht
  exact every k i

theorem power_template_roster_trim (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E))
    (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E))
    {t s : NameTree Nat} (ht : t ∈ Set.range (powerTemplateRoster E))
    (hs : s ∈ Set.range (powerTemplateRoster E)) :
    trimTree (Set.range (powerTemplateRoster E)) t s ∈ Set.range (powerTemplateRoster E) := by
  obtain ⟨k, i, rfl⟩ := power_template_roster_has_stage E ht
  have inside : value (fun _ : Nat => True) s ∈ Set.range E := by
    rw [← (power_template_roster_exact E tr intersections powers).1]
    exact ⟨s, hs, rfl⟩
  obtain ⟨n, eq⟩ := inside
  rw [nat_trim_presentation, ← eq]
  let req := Encodable.encode ((1 : Nat), i, n)
  have built : powerTemplateStage E (k + 1) req =
      semanticTrimNat (powerTemplateStage E k i) (E n) := by
    simp only [req, powerTemplateStage, Encodable.encodek]
  rw [← built]
  exact power_template_stage_listed E _ _
    (power_template_stage_inside E tr intersections powers _ _)

/-!
### 16.198  Obtain the construction from the displayed theory

**Lemma.** A transitive reading of the displayed theory
has ambient intersections. Apply its separation instance
for the test that register zero belongs to register one.
Use an assignment constantly equal to the second set.
The resulting witness has the right membership test for
every admitted value. A member of either side of the
proposed equality is admitted by transitivity, since
it belongs to the witness or to the first set.
Set extensionality makes the witness the ambient
intersection.

**Corollary.** For the book's fixed sentences and schemes
there exists a countable transitive reading, together
with a natural-number roster for exactly that domain,
closed under literal children, trims and Power.

**Proof.** Apply Section 16.175 and enumerate its nonempty
countable domain. The intersection lemma supplies one
hypothesis of Section 16.193. The fixed theory contains
Power, so at any admissible assignment Section 10.43
supplies the internal power hypothesis. The preceding
construction now gives the claimed closures and the
exact value domain.

The closure under trims uses the atomic intersection
test only. Arbitrary cut and output requests, the search
tree, and the full closure premise of Section 16.27
are separate questions.
-/

theorem intersections_from_theory {M : Domain} (tr : TransitiveDomain M)
    (model : Realizes M (FixedPart ∪ SchemaPart)) : IntersectionsInside M := by
  intro x hx y hy
  let f : Formula := .member 0 1
  let a : Nat → ZFSet.{0} := fun _ => y
  have hf : separationF 0 (firstFresh f 0) (firstFresh f 0 + 1) f ∈
      FixedPart ∪ SchemaPart := Or.inr (Or.inl ⟨0, f, rfl⟩)
  have separates := (separation_read M a (fresh_pair f 0)).mp
    (model.2 a (fun _ => hy) _ hf)
  obtain ⟨z, hz, spec⟩ := separates x hx
  have eq : z = x ∩ y := by
    apply ZFSet.ext
    intro w
    have test (inside : w ∈ M) : w ∈ z ↔ w ∈ x ∧ w ∈ y := by
      have read := spec w inside
      change w ∈ z ↔ w ∈ x ∧
        assign a 0 w 0 ∈ assign a 0 w 1 at read
      rw [assigned, unassigned _ _ (by decide : (1 : Nat) ≠ 0)] at read
      exact read
    rw [ZFSet.mem_inter]
    exact ⟨fun h => (test (tr z hz w h)).mp h,
      fun h => (test (tr x hx w h.1)).mpr h⟩
  exact eq ▸ hz

theorem book_theory_has_power_closed_roster :
    ∃ (M : Domain) (L : Nat → NameTree Nat),
      M.Countable ∧ TransitiveDomain M ∧ Realizes M (FixedPart ∪ SchemaPart) ∧
      valueDomain (fun _ : Nat => True) (Set.range L) = M ∧
      ClosedNames (Set.range L) ∧ PowerClosed L ∧
      ∀ t ∈ Set.range L, ∀ s ∈ Set.range L, trimTree (Set.range L) t s ∈ Set.range L := by
  obtain ⟨M, small, tr, model⟩ := countable_transitive_fixed_theory_reading
  obtain ⟨b, hb⟩ := model.1
  let a : Nat → ZFSet.{0} := fun _ => b
  have powerIn : powerF ∈ FixedPart ∪ SchemaPart :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have powers := (power_read M a).mp (model.2 a (fun _ => hb) powerF powerIn)
  obtain ⟨E, rangeEq⟩ := small.exists_eq_range model.1
  have eTr : TransitiveDomain (Set.range E) := by rwa [← rangeEq]
  have eInter : IntersectionsInside (Set.range E) := by
    rw [← rangeEq]
    exact intersections_from_theory tr model
  have ePower : PowersInside (Set.range E) := by rwa [← rangeEq]
  have exactRoster := power_template_roster_exact E eTr eInter ePower
  exact ⟨M, powerTemplateRoster E, small, tr, model,
    exactRoster.1.trans rangeEq.symm,
    power_template_roster_children E eTr eInter ePower, exactRoster.2,
    fun _ ht _ hs => power_template_roster_trim E eTr eInter ePower ht hs⟩

/-!
### 16.199  Read any formula at a prescribed natural-number condition

The argument of Section 16.179 also works when the
family comes from a different construction. Its
relevant hypothesis is closure under children.

**Lemma.** In a child-closed family of natural-number
names, forcing at any given condition of an admissible
assignment agrees with truth in the value domain of
the all-accepting filter.

**Proof.** Section 16.148 supplies uniform truth with
the all-accepting filter. The forward implication uses
the given condition. For the reverse implication the
filter gives a forcing condition. Persistence gives
forcing at zero, and this one condition witnesses
density below every prescribed condition. Apply
formula closure.
-/

theorem nat_roster_forcing_read (T : Set (NameTree Nat)) (closed : ClosedNames T)
    (f : Formula) (v : Nat → NameTree Nat) (hv : OnDomain T v) (p : Nat) :
    forcesFormula T f v p ↔
      evaluateFormula (valueDomain (fun _ : Nat => True) T) f
        (value (fun _ : Nat => True) ∘ v) := by
  let A : Nat → Prop := fun _ => True
  have truth : UniformTruth T A :=
    full_generic_uniform_truth nat_all_conditions_generic closed
  have read := truth f v hv
  change (∃ q : Nat, True ∧ forcesFormula T f v q) ↔
    evaluateFormula (valueDomain A T) f (value A ∘ v) at read
  constructor
  · intro yes
    exact read.mp ⟨p, trivial, yes⟩
  · intro yes
    obtain ⟨q, _, force⟩ := read.mpr yes
    have zero := formula_persistent T f v force (Nat.zero_le q)
    exact formula_closure T f v p fun r _ => ⟨0, zero, Nat.zero_le r⟩

/-!
### 16.200  The separation witness supplies the literal cut

**Theorem.** Suppose a family of natural-number names
is child closed and contains every literal trim of
two admitted names. If its all-accepting value domain
satisfies Separation, the family contains every literal
cut for a formula and an admissible assignment.

**Proof.** Fix the input t and take a separation witness
y for its value, using the evaluated assignment. Choose
an admitted name for y. At each old slot the child
value belongs to the domain and to the value of t.
On this child the separation witness says exactly that
the updated assignment satisfies the test formula.
Section 16.199 replaces this truth assertion by the
forcing test at any proposed new guard. Updating a
name and then evaluating gives the same set assignment
as evaluating and then updating, by Section 9.4.

Thus the literal cut and the trim at the name for y
use the same test at every slot and every proposed
guard. The template of Section 16.189 identifies the
literal trees. The trim belongs to the family.
-/

theorem nat_cut_closed_of_trim_and_separation (T : Set (NameTree Nat))
    (closed : ClosedNames T)
    (trims : ∀ t ∈ T, ∀ s ∈ T, trimTree T t s ∈ T)
    (separation : SeparationScheme (valueDomain (fun _ : Nat => True) T)) :
    CutClosed T := by
  let A : Nat → Prop := fun _ => True
  intro f i v hv t ht
  have adm : ParametersIn (valueDomain A T) (value A ∘ v) :=
    fun k => ⟨v k, hv k, rfl⟩
  have input : value A t ∈ valueDomain A T := ⟨t, ht, rfl⟩
  obtain ⟨y, hy, spec⟩ := separation f i (value A ∘ v) adm _ input
  obtain ⟨s, hs, rfl⟩ := hy
  have tests :
      (fun (j : slots t) (q : Nat) =>
        forcesFormula T f (assign v i (childAt t j)) q) =
      (fun j _ => value A (childAt t j) ∈ value A s) := by
    funext j q
    apply propext
    have child := closed t ht j
    have admitted : value A (childAt t j) ∈ valueDomain A T := ⟨_, child, rfl⟩
    have member : value A (childAt t j) ∈ value A t :=
      (value_mem A t _).mpr ⟨j, trivial, rfl⟩
    have read := nat_roster_forcing_read T closed f (assign v i (childAt t j))
      (assign_domain hv i child) q
    change forcesFormula T f (assign v i (childAt t j)) q ↔
      evaluateFormula (valueDomain A T) f (value A ∘ assign v i (childAt t j)) at read
    rw [value_assign] at read
    have criterion := spec _ admitted
    exact read.trans ⟨fun h => criterion.mpr ⟨member, h⟩, fun h => (criterion.mp h).2⟩
  have eq : cutTree T t i f v = semanticTrimNat t (value A s) :=
    congrArg (testTrimNat t) tests
  rw [eq, ← nat_trim_presentation T t s]
  exact trims t ht s hs

/-!
### 16.201  Exercise. Obtain two global closures on a single roster

**Problem.** Prove that the book's displayed theory has
a countable transitive realization and a roster with
exactly that value domain, closed under children, all
literal power constructions and all literal cuts.

**Difficulty.** ★★★★★

**Conceptual hint.** Use the same roster for both
constructions. Its trim closure can be applied to a
witness chosen inside the already fixed value domain.

**Strategy.** Read Separation from the displayed
scheme at an arbitrary admissible assignment. Transfer
it to the value domain by the exact equality of
domains. Invoke Section 16.200.

**Solution.** Section 16.198 supplies the countable
transitive realization and its roster with literal
children, trims and Power. The displayed theory has
the separation sentence for each formula and the
fresh pair of indices. Evaluate that sentence at
the chosen admissible assignment. Section 10.34
converts this evaluation to the required separation
property. It holds in precisely the roster's value
domain. Section 16.200 then supplies literal cuts
there, leaving the previous Power closure intact.
The full closure premise of Section 16.27 still
includes other constructions.
-/

theorem separation_from_displayed_theory {M : Domain}
    (model : Realizes M (FixedPart ∪ SchemaPart)) : SeparationScheme M := by
  intro f i a adm
  have declared : separationF i (firstFresh f i) (firstFresh f i + 1) f ∈
      FixedPart ∪ SchemaPart := Or.inr (Or.inl ⟨i, f, rfl⟩)
  exact (separation_read M a (fresh_pair f i)).mp (model.2 a adm _ declared)

theorem book_theory_has_power_and_cut_closed_roster :
    ∃ (M : Domain) (L : Nat → NameTree Nat),
      M.Countable ∧ TransitiveDomain M ∧ Realizes M (FixedPart ∪ SchemaPart) ∧
      valueDomain (fun _ : Nat => True) (Set.range L) = M ∧
      ClosedNames (Set.range L) ∧ PowerClosed L ∧ CutClosed (Set.range L) := by
  obtain ⟨M, L, small, tr, model, domain, closed, powers, trims⟩ :=
    book_theory_has_power_closed_roster
  have separation : SeparationScheme (valueDomain (fun _ : Nat => True) (Set.range L)) := by
    rw [domain]
    exact separation_from_displayed_theory model
  exact ⟨M, L, small, tr, model, domain, closed, powers,
    nat_cut_closed_of_trim_and_separation _ closed trims separation⟩

end MathBooks.Forcing
