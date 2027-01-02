import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.160  Test a literal power name at a live collector

Sections 16.151–16.155 classify the inputs for which a
semantic witness exists. To use the conditional transfer
of Section 16.27 we need a statement about a particular
tree occurring in a list. Repeating entries or moving
them around leaves the range unchanged. Could this make
the required tree occur?

**Theorem.** Fix an encodable preorder, a starting
condition and an output-reflected roster. Let a filter
meet every dense set. Take any new enumeration with the
same range. If the collector's label and the outer guard
are both accepted, the power tree for this collector made
from the new enumeration is outside the common range.

**Proof.** Transfer child closure along the equality of
ranges and use the accepted filter to obtain uniform
truth. The collector belongs to the range by Section
16.100. Suppose the indicated power tree belonged to
that range. Evaluating it would give an admitted set.
For an admitted object, Sections 10.39 and 10.40
identify membership in that value with ordinary subset
containment in the collector's value. Transitivity makes
this the same as the internal containment test. The
evaluation would therefore be the internal power witness
excluded by Section 16.149. Both accepted labels have
separate roles. Acceptance of the inner label fixes the
value of the collector, while acceptance of the outer
guard makes the reverse power-tree implication available.
-/

theorem reindexed_collector_power_tree_missing {Q : Type} [Preorder Q] [Encodable Q]
    (start : Q) (seed : Nat → PresentedName Q) (E : Nat → NameTree Q)
    (same : Set.range E = Set.range (outputReflectedRoster seed))
    {A : Q → Prop} (all : RelativeGeneric A Set.univ)
    {b p : Q} (hb : A b) (hp : A p) :
    powerTree E p (indexedCollector b) ∉ Set.range E := by
  let t := indexedCollector b
  have ht : t ∈ Set.range E := by
    rw [same]
    exact (output_reflected_local_names start seed).2.2 b
  have closed : ClosedNames (Set.range E) := by
    rw [same]
    exact output_reflected_children start seed
  have truth := full_generic_uniform_truth all closed
  intro admitted
  have witness : ∃ u ∈ valueDomain A (Set.range E),
      ∀ z ∈ valueDomain A (Set.range E), z ∈ u ↔
        containedIn (valueDomain A (Set.range E)) z (value A t) := by
    refine ⟨value A (powerTree E p t), ⟨_, admitted, rfl⟩, ?_⟩
    intro z hz
    rw [contained_iff (domain_transitive closed A) hz]
    exact ⟨power_forward E all.1 truth closed ht,
      power_reverse E all.1 truth closed ht hp hz⟩
  rw [same] at witness
  exact output_reflected_no_collector_power start seed all hb witness

/-!
### 16.161  Exercise. Give the failed closure row explicitly

**Problem.** In the setting of Section 16.160, choose an
index i of the collector. Set the condition field of the
closure row to the accepted outer guard p, and set its
other name index to zero. Use empty scripts and parameter
lists and the zero register. Prove that the row fails at
its code. Deduce that the reindexed list cannot satisfy the
combined closure premise of Section 16.27. Give the
natural-number instance without retaining a genericity
assumption as a new hypothesis.

**Difficulty.** ★★★★

**Conceptual hint.** The power component of a row never
reads its script or its second name.

**Strategy.** Decode the chosen row by the encoder's
identity, then project its power component. Use Section
16.26f to pass from the failed code to failure of closure.

**Solution.** The row indexed by i and guarded by p has
power component asserting that the tree from Section
16.160 belongs to the range. If the coded test passed, it
would give that assertion, so the coded test fails. The
forward implication of Section 16.26f rules out the three
closures together. On the natural numbers take the
all-accepting filter of Section 16.150, which meets every
dense set, and use zero for both labels. The collector is
in the range, so any enumeration of it has an index i
with exactly the required equality.
-/

theorem reindexed_collector_fails_coded_row {Q : Type} [Preorder Q] [Encodable Q]
    (start : Q) (seed : Nat → PresentedName Q) (E : Nat → NameTree Q)
    (same : Set.range E = Set.range (outputReflectedRoster seed))
    {A : Q → Prop} (all : RelativeGeneric A Set.univ)
    {b p : Q} (hb : A b) (hp : A p) {i : Nat} (atIndex : E i = indexedCollector b) :
    ¬ closureAt E (Encodable.encode ((p, i, 0, [], [], 0) : ClosureRow Q)) := by
  let row : ClosureRow Q := (p, i, 0, [], [], 0)
  intro passed
  have test := passed row (Encodable.encodek row)
  have present : powerTree E p (E i) ∈ Set.range E := test.2.2.2.1
  rw [atIndex] at present
  exact reindexed_collector_power_tree_missing start seed E same all hb hp present

theorem reindexed_nat_roster_fails_combined_closure (seed : Nat → PresentedName Nat)
    (E : Nat → NameTree Nat)
    (same : Set.range E = Set.range (outputReflectedRoster seed)) :
    ¬ (FixedClosure E ∧ CutClosed (Set.range E) ∧ OutputClosed (Set.range E)) := by
  have present : indexedCollector (0 : Nat) ∈ Set.range E := by
    rw [same]
    exact (output_reflected_local_names 0 seed).2.2 0
  obtain ⟨i, atIndex⟩ := present
  intro combined
  have every := (countable_closure 0 E).mp combined
  exact reindexed_collector_fails_coded_row 0 seed E same nat_all_conditions_generic
    (b := 0) (p := 0) trivial trivial atIndex (every _)

/-!
### 16.162  Read a small well-founded relation as membership

The preceding exercise rules out the original roster,
up to reindexing. A different approach starts with a
relation modeling membership and represents it by sets.
For example, the lower point of a two-point chain can
stand for the empty set and the upper point for its
singleton. To make this construction for an arbitrary
small type of points, use a well-founded relation r. For
each point a, take the set of images of the predecessors
of a. This defines the image of a by well-founded
recursion since each of those images has already been
defined on a smaller point.

**Definition.** The membership collapse of a at r is
the range of the already constructed images of all
points b with r(b,a). The index set at this step is the
subtype of predecessors. Keeping that type small makes
its range a set in the stated universe.

**Lemma.** A set z belongs to the image of a exactly
when z is the image of one of its predecessors.

**Proof.** Unfold the fixed point once. The recursive
function consumes a predecessor and its proof of the
relation. Membership in its range supplies a predecessor
with the desired image equality. Conversely, pair a
predecessor with the proof of its relation to a and
apply the range membership rule.
-/

noncomputable def membershipCollapse {α : Type} {r : α → α → Prop}
    (wf : WellFounded r) (a : α) : ZFSet.{0} :=
  wf.fix (fun a previous =>
    ZFSet.range (fun b : {b : α // r b a} => previous b.1 b.2)) a

theorem membership_collapse_mem {α : Type} {r : α → α → Prop}
    (wf : WellFounded r) (a : α) (z : ZFSet.{0}) :
    z ∈ membershipCollapse wf a ↔ ∃ b, r b a ∧ membershipCollapse wf b = z := by
  rw [membershipCollapse, WellFounded.fix_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨b, hb⟩, eq⟩
    exact ⟨b, hb, eq⟩
  · rintro ⟨b, hb, eq⟩
    exact ⟨⟨b, hb⟩, eq⟩

/-!
### 16.163  Recover the relation from its collapse

Call r extensional if agreement of two predecessor sets
forces equality of the two points. This is a property of
the source relation. Every collapse already preserves
forward membership. To recover membership backwards,
we need the predecessor supplied by the range rule to
equal the proposed point.

**Theorem.** For a well-founded extensional relation
the collapse is injective, preserves and reflects the
relation, and has transitive range.

**Proof.** Induct on the first point a, allowing the
other point b to vary freely. Suppose their images
coincide. A predecessor z of a gives an image member
and therefore comes from some predecessor w of b. The
induction hypothesis at z compares it with arbitrary w,
so z equals w. For the reverse inclusion start with a
predecessor of b and find a matching predecessor of a.
Use induction at that matching point, which is smaller
than a. Extensionality turns the equal predecessor
sets into equality of points.

For the relation equivalence, the forward implication is
the membership lemma. In the reverse direction it gives
a predecessor with the proposed image, and injectivity
identifies the two points. Finally every member of an
image is itself the image of a predecessor. This proves
transitivity of the range. The transitivity step uses
only the membership lemma and does not need
extensionality.
-/

theorem membership_collapse_injective {α : Type} {r : α → α → Prop}
    (wf : WellFounded r)
    (extensional : ∀ a b, (∀ z, r z a ↔ r z b) → a = b) :
    Function.Injective (membershipCollapse wf) := by
  intro a
  induction a using wf.induction with
  | h a ih =>
    intro b equal
    apply extensional a b
    intro z
    constructor
    · intro hz
      have imageMem := (membership_collapse_mem wf a _).mpr ⟨z, hz, rfl⟩
      rw [equal] at imageMem
      obtain ⟨w, hw, eq⟩ := (membership_collapse_mem wf b _).mp imageMem
      have same := ih z hz eq.symm
      rw [← same] at hw
      exact hw
    · intro hz
      have imageMem := (membership_collapse_mem wf b _).mpr ⟨z, hz, rfl⟩
      rw [← equal] at imageMem
      obtain ⟨w, hw, eq⟩ := (membership_collapse_mem wf a _).mp imageMem
      have same := ih w hw eq
      rw [same] at hw
      exact hw

theorem membership_collapse_reflects {α : Type} {r : α → α → Prop}
    (wf : WellFounded r)
    (extensional : ∀ a b, (∀ z, r z a ↔ r z b) → a = b) (a b : α) :
    membershipCollapse wf a ∈ membershipCollapse wf b ↔ r a b := by
  rw [membership_collapse_mem]
  constructor
  · rintro ⟨c, hc, eq⟩
    have same := membership_collapse_injective wf extensional eq
    simpa only [same] using hc
  · intro step
    exact ⟨a, step, rfl⟩

theorem membership_collapse_transitive {α : Type} {r : α → α → Prop}
    (wf : WellFounded r) : TransitiveDomain (Set.range (membershipCollapse wf)) := by
  rintro _ ⟨a, rfl⟩ z hz
  obtain ⟨b, _, equal⟩ := (membership_collapse_mem wf a z).mp hz
  exact ⟨b, equal⟩

/-!
### 16.164  Exercise. A collapse can identify two points

**Problem.** Prove that a point with no predecessors
collapses to the empty set. Compute both images in the
two-point chain, taking false as the lower point and true
as the upper point. Then use an empty relation on the
same two points to show that well-foundedness alone does
not imply injectivity.

**Difficulty.** ★★★

**Conceptual hint.** At a predecessor-free point the
range in Section 16.162 has no indices.

**Strategy.** For the upper point use the unique lower
predecessor to test membership in its image. For the
empty relation compare the two points after computing
their images separately.

**Solution.** The membership lemma excludes every set
from the image of a predecessor-free point. Extensionality
of sets gives the empty set. In the chain the relation
holds just from false to true. An accessibility proof
starts at false, with no possible predecessor, then
reuses that proof at the only predecessor of true.
The upper image therefore has exactly the empty set
as a member, giving its singleton.

In the empty relation both points are accessible with
no recursive step. The two images are both empty even
though the Boolean points are different. The predecessor
sets are equal, which explains precisely the failure of
source extensionality in this example.
-/

theorem membership_collapse_no_predecessor {α : Type} {r : α → α → Prop}
    (wf : WellFounded r) {a : α} (empty : ∀ b, ¬ r b a) :
    membershipCollapse wf a = ∅ := by
  apply ZFSet.ext
  intro z
  rw [membership_collapse_mem]
  constructor
  · rintro ⟨b, hb, _⟩
    exact (empty b hb).elim
  · intro hz
    exact (ZFSet.notMem_empty z hz).elim

def twoPointMembership (a b : Bool) : Prop := a = false ∧ b = true

theorem two_point_membership_wf : WellFounded twoPointMembership := by
  have lower : Acc twoPointMembership false := by
    refine Acc.intro false ?_
    intro z h
    exact (Bool.noConfusion h.2)
  refine ⟨?_⟩
  intro b
  cases b with
  | false => exact lower
  | true =>
    refine Acc.intro true ?_
    intro z hz
    have equal : z = false := hz.1
    subst z
    exact lower

theorem two_point_membership_collapse :
    membershipCollapse two_point_membership_wf false = ∅ ∧
      membershipCollapse two_point_membership_wf true = ({∅} : ZFSet.{0}) := by
  have lower : membershipCollapse two_point_membership_wf false = ∅ :=
    membership_collapse_no_predecessor two_point_membership_wf
      (fun _ hz => Bool.noConfusion hz.2)
  refine ⟨lower, ZFSet.ext ?_⟩
  intro z
  rw [membership_collapse_mem, ZFSet.mem_singleton]
  constructor
  · rintro ⟨b, hb, eq⟩
    have equal : b = false := hb.1
    rw [equal, lower] at eq
    exact eq.symm
  · intro eq
    exact ⟨false, ⟨rfl, rfl⟩, lower.trans eq.symm⟩

theorem empty_bool_relation_not_injective :
    ∃ wf : WellFounded (fun _ _ : Bool => False),
      ¬ Function.Injective (membershipCollapse wf) := by
  have wf : WellFounded (fun _ _ : Bool => False) :=
    ⟨fun a => Acc.intro a (fun _ h => h.elim)⟩
  refine ⟨wf, ?_⟩
  intro injective
  have lower : membershipCollapse wf false = ∅ :=
    membership_collapse_no_predecessor wf (fun _ h => h)
  have upper : membershipCollapse wf true = ∅ :=
    membership_collapse_no_predecessor wf (fun _ h => h)
  exact Bool.noConfusion (injective (lower.trans upper.symm))

/-!
### 16.165  Transport every formula to the transitive range

An embedding of the relation handles membership atoms.
A reading of a theory also uses negation and quantifies
over the available points. We must verify that the
quantifier in the new domain ranges over exactly the
images of the old points, with the assigned register
updated in the same way.

**Definition.** Evaluate formulas on a small relation
by interpreting membership as that relation, equality
as equality of points, the Boolean constructors as
the corresponding connectives, and the existential as
an existential over all points.

**Theorem.** For a well-founded extensional relation,
a formula at an assignment of source points is true
exactly when it is true at the collapsed assignment
in the range of the collapse.

**Proof.** Induct on the formula with the assignment
arbitrary. Use Section 16.163 for the membership
and equality cases. Conjunction and negation follow
from the respective equivalences for the immediate
subformulas. For the existential, first note that
updating an assignment before applying the collapse
agrees with updating the collapsed assignment at
the same index using the collapsed witness. At that
index the new entries agree. At every other index
both functions return the old collapsed entry.

A source witness therefore supplies its image in the
range, and induction gives truth at the updated
assignment. Conversely, membership of a target
witness in the range gives a source preimage. Use
the same assignment identity and the reverse
induction implication. No ambient set outside the
range is tested by this existential.
-/

def evaluateMembershipRelation {α : Type} (r : α → α → Prop) :
    Formula → (Nat → α) → Prop
  | .member i j, v => r (v i) (v j)
  | .equal i j, v => v i = v j
  | .both f g, v => evaluateMembershipRelation r f v ∧ evaluateMembershipRelation r g v
  | .neg f, v => ¬ evaluateMembershipRelation r f v
  | .someAt i f, v => ∃ a : α, evaluateMembershipRelation r f (assign v i a)

theorem membership_collapse_reads {α : Type} {r : α → α → Prop}
    (wf : WellFounded r)
    (extensional : ∀ a b, (∀ z, r z a ↔ r z b) → a = b)
    (f : Formula) (v : Nat → α) :
    evaluateMembershipRelation r f v ↔
      evaluateFormula (Set.range (membershipCollapse wf)) f (membershipCollapse wf ∘ v) := by
  induction f generalizing v with
  | member i j =>
    exact (membership_collapse_reflects wf extensional (v i) (v j)).symm
  | equal i j =>
    exact ⟨fun equal => congrArg (membershipCollapse wf) equal,
      fun equal => membership_collapse_injective wf extensional equal⟩
  | both f g ihf ihg =>
    exact and_congr (ihf v) (ihg v)
  | neg f ih =>
    exact not_congr (ih v)
  | someAt i f ih =>
    let collapse := membershipCollapse wf
    let D := Set.range collapse
    change (∃ x : α, evaluateMembershipRelation r f (assign v i x)) ↔
      ∃ z ∈ D, evaluateFormula D f (assign (collapse ∘ v) i z)
    have update (x : α) : assign (collapse ∘ v) i (collapse x) = collapse ∘ assign v i x := by
      funext j
      by_cases equal : j = i <;> simp [assign, Function.comp_apply, equal]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨collapse x, ⟨x, rfl⟩, ?_⟩
      rw [update]
      exact (ih (assign v i x)).mp hx
    · rintro ⟨z, ⟨x, rfl⟩, hz⟩
      refine ⟨x, (ih (assign v i x)).mpr ?_⟩
      rw [← update]
      exact hz

/-!
### 16.166  Turn source truth into a book reading

**Corollary.** Assume the source type has a point and
every formula in a theory is true under every source
assignment. For a well-founded extensional source
relation, the transitive range of the collapse realizes
that theory.

**Proof.** The image of the chosen point proves
nonemptiness. For an assignment in the range choose a
source preimage for each of its entries. The collapsed
assignment equals the given one by functional
extensionality. Apply Section 16.165 separately to
each assumption at this same source assignment.
Transitivity was proved in Section 16.163.

This supplies a reading from an externally given
small well-founded extensional source. To use it
starting from the consistency hypothesis of Section
16.27, one still needs to produce such a source.
One must also verify the three literal closures of
the name list for any application that uses the
earlier conditional transfer.
-/

theorem membership_collapse_realizes {α : Type} {r : α → α → Prop}
    (wf : WellFounded r)
    (extensional : ∀ a b, (∀ z, r z a ↔ r z b) → a = b)
    (a₀ : α) (Γ : Set Formula)
    (valid : ∀ (v : Nat → α) (f : Formula), f ∈ Γ → evaluateMembershipRelation r f v) :
    TransitiveDomain (Set.range (membershipCollapse wf)) ∧
      Realizes (Set.range (membershipCollapse wf)) Γ := by
  refine ⟨membership_collapse_transitive wf, ⟨_, a₀, rfl⟩, ?_⟩
  intro a ha f hf
  let v : Nat → α := fun i => Classical.choose (ha i)
  have reads : membershipCollapse wf ∘ v = a := by
    funext i
    exact Classical.choose_spec (ha i)
  rw [← reads]
  exact (membership_collapse_reads wf extensional f v).mp (valid v f hf)

end MathBooks.Forcing
