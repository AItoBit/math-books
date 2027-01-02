import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.176  Build names from a transitive enumeration

Section 16.175 returns a small reading. To turn its sets
into a named domain, first choose a roster of their values.
The usual check-name construction starts with a
representative of each quotient set. A representative
chosen independently for a child need not be the same
presentation as the subtree of its parent. We will
construct the whole roster recursively on the indices.

**Definition.** On the positions of an enumeration E, put
k below i for this recursion when E(k) belongs to E(i).
The name at position i has one slot for each such k.
Use the same guard b at every slot, and use the recursively
constructed name at k for the child.

**Lemma.** This recursion is well-founded. Its defining
equation has the stated slots, labels and children.

**Proof.** The relation on positions is the pullback of
ambient membership along E, so well-foundedness of
membership supplies well-foundedness on the positions.
Apply the fixed-point equation for the well-founded
recursor. Its recursive argument is applied only at
indices giving a membership witness. Repeated entries
need no separate treatment in this recursion.
-/

noncomputable def codedMembershipName {Q : Type}
    (E : Nat → ZFSet.{0}) (b : Q) (i : Nat) : NameTree Q :=
  (InvImage.wf E ZFSet.mem_wf).fix
    (fun n rec =>
      guarded (fun _ : {k : Nat // E k ∈ E n} => b)
        (fun k => rec k.val k.property)) i

theorem coded_membership_name_unfold {Q : Type}
    (E : Nat → ZFSet.{0}) (b : Q) (i : Nat) :
    codedMembershipName E b i =
      guarded (fun _ : {k : Nat // E k ∈ E i} => b)
        (fun k => codedMembershipName E b k.val) := by
  unfold codedMembershipName
  rw [WellFounded.fix_eq]

/-!
### 16.177  Evaluate the names and recover the original domain

**Theorem.** The coded roster is closed under literal
children. If its set of listed values is transitive, an
accepting selector gives value E(i) to the name at i.
Its whole value domain is then the range of E.

**Proof.** The child at a slot of the name at i is the
name at the position specified by that slot. It therefore
belongs to the same roster. For evaluation, use
well-founded induction on the relation of Section 16.176.
A member of the value comes from a selected slot by
Section 6.22. The induction hypothesis identifies that
child value with E(k), which is a member of E(i) by
construction. Conversely, transitivity puts every member
z of E(i) in the range of E. Choose a position k with
E(k) equal to z. This position defines a slot, its guard
is accepted and the induction hypothesis computes its
child value. Extensionality of sets identifies the two
values.

For the whole roster, evaluating an admitted name gives
one of the listed sets. In the other direction, to admit
a listed set take the name at any of its positions.
-/

theorem coded_membership_children {Q : Type}
    (E : Nat → ZFSet.{0}) (b : Q) :
    ClosedNames (Set.range (codedMembershipName E b)) := by
  rintro _ ⟨i, rfl⟩
  rw [coded_membership_name_unfold]
  intro k
  change {j : Nat // E j ∈ E i} at k
  exact ⟨k.val, rfl⟩

theorem coded_membership_value {Q : Type}
    (E : Nat → ZFSet.{0}) (tr : TransitiveDomain (Set.range E))
    {A : Q → Prop} {b : Q} (hb : A b) (i : Nat) :
    value A (codedMembershipName E b i) = E i := by
  induction i using (InvImage.wf E ZFSet.mem_wf).induction with
  | h i ih =>
    apply ZFSet.ext
    intro z
    rw [coded_membership_name_unfold, value_mem]
    constructor
    · rintro ⟨k, _, eq⟩
      change {j : Nat // E j ∈ E i} at k
      change value A (codedMembershipName E b k.val) = z at eq
      rw [ih k.val k.property] at eq
      rw [← eq]
      exact k.property
    · intro hz
      obtain ⟨k, rfl⟩ := tr (E i) ⟨i, rfl⟩ z hz
      exact ⟨⟨k, hz⟩, hb, ih k hz⟩

theorem coded_membership_domain {Q : Type}
    (E : Nat → ZFSet.{0}) (tr : TransitiveDomain (Set.range E))
    {A : Q → Prop} {b : Q} (hb : A b) :
    valueDomain A (Set.range (codedMembershipName E b)) = Set.range E := by
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, eq⟩
    exact ⟨i, (coded_membership_value E tr hb i).symm.trans eq⟩
  · rintro ⟨i, rfl⟩
    exact ⟨codedMembershipName E b i, ⟨i, rfl⟩, coded_membership_value E tr hb i⟩

/-!
### 16.178  Exercise. A missing child changes the evaluated set

**Problem.** Let every entry of E be the singleton of the
empty set. Show that its range is not transitive and that
the coded name at any index evaluates to the empty set.
Explain why accepting the guard cannot repair the missing
value.

**Difficulty.** ★★★

**Conceptual hint.** The sole member of the listed set
does not occur anywhere in the list.

**Strategy.** Use a membership in the listed singleton
to test transitivity, and use the slot equation to compute
the name value.

**Solution.** The empty set belongs to the singleton but
is not itself the singleton. Thus transitivity would
require a value that the list omits. A slot of any coded
name would require the listed singleton to belong to
itself, because every position gives that same value.
Ambient membership is irreflexive, so no slot exists.
The evaluation therefore has no members. The selector
interacts only with slots that are present.
-/

theorem coded_membership_singleton_seed {Q : Type}
    (A : Q → Prop) (b : Q) (i : Nat) :
    let E := fun _ : Nat => ({∅} : ZFSet.{0})
    ¬ TransitiveDomain (Set.range E) ∧
      value A (codedMembershipName E b i) = ∅ := by
  let E := fun _ : Nat => ({∅} : ZFSet.{0})
  change ¬ TransitiveDomain (Set.range E) ∧
    value A (codedMembershipName E b i) = ∅
  constructor
  · intro transitive
    have mem : (∅ : ZFSet.{0}) ∈ E 0 := ZFSet.mem_singleton.mpr rfl
    obtain ⟨k, eq⟩ := transitive (E 0) ⟨0, rfl⟩ ∅ mem
    change ({∅} : ZFSet.{0}) = ∅ at eq
    change (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) at mem
    rw [eq] at mem
    exact ZFSet.notMem_empty _ mem
  · apply ZFSet.ext
    intro z
    constructor
    · intro mem
      rw [coded_membership_name_unfold, value_mem] at mem
      obtain ⟨k, _, _⟩ := mem
      change {j : Nat // E j ∈ E i} at k
      have loop : ({∅} : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := k.property
      exact (ZFSet.mem_irrefl _ loop).elim
    · intro hz
      exact (ZFSet.notMem_empty _ hz).elim

/-!
### 16.179  The least condition lets us read forcing exactly

Use the usual natural-number preorder and accept all
conditions. The filter meets every dense set by Section
16.150. Zero is below every condition. In particular,
if zero forces a formula, the set of its forcing conditions
is dense below every p, even if p itself is not zero.

**Theorem.** For the coded roster of a transitive
enumeration, forcing at any natural-number condition is
equivalent to evaluation at the corresponding value
assignment in the original domain.

**Proof.** Child closure and the all-accepting filter give
uniform truth by Section 16.148. Its expression for truth
is that some accepted condition forces the formula. Its
value domain is the range of E by Section 16.177. A proof
at p supplies one such condition, since every condition is
accepted. Conversely get an accepted forcing condition
from truth. Persistence gives a proof at zero. For any
refinement q of p, zero refines q and still forces the
formula. Apply density closure to conclude at p.
-/

theorem coded_nat_forces_iff (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (b p : Nat)
    (f : Formula) (v : Nat → NameTree Nat)
    (hv : OnDomain (Set.range (codedMembershipName E b)) v) :
    forcesFormula (Set.range (codedMembershipName E b)) f v p ↔
      evaluateFormula (Set.range E) f (value (fun _ : Nat => True) ∘ v) := by
  let T := Set.range (codedMembershipName E b)
  let A : Nat → Prop := fun _ => True
  have closed : ClosedNames T := coded_membership_children E b
  have truth : UniformTruth T A :=
    full_generic_uniform_truth nat_all_conditions_generic closed
  have read := truth f v hv
  change (∃ q : Nat, True ∧ forcesFormula T f v q) ↔
    evaluateFormula (valueDomain A T) f (value A ∘ v) at read
  rw [coded_membership_domain E tr (A := A) (b := b) trivial] at read
  constructor
  · intro h
    exact read.mp ⟨p, trivial, h⟩
  · intro holds
    obtain ⟨q, _, yes⟩ := read.mpr holds
    have zero := formula_persistent T f v yes (Nat.zero_le q)
    exact formula_closure T f v p (fun r _ => ⟨0, zero, Nat.zero_le r⟩)




/-!
### 16.180  Lift a theory reading to forcing

**Theorem.** Suppose a nonempty transitive domain M is
countable and realizes a theory Γ in the sense of Section
16.1. There is a name roster indexed by the natural
numbers that is closed under children, reads exactly M
and forces Γ at every natural-number condition.

**Proof.** First suppose an enumeration of M is given.
An admissible name assignment gives an admissible set
assignment by evaluating each register. Indeed, each
name in the assignment is the name at some roster
position k, and its value is E(k) by Section 16.177.
Given a formula in Γ, realization supplies truth at
this assignment. Section 16.179 supplies forcing at
each p.

For an abstract M, its nonemptiness and countability
give a surjection from the natural numbers onto M.
Use its values in the ambient set type as E. Transfer
transitivity and realization along the range equality,
then use the first part. The range equality also gives
the stated value domain, and child closure holds for all
enumerations.

**Converse.** If the coded roster forces Γ at a fixed
condition, the range of E realizes Γ. Indeed, the roster
has a name at position zero and the all-accepting filter
accepts the specified condition. Section 16.11 gives a
reading of Γ in the value domain. Section 16.177
identifies that domain with the range of E.
-/

theorem coded_nat_forces_theory (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (b : Nat)
    {Γ : Set Formula} (model : Realizes (Set.range E) Γ) :
    ∀ p : Nat, ForcesTheory (Set.range (codedMembershipName E b)) p Γ := by
  intro p f hf v hv
  have adm : ParametersIn (Set.range E) (value (fun _ : Nat => True) ∘ v) := by
    intro j
    obtain ⟨k, eq⟩ := hv j
    change value (fun _ : Nat => True) (v j) ∈ Set.range E
    rw [← eq, coded_membership_value E tr
      (A := fun _ : Nat => True) (b := b) trivial]
    exact ⟨k, rfl⟩
  exact (coded_nat_forces_iff E tr b p f v hv).mpr (model.2 _ adm f hf)

theorem coded_nat_theory_iff (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (b p : Nat) (Γ : Set Formula) :
    ForcesTheory (Set.range (codedMembershipName E b)) p Γ ↔
      Realizes (Set.range E) Γ := by
  constructor
  · intro forced
    let T := Set.range (codedMembershipName E b)
    let A : Nat → Prop := fun _ => True
    have ne : T.Nonempty := ⟨codedMembershipName E b 0, ⟨0, rfl⟩⟩
    have truth : UniformTruth T A :=
      full_generic_uniform_truth nat_all_conditions_generic
        (coded_membership_children E b)
    have accepted : A p := trivial
    have reading := realized_at ne forced truth accepted
    rw [coded_membership_domain E tr (A := A) (b := b) trivial] at reading
    exact reading
  · intro model
    exact coded_nat_forces_theory E tr b model p

theorem exists_coded_nat_forces_theory (M : Domain) {Γ : Set Formula}
    (tr : TransitiveDomain M) (small : M.Countable) (model : Realizes M Γ) :
    ∃ E : Nat → ZFSet.{0}, Set.range E = M ∧
      ClosedNames (Set.range (codedMembershipName E (0 : Nat))) ∧
      valueDomain (fun _ : Nat => True) (Set.range (codedMembershipName E 0)) = M ∧
      ∀ p : Nat, ForcesTheory (Set.range (codedMembershipName E 0)) p Γ := by
  obtain ⟨E, rangeEq⟩ := small.exists_eq_range model.1
  have trE : TransitiveDomain (Set.range E) := by
    rw [← rangeEq]
    exact tr
  have modelE : Realizes (Set.range E) Γ := by
    rw [← rangeEq]
    exact model
  refine ⟨E, rangeEq.symm, coded_membership_children E 0, ?_, ?_⟩
  · exact (coded_membership_domain E trE (A := fun _ : Nat => True) (b := 0)
      trivial).trans rangeEq.symm
  · exact coded_nat_forces_theory E trE 0 modelE

/-!
### 16.181  A guard that the roster cannot have

The power constructor has a root slot for every roster
position. Its guard at position zero is p. An admitted
root, at any slot it has, carries the guard b fixed for
the whole roster. This comparison will distinguish two
root presentations even when their evaluated sets agree.

**Lemma.** Every root slot of every admitted coded name
has guard b. If p differs from b, the constructed power
tree at p is absent from the coded roster. In particular,
for the Nat roster with b = 0, literal power closure
fails.

**Proof.** For a name in the roster choose its position in
the enumeration. The defining equation of Section 16.176
gives guard b at each slot of that name. Now the power
tree at p has a slot at every position of the roster
index type, including position zero. At that slot its
guard is p by the power-tree definition. Admitting the
tree would give p = b. For the final assertion, use the
admitted name at position zero and run the power
constructor at condition one.
-/

theorem coded_membership_root_guard {Q : Type}
    (E : Nat → ZFSet.{0}) (b : Q) {t : NameTree Q}
    (present : t ∈ Set.range (codedMembershipName E b)) :
    ∀ j : slots t, labelAt t j = b := by
  obtain ⟨i, rfl⟩ := present
  rw [coded_membership_name_unfold]
  intro j
  rfl

theorem coded_membership_missing_power_guard {Q : Type} [Preorder Q]
    (E : Nat → ZFSet.{0}) {b p : Q} (different : p ≠ b) (t : NameTree Q) :
    powerTree (codedMembershipName E b) p t ∉
      Set.range (codedMembershipName E b) := by
  intro present
  let root : slots (powerTree (codedMembershipName E b) p t) := (0 : Nat)
  have guard : labelAt (powerTree (codedMembershipName E b) p t) root = b :=
    coded_membership_root_guard E b present root
  exact different guard

theorem coded_nat_roster_not_power_closed (E : Nat → ZFSet.{0}) :
    ¬ PowerClosed (codedMembershipName E (0 : Nat)) := by
  intro closed
  let t := codedMembershipName E (0 : Nat) 0
  exact coded_membership_missing_power_guard E (Nat.succ_ne_zero 0) t
    (closed 1 t ⟨0, rfl⟩)

/-!
### 16.182  Exercise. Forcing Power with the constructor absent

**Problem.** Produce a coded Nat roster that forces
the internal Power formula at every condition for every
admissible assignment, but does not contain all the power
trees. The source must have infinitely many values.

**Difficulty.** ★★★★

**Conceptual hint.** Use a domain that has powers in its
own sense, with its subset quantifiers restricted to
admitted values.

**Strategy.** Enumerate the domain consisting of the
finite ordinals together with the finite successors of
omega. Apply Section 16.179 to Power, and test the
literal constructor at one.

**Solution.** The domain of Section 16.123 contains the
finite ordinals. Position zero gives nonemptiness, and
the injectivity of the finite-ordinal map gives infinity.
The domain is countable by the two indexed families that define it
and transitive by Section 16.123. Its internal powers
exist by Section 16.124. Choose an enumeration and
use zero as the coded guard. The range equality makes
the value domain exactly the chosen ordinal domain.
For any p and any admitted name assignment,
the interpretation of Power in that domain is true by
Section 10.43. Section 16.179 transfers the truth to
forcing. Section 16.181 excludes the required power tree
at one. A witness for the formula can be given by a
value of a roster name even when this particular
constructor is absent from the roster.
-/

theorem coded_nat_power_without_power_closure :
    ∃ E : Nat → ZFSet.{0},
      Set.range E = ordinalSuccessorDomain collectedOmega ∧
      (Set.range E).Infinite ∧
      (∀ p : Nat, ∀ v, OnDomain (Set.range (codedMembershipName E 0)) v →
        forcesFormula (Set.range (codedMembershipName E 0)) powerF v p) ∧
      ¬ PowerClosed (codedMembershipName E (0 : Nat)) := by
  let M := ordinalSuccessorDomain collectedOmega
  have nonempty : M.Nonempty := ⟨finiteOrd 0, Or.inl ⟨0, rfl⟩⟩
  have small : M.Countable := ordinal_successor_domain_countable collectedOmega
  obtain ⟨E, rangeEq⟩ := small.exists_eq_range nonempty
  have trE : TransitiveDomain (Set.range E) := by
    rw [← rangeEq]
    exact ordinal_successor_domain_transitive mem_collected_omega
  refine ⟨E, rangeEq.symm, ?_, ?_, coded_nat_roster_not_power_closed E⟩
  · rw [← rangeEq]
    apply (Set.infinite_range_of_injective finiteOrd_injective).mono
    exact fun _ h => Or.inl h
  · intro p v hv
    apply (coded_nat_forces_iff E trE 0 p powerF v hv).mpr
    apply (power_read _ _).mpr
    rw [← rangeEq]
    exact ordinal_successor_domain_powers mem_collected_omega

/-!
### 16.183  The fixed sentences and schemes without literal closure

Section 16.182 compares Power with its particular name
constructor. Here the same comparison applies to the
entire theory of Section 16.26, provided we already have
a countable transitive realization.

**Corollary.** Let M be a countable transitive domain
realizing the union of the fixed sentences and both
schemes. A coded roster with value domain M forces this
union at every natural-number condition. It fails the
literal fixed closure required in Section 16.24.

**Proof.** Apply Section 16.180 to the theory in the
hypothesis. Take the resulting roster with guard zero.
Its value domain and theory forcing are given by that
construction. If the roster had fixed closure, the fourth
component of that closure would give literal power
closure. Section 16.181 supplies a counterexample at
condition one.

This implication starts with a realization. A proof
from a syntactic consistency premise would still need
to obtain a source that supports the intended argument.
-/

theorem coded_nat_fixed_theory_without_fixed_closure (M : Domain)
    (tr : TransitiveDomain M) (small : M.Countable)
    (model : Realizes M (FixedPart ∪ SchemaPart)) :
    ∃ E : Nat → ZFSet.{0},
      valueDomain (fun _ : Nat => True) (Set.range (codedMembershipName E 0)) = M ∧
      (∀ p : Nat, ForcesTheory (Set.range (codedMembershipName E 0)) p
        (FixedPart ∪ SchemaPart)) ∧
      ¬ FixedClosure (codedMembershipName E (0 : Nat)) := by
  obtain ⟨E, _, _, domainEq, all⟩ := exists_coded_nat_forces_theory M tr small model
  refine ⟨E, domainEq, all, ?_⟩
  intro closed
  obtain ⟨_, _, _, powers, _, _⟩ := closed
  exact coded_nat_roster_not_power_closed E powers

end MathBooks.Forcing
