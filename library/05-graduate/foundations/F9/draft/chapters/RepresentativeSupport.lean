import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.257  Relabelling preserves countable support

**Theorem.** For any map of labels, a tree with
countable support has a relabelled tree with countable
support.

**Proof.** Map every member of a countable closed
support by the same relabelling. The image is
countable and includes the new root. A root and its
relabelling use the same type of slots. At each slot,
the child of the new root is the image of the
original child. Closure of the original family
therefore supplies a preimage for each required child.
The label map need not preserve distinctions between
labels. Taking an image is enough.
-/

theorem relabel_has_name_support {X Y : Type} (f : X → Y) {t : NameTree X}
    (ht : HasCountableNameSupport t) : HasCountableNameSupport (relabelName f t) := by
  obtain ⟨S, small, closed, root⟩ := ht
  refine ⟨relabelName f '' S, small.image _, ?_, ⟨t, root, rfl⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  cases u with
  | mk layout children =>
    obtain ⟨J, labels⟩ := layout
    intro i
    change J at i
    change relabelName f (children i) ∈ relabelName f '' S
    exact ⟨children i, closed (guarded labels children) hu i, rfl⟩

/-!
### 16.258  Test the exact finite-ordinal children at one guard

**Lemma.** Relabelling the constant tree of a pre-set
gives the constant tree of the same pre-set with the
new constant label.

**Proof.** Induct on the displayed pre-set. At a node,
both constructions label all slots with the image of
the original constant label. The induction hypothesis
identifies the resulting families of children pointwise.

**Corollary.** For the exact check-name children of the
ordinal collector, countable support at guard zero is
equivalent to countable support at every guard.

**Proof.** To move from zero to a specified guard,
apply the previous section with the constant label map
to that guard. The lemma gives exactly the desired
tree, with the original pre-set representative. The
converse specializes at zero.
-/

theorem relabel_constant_tree {X Y : Type} (f : X → Y) (p : X) (x : PSet.{0}) :
    relabelName f (constantTree p x) = constantTree (f p) x := by
  induction x with
  | mk J children ih =>
    rw [constantTree, constantTree, relabel_node]
    exact congrArg (guarded (fun _ : J => f p)) (funext ih)

theorem literal_collector_support_at_zero_iff :
    (∀ n : Nat, HasCountableNameSupport (checkName (0 : Nat) (finiteOrd n))) ↔
      ∀ b : Nat, HasCountableNameSupport (collectOrd b) := by
  constructor
  · intro atZero b
    apply (literal_collector_support_iff b).mpr
    intro n
    have mapped := relabel_has_name_support (fun _ : Nat => b) (atZero n)
    change HasCountableNameSupport
      (relabelName (fun _ : Nat => b) (constantTree 0 (finiteOrd n).out)) at mapped
    rw [relabel_constant_tree] at mapped
    exact mapped
  · intro h
    exact (literal_collector_support_iff 0).mp (h 0)

/-!
### 16.259  Two presentations of the singleton of the empty set

**Construction.** Let the zero display have no slots.
For any nonempty slot type, put a copy of the zero
display at every slot. The result represents the
ordinal one.

**Proof.** Each member is the value of the zero
display, and a slot exists to witness membership of
that value. This proves equality with the singleton
of zero by extensionality. With one slot and with
a slot for every binary branch we get two constant
trees of the same value. If the trees were equal,
their slot types would agree. The one-slot type is
countable and the branch type is uncountable.
-/

def supportTestZero : PSet.{0} := ⟨Empty, Empty.elim⟩

def supportTestOne (J : Type) : PSet.{0} := ⟨J, fun _ => supportTestZero⟩

theorem support_test_zero_value (b : Nat) :
    value (fun _ : Nat => True) (constantTree b supportTestZero) = finiteOrd 0 := by
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    obtain ⟨i, _, _⟩ := (value_mem _ _ _).mp h
    exact Empty.elim i
  · exact fun hz => (ZFSet.notMem_empty z hz).elim

theorem support_test_one_value (J : Type) (w : J) (b : Nat) :
    value (fun _ : Nat => True) (constantTree b (supportTestOne J)) = finiteOrd 1 := by
  apply ZFSet.ext
  intro z
  rw [value_mem, finiteOrd_mem]
  constructor
  · rintro ⟨i, _, eq⟩
    change value (fun _ : Nat => True) (constantTree b supportTestZero) = z at eq
    exact ⟨0, by decide, (support_test_zero_value b).symm.trans eq⟩
  · rintro ⟨n, bound, eq⟩
    have zero : n = 0 := by omega
    subst n
    exact ⟨w, trivial, (support_test_zero_value b).trans eq⟩

theorem support_test_one_shapes_ne (b : Nat) :
    constantTree b (supportTestOne Branch) ≠ constantTree b (supportTestOne Unit) := by
  intro eq
  have same := congrArg slots eq
  change Branch = Unit at same
  apply branches_not_countable
  rw [same]
  infer_instance

/-!
### 16.260  Binary branches give distinct presentations of ordinal two

**Construction.** At the absent index of an optional
natural-number slot, put the zero display. At index n
choose one of the two presentations of one according
to the n-th bit. Every such display represents two.

**Proof.** The absent index contributes zero and the
index zero contributes one, regardless of its bit.
Each other slot contributes one. This is precisely
the membership test for the ordinal two.

**Lemma.** The actual constant trees obtained from
different binary branches are distinct.

**Proof.** Equal trees with the same root layout have
equal children at each of its fixed slots. At a natural
index, the two distinct presentations of one identify
the bit there. So equality of the trees implies
pointwise equality of the branches.
-/

def supportTestTwo (r : Branch) : PSet.{0} :=
  ⟨Option Nat, fun
    | none => supportTestZero
    | some n => if r n then supportTestOne Branch else supportTestOne Unit⟩

theorem support_test_two_value (r : Branch) (b : Nat) :
    value (fun _ : Nat => True) (constantTree b (supportTestTwo r)) = finiteOrd 2 := by
  have atSome (n : Nat) :
      value (fun _ : Nat => True)
        (constantTree b (if r n then supportTestOne Branch else supportTestOne Unit)) =
          finiteOrd 1 := by
    cases h : r n
    · simpa only [h, Bool.false_eq_true, ite_false] using support_test_one_value Unit () b
    · simpa only [h, ite_true] using support_test_one_value Branch (fun _ => false) b
  apply ZFSet.ext
  intro z
  rw [value_mem, finiteOrd_mem]
  constructor
  · rintro ⟨i, _, eq⟩
    change Option Nat at i
    cases i with
    | none => exact ⟨0, by decide, (support_test_zero_value b).symm.trans eq⟩
    | some n => exact ⟨1, by decide, (atSome n).symm.trans eq⟩
  · rintro ⟨n, bound, eq⟩
    have alternatives : n = 0 ∨ n = 1 := by omega
    rcases alternatives with rfl | rfl
    · exact ⟨none, trivial, (support_test_zero_value b).trans eq⟩
    · exact ⟨some 0, trivial, (atSome 0).trans eq⟩

theorem fixed_layout_child_eq {X J : Type} {labels : J → X} {f g : J → NameTree X}
    (h : guarded labels f = guarded labels g) (i : J) : f i = g i := by
  have args := congrArg (fun t : NameTree X => t.toSigma) h
  have children : HEq f g := (Sigma.mk.inj_iff.mp args).2
  exact congrFun (eq_of_heq children) i

theorem support_test_two_injective (b : Nat) :
    Function.Injective (fun r : Branch => constantTree b (supportTestTwo r)) := by
  intro r s equal
  funext n
  have child := fixed_layout_child_eq (J := Option Nat)
    (labels := fun _ => b) equal (some n)
  change constantTree b (if r n then supportTestOne Branch else supportTestOne Unit) =
    constantTree b (if s n then supportTestOne Branch else supportTestOne Unit) at child
  cases hr : r n <;> cases hs : s n
  · rfl
  · exact (support_test_one_shapes_ne b (by simpa [hr, hs] using child.symm)).elim
  · exact (support_test_one_shapes_ne b (by simpa [hr, hs] using child)).elim
  · rfl

/-!
### 16.261  A display of ordinal three with no countable support

**Construction.** Use two special slots for the
displays of zero and one. At each binary-branch slot
put the display of two associated with that branch.
The root evaluates to three.

**Proof.** Its possible member values are zero, one,
and two. The special slots witness zero and one,
and the all-false branch witnesses two. The finite
ordinal membership criterion gives the equality.

**Counterexample.** The constant tree on this
pre-set representative has no countable support.

**Proof.** Every child must appear in any child-closed
support containing the root. The preceding section
injects the uncountable type of branches into those
children. A countable support would make their type
countable, which contradicts the diagonal argument
from Section 12.19.
-/

def supportTestThree : PSet.{0} :=
  ⟨Option (Option Branch), fun
    | none => supportTestZero
    | some none => supportTestOne Unit
    | some (some r) => supportTestTwo r⟩

theorem support_test_three_value (b : Nat) :
    value (fun _ : Nat => True) (constantTree b supportTestThree) = finiteOrd 3 := by
  apply ZFSet.ext
  intro z
  rw [value_mem, finiteOrd_mem]
  constructor
  · rintro ⟨i, _, eq⟩
    change Option (Option Branch) at i
    rcases i with _ | (_ | r)
    · exact ⟨0, by decide, (support_test_zero_value b).symm.trans eq⟩
    · exact ⟨1, by decide, (support_test_one_value Unit () b).symm.trans eq⟩
    · exact ⟨2, by decide, (support_test_two_value r b).symm.trans eq⟩
  · rintro ⟨n, bound, eq⟩
    have alternatives : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases alternatives with rfl | rfl | rfl
    · exact ⟨none, trivial, (support_test_zero_value b).trans eq⟩
    · exact ⟨some none, trivial, (support_test_one_value Unit () b).trans eq⟩
    · exact ⟨some (some (fun _ => false)), trivial,
        (support_test_two_value _ b).trans eq⟩

theorem support_test_three_no_support (b : Nat) :
    ¬ HasCountableNameSupport (constantTree b supportTestThree) := by
  rintro ⟨S, small, closed, root⟩
  let G (r : Branch) : S :=
    ⟨constantTree b (supportTestTwo r), closed _ root (some (some r))⟩
  let : Countable S := small.to_subtype
  apply branches_not_countable
  exact Function.Injective.countable (f := G) (fun r s h =>
    support_test_two_injective b (congrArg Subtype.val h))

/-!
### 16.262  Exercise. Equal finite values can have different support

**Problem.** At any accepted natural-number guard,
exhibit two trees for the ordinal three such that
exactly one has countable support. Explain what this
comparison says about representatives of the quotient.

**Difficulty.** ★★★★★

**Conceptual hint.** Compare a finite index type with
the branch-indexed construction of Section 16.261.

**Strategy.** Use the indexed ordinal of Section 16.53
and the constant tree of the pre-set from Section 16.261.
Apply the value calculation of Section 7.2 to identify
the quotient class of that pre-set.

**Solution.** The indexed ordinal uses the finite
branching construction and evaluates to three by
Section 16.53a. Countable branching gives countable
support by Section 16.240. The constant tree from
Section 16.261 also evaluates to three. Its children
include a distinct tree for every binary branch,
so it has no countable support. By Section 7.2 the
pre-set itself belongs to the quotient class of three.
Thus the quotient class alone cannot guarantee
countable support for every representative. The support
test for the concrete representative chosen by
the check-name definition remains a separate question.
-/

theorem finite_ordinal_same_value_different_support (b : Nat) :
    ∃ x : PSet.{0}, ZFSet.mk x = finiteOrd 3 ∧
      (∀ B : Nat → Prop, B b → value B (indexedOrdinal b 3) = value B (constantTree b x)) ∧
      HasCountableNameSupport (indexedOrdinal b 3) ∧
      ¬ HasCountableNameSupport (constantTree b x) := by
  have represents : ZFSet.mk supportTestThree = finiteOrd 3 :=
    (constant_value (A := fun _ : Nat => True) (p := b) trivial supportTestThree).symm.trans
      (support_test_three_value b)
  refine ⟨supportTestThree, represents, ?_,
    countably_branching_has_name_support (indexedOrdinal_countably_branching b 3),
    support_test_three_no_support b⟩
  intro B accepted
  rw [indexedOrdinal_value accepted, constant_value accepted, represents]

/-!
### 16.263  The exact check name of ordinal zero has countable support

**Proposition.** The check name of zero at any natural
number guard has countable support, regardless of the
representative used by the quotient.

**Proof.** Evaluate with every label accepted. The
value of the check name is empty. If a slot existed,
its child value would belong to this empty set by the
membership test. Thus there are no children. The
singleton family consisting of the check name is
countable and child-closed.
-/

theorem check_zero_has_name_support (b : Nat) :
    HasCountableNameSupport (checkName b (finiteOrd 0)) := by
  let t := checkName b (finiteOrd 0)
  refine ⟨{t}, Set.countable_singleton t, ?_, rfl⟩
  intro u hu i
  have eq : u = t := hu
  subst u
  have member : value (fun _ : Nat => True) (childAt t i) ∈ value (fun _ : Nat => True) t :=
    (value_mem (fun _ : Nat => True) t _).mpr ⟨i, trivial, rfl⟩
  have evaluated : value (fun _ : Nat => True) t = ∅ := check_eval trivial (finiteOrd 0)
  rw [evaluated] at member
  exact (ZFSet.notMem_empty _ member).elim

/-!
### 16.264  Exact criteria for fixed closure at the reserved sequence

**Theorem.** Assume the local source conditions for
pairing, union, intersection and power, transitivity,
Separation, and admission of the ordinal collector
value. A roster with the reserved value sequence,
the fixed closure clauses and literal cuts exists
exactly when the check-name children at guard zero
have countable support and the reserved sequence
admits its first ranges.

**Proof.** From support at zero, relabel to every
guard and obtain support for the exact collectors.
Their common value is admitted. Add them as the
extra seeds of Section 16.254. That roster has the
reserved value sequence by the original reservation
equation. Its literal templates are given by Section
16.255. The seed retention supplies the exact
collectors, and Separation on the same value domain
gives literal cuts.

Conversely, the range of a roster is countable.
Its fixed closure makes that range child-closed
and puts the collector at zero in it. Thus the
range itself supports that collector and all its
children. Its literal search clause forces admission
of its own first ranges by Section 16.219. The
given equality of the sequences gives precisely the
reserved admission condition.
-/

theorem fixed_closure_reserved_profile_iff (E : Nat → ZFSet.{0})
    (tr : TransitiveDomain (Set.range E)) (pairs : PairsInside (Set.range E))
    (unions : UnionsInside (Set.range E)) (intersections : IntersectionsInside (Set.range E))
    (powers : PowersInside (Set.range E)) (omegaInside : collectedOmega ∈ Set.range E)
    (separation : SeparationScheme (Set.range E)) :
    ((∀ n : Nat, HasCountableNameSupport (checkName (0 : Nat) (finiteOrd n))) ∧
      FirstRangesInside (reservedValues E)) ↔
    ∃ L : Nat → NameTree Nat, value (fun _ : Nat => True) ∘ L = reservedValues E ∧
      FixedClosure L ∧ CutClosed (Set.range L) := by
  constructor
  · rintro ⟨supports, search⟩
    let extra : Nat → SupportedName Nat := fun b =>
      ⟨collectOrd b, literal_collector_support_at_zero_iff.mp supports b⟩
    have live i : value (fun _ : Nat => True) (extra i).val ∈ Set.range E := by
      change value (fun _ : Nat => True) (collectOrd i) ∈ Set.range E
      rwa [nat_collect_ord_value]
    obtain ⟨domain, seeds, closed⟩ :=
      support_roster_domain_and_children E tr pairs unions intersections powers search extra live
    obtain ⟨pairing, unionNames, powerNames, searchNames, trims⟩ :=
      support_roster_templates E tr pairs unions intersections powers search extra live
    have separates : SeparationScheme
        (valueDomain (fun _ : Nat => True) (Set.range (supportRoster E extra))) := by
      rwa [domain]
    exact ⟨supportRoster E extra, funext (reserved_roster_value E _ tr),
      ⟨closed, pairing, unionNames, powerNames, seeds, searchNames⟩,
      nat_cut_closed_of_trim_and_separation _ closed trims separates⟩
  · rintro ⟨L, seq, closure, _⟩
    obtain ⟨closed, _, _, _, collectors, search⟩ := closure
    have support : HasCountableNameSupport (collectOrd (0 : Nat)) :=
      ⟨Set.range L, Set.countable_range L, closed, collectors 0⟩
    exact ⟨(literal_collector_support_iff 0).mp support,
      seq ▸ search_closed_admits_first_ranges closed search⟩

end MathBooks.Forcing
