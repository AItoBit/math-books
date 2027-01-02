import MathBooks.Forcing
import Mathlib.Data.Set.Countable

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.111  Form the relative powerset outside the domain

A transitive value domain can see only some subsets of an
object. The ambient powerset does exist in the surrounding
set theory. Separate from it each subset that belongs to
the domain. Call the resulting set the relative powerset
of the input over the domain.

**Definition.** The relative powerset of x over M is the
set of objects that both belong to M and are subsets of x.

**Proof of the membership rule.** Separation imposes two
tests. The first is membership in the ambient powerset,
which says exactly that the object is a subset of x. The
second is membership in M. Reorder these tests. No
transitivity or closure is needed to form this ambient
set or to prove its membership rule.
-/

def relativePower (M : Domain) (x : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun z => z ∈ M) x.powerset

theorem mem_relative_power {M : Domain} {x z : ZFSet.{0}} :
    z ∈ relativePower M x ↔ z ∈ M ∧ z ⊆ x := by
  rw [relativePower, ZFSet.mem_sep, ZFSet.mem_powerset, and_comm]

/-!
### 16.112  Exact condition for an internal power witness

**Theorem.** Let M be transitive and let u belong to M.
Then u passes the internal power test at x if and only
if u is the relative powerset of x over M.

**Proof.** Each element of u belongs to M by transitivity.
The same is true of each element of the relative
powerset by its membership rule. On these admitted
objects internal containment is ordinary inclusion.
The internal test and the membership rule therefore
give the same answer for each object.

**Corollary.** For a transitive domain, the power property
holds precisely when the relative powerset of each
admitted input is itself admitted. An internal witness
must be the relative powerset. If that set belongs to
the domain, the preceding equivalence makes it a
witness.
-/

theorem power_witness_eq_relative {M : Domain} (tr : TransitiveDomain M)
    {x u : ZFSet.{0}} (hu : u ∈ M) :
    (∀ z ∈ M, z ∈ u ↔ containedIn M z x) ↔ u = relativePower M x := by
  constructor
  · intro test
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have inside := tr u hu z hz
      exact mem_relative_power.mpr ⟨inside, (contained_iff tr inside).mp ((test z inside).mp hz)⟩
    · intro hz
      obtain ⟨inside, sub⟩ := mem_relative_power.mp hz
      exact (test z inside).mpr ((contained_iff tr inside).mpr sub)
  · rintro rfl z hz
    constructor
    · intro hit
      exact (contained_iff tr hz).mpr (mem_relative_power.mp hit).2
    · intro sub
      exact mem_relative_power.mpr ⟨hz, (contained_iff tr hz).mp sub⟩

theorem powers_inside_iff_relative_admitted {M : Domain} (tr : TransitiveDomain M) :
    PowersInside M ↔ ∀ x ∈ M, relativePower M x ∈ M := by
  constructor
  · intro powers x hx
    obtain ⟨u, hu, read⟩ := powers x hx
    exact (power_witness_eq_relative tr hu).mp read ▸ hu
  · intro closed x hx
    have hu := closed x hx
    exact ⟨_, hu, (power_witness_eq_relative tr hu).mpr rfl⟩

/-!
### 16.113  When a larger domain preserves the same answer

**Theorem.** If M is included in N, the relative powerset
over M is included in the one over N. The two sets are
equal exactly when every subset of x admitted by N
already belongs to M.

**Proof.** Membership in the smaller relative powerset
gives membership in M and inclusion in x. Keep the
inclusion and transfer domain membership to N. Equality
forces the reverse test on every new candidate. Conversely,
if all the larger domain's subsets were present in M,
transfer back each member of the larger relative set.
Extensionality then gives equality.

A fixed input does not imply a fixed answer. One new subset
of that input is enough to change it, even if the earlier
domain already contained every element of the input.
-/

theorem relative_power_mono {M N : Domain} (inc : M ⊆ N) (x : ZFSet.{0}) :
    relativePower M x ⊆ relativePower N x := by
  apply ZFSet.subset_def.mpr
  intro z hz
  obtain ⟨adm, sub⟩ := mem_relative_power.mp hz
  exact mem_relative_power.mpr ⟨inc adm, sub⟩

theorem relative_power_eq_iff {M N : Domain} (inc : M ⊆ N) (x : ZFSet.{0}) :
    relativePower M x = relativePower N x ↔ ∀ z ∈ N, z ⊆ x → z ∈ M := by
  constructor
  · intro e z hz sub
    have hit : z ∈ relativePower N x := mem_relative_power.mpr ⟨hz, sub⟩
    rw [← e] at hit
    exact (mem_relative_power.mp hit).1
  · intro visible
    apply ZFSet.ext
    intro z
    refine ⟨fun hz => ZFSet.subset_def.mp (relative_power_mono inc x) hz, ?_⟩
    intro hz
    obtain ⟨adm, sub⟩ := mem_relative_power.mp hz
    exact mem_relative_power.mpr ⟨visible z adm sub, sub⟩

/-!
### 16.114  Exercise. Every subset is present, yet the witness is missing

**Problem.** Suppose r is transitive as a set, in the
sense that each element of r is a subset of r. Consider
the domain consisting of all subsets of r. Prove that
this domain is transitive, contains r, and fails the
power property at r. Give the empty set as a boundary
example.

**Difficulty.** ★★★★

**Conceptual hint.** Distinguish belonging to the domain
from belonging to its proposed power witness.

**Strategy.** The relative powerset at r is the ambient
powerset. Test whether that ambient set is a subset of r
at the element r itself.

**Solution.** If x is a subset of r, any element y of x
belongs to r. By transitivity of r, y is a subset of r
and so belongs to the domain. The object r is admitted
by reflexivity of inclusion. All its subsets are
admitted, so its relative and ambient powersets coincide.
Every internal witness must equal this set by Section
16.112. But the ambient powerset contains r, whereas
r does not belong to itself. It is therefore not a
subset of r and cannot be admitted. For the empty root,
the same obstruction comes from the empty set belonging
to its own powerset.
-/

theorem transitive_subset_domain_without_power (r : ZFSet.{0})
    (transitive : ∀ y ∈ r, y ⊆ r) :
    let M : Domain := {y | y ⊆ r}
    TransitiveDomain M ∧ r ∈ M ∧ ¬ PowersInside M := by
  let M : Domain := {y | y ⊆ r}
  have tr : TransitiveDomain M := by
    intro x hx y hy
    exact transitive y (ZFSet.subset_def.mp hx hy)
  have root : r ∈ M := by
    change r ⊆ r
    exact ZFSet.subset_def.mpr fun _ hy => hy
  refine ⟨tr, root, ?_⟩
  intro power
  have inside := (powers_inside_iff_relative_admitted tr).mp power r root
  have hit : r ∈ relativePower M r := mem_relative_power.mpr ⟨root, root⟩
  exact ZFSet.mem_irrefl r (ZFSet.subset_def.mp inside hit)

theorem empty_subset_domain_without_power :
    ¬ PowersInside ({y | y ⊆ (∅ : ZFSet.{0})} : Domain) :=
  (transitive_subset_domain_without_power ∅ fun y hy => (ZFSet.notMem_empty y hy).elim).2.2

/-!
### 16.115  Encode a branch as a subset of an inductive input

An inductive set x contains every finite ordinal by
Section 10.48. It can contain other objects as well.
To encode a branch a, select from x only the finite
ordinals whose indices carry the value true.

**Lemma.** The selected object is a subset of x, and
its membership test at the finite ordinal n returns
exactly bit n of the branch. Separation retains only
elements of x. Injectivity of the finite ordinals
identifies the indices of equal ordinal values. In
the reverse direction the ordinal at n is available
by inductivity of x.

**Corollary.** The encoding is injective. For equal
encoded objects, the two membership tests agree at
each n, so the two Boolean values agree there.
-/

def branchSubset (x : ZFSet.{0}) (a : Branch) : ZFSet.{0} :=
  ZFSet.sep (fun y => ∃ n, finiteOrd n = y ∧ a n = true) x

theorem branch_subset_of (x : ZFSet.{0}) (a : Branch) : branchSubset x a ⊆ x :=
  ZFSet.sep_subset

theorem branch_subset_bit {x : ZFSet.{0}} (ind : InductiveObject x) (a : Branch) (n : Nat) :
    finiteOrd n ∈ branchSubset x a ↔ a n = true := by
  rw [branchSubset, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, k, e, bit⟩
    exact finiteOrd_injective e ▸ bit
  · intro bit
    exact ⟨contains_ordinals ind n, n, rfl, bit⟩

theorem branch_subset_injective {x : ZFSet.{0}} (ind : InductiveObject x) :
    Function.Injective (branchSubset x) := by
  intro a b e
  funext n
  have test : a n = true ↔ b n = true := by
    rw [← branch_subset_bit ind a n, ← branch_subset_bit ind b n, e]
  cases ha : a n <;> cases hb : b n <;> simp [ha, hb] at test ⊢

/-!
### 16.116  A countable roster cannot contain the ambient powerset here

**Theorem.** If M is countable and transitive and x is
inductive, its ambient powerset cannot belong to M.

**Proof.** If the powerset were admitted, all its elements
would be admitted by transitivity. Map each branch to the
admitted object given by Section 16.115. Equality of the
images implies equality of the underlying objects and
hence equality of branches. A countable domain would
then make the branches countable, contradicting the
diagonal argument from Chapter 12.

**Corollary.** The value domain of any natural-number
roster is countable. It is the range of the function
that reads each indexed name. In the combined roster,
take an accepted label and evaluate its indexed
collector. This value is an admitted inductive set
whose ambient powerset is outside the domain.

An internal power witness, if present, must consequently
account for a proper subcollection of the ambient
subsets. It can be countable externally.
-/

theorem ambient_power_outside_countable_domain {M : Domain} (small : Countable M)
    (tr : TransitiveDomain M) {x : ZFSet.{0}} (ind : InductiveObject x) :
    x.powerset ∉ M := by
  intro hx
  let send : Branch → M := fun a =>
    ⟨branchSubset x a, tr _ hx _ (ZFSet.mem_powerset.mpr (branch_subset_of x a))⟩
  have injective : Function.Injective send := by
    intro a b e
    exact branch_subset_injective ind (congrArg Subtype.val e)
  exact branches_not_countable injective.countable

variable {P : Type}

theorem value_domain_countable_range (J : Nat → NameTree P) (A : P → Prop) :
    Countable (valueDomain A (Set.range J)) := by
  have eq : valueDomain A (Set.range J) = Set.range (fun n => value A (J n)) := by
    ext z
    constructor
    · rintro ⟨t, ⟨n, rfl⟩, e⟩
      exact ⟨n, e⟩
    · rintro ⟨n, e⟩
      exact ⟨J n, ⟨n, rfl⟩, e⟩
  rw [eq]
  exact Set.countable_range _

variable [Preorder P]

theorem roster_inductive_without_ambient_power [Encodable P] (p : P)
    (L : Nat → PresentedName P) {A : P → Prop} (ha : ForcingFilter A) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    ∃ x ∈ M, InductiveObject x ∧ x.powerset ∉ M := by
  let M := valueDomain A (Set.range (outputReflectedRoster L))
  have tr : TransitiveDomain M := domain_transitive (output_reflected_children p L) A
  obtain ⟨b, hb⟩ := ha.1
  obtain ⟨_, _, collectors⟩ := output_reflected_local_names p L
  let x := value A (indexedCollector b)
  have ind : InductiveObject x := by
    change InductiveObject (value A (indexedCollector b))
    rw [indexedCollector_value hb]
    exact collectOrd_inductive hb
  exact ⟨x, ⟨indexedCollector b, collectors b, rfl⟩, ind,
    ambient_power_outside_countable_domain (value_domain_countable_range _ A) tr ind⟩

/-!
### 16.117  A power witness bounds the stages of all its subsets

**Theorem.** Fix the acceptance predicate and an input x. If x has an internal power witness, there
is a single successor round in which every admitted
subset of x already has a name.

**Proof.** Take a name for the witness. It occurs in some
round k and is retained in round k plus one. That
successor range is closed under children. If z is an
admitted subset of x, internal containment holds by
transitivity, and z belongs to the witness by its
defining test. Reading this membership produces an
accepted child of the chosen name with value z. That
child lies in the same successor range for every z.

This argument bounds the round independently of the
particular subset. Merely having a round for each
subset does not provide such a uniform bound.
-/

theorem roster_power_witness_bounds_subsets [Encodable P] (p : P)
    (L : Nat → PresentedName P) (A : P → Prop) (x : ZFSet.{0}) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    (∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x) →
    ∃ k, ∀ z ∈ M, z ⊆ x → z ∈ valueDomain A (outputRoundRange L (k + 1)) := by
  let M := valueDomain A (Set.range (outputReflectedRoster L))
  have tr : TransitiveDomain M := domain_transitive (output_reflected_children p L) A
  change (∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x) → _
  rintro ⟨u, ⟨t, ht, same⟩, reading⟩
  obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp ht
  have closed : ClosedNames (outputRoundRange L (k + 1)) :=
    (reflected_roster_locally_closed p (outputRosterSeeds (outputReflectedRound L k))).1
  have later := output_round_mono L (Nat.le_succ k) hk
  refine ⟨k, ?_⟩
  intro z hz sub
  have hit : z ∈ u := (reading z hz).mpr ((contained_iff tr hz).mpr sub)
  rw [← same] at hit
  obtain ⟨j, _, eq⟩ := (value_mem A t z).mp hit
  exact ⟨childAt t j, closed t later j, eq⟩

/-!
### 16.118  A separate diagonal subset for each round

For an inductive x and a sequence of values s, select
the finite ordinal at n when it is absent from s at n.
This produces a subset of x in the ambient set theory.

**Lemma.** At the finite ordinal n, membership in this
diagonal set is the negation of the corresponding test
for s at n. The ordinal belongs to x by inductivity.
If separation uses an index k with the same ordinal,
injectivity makes k equal to n. Conversely the index n
supplies a separation witness whenever its test fails.

**Corollary.** The diagonal set differs from every value
in the sequence. Equal sets would make the membership
test at that index equivalent to its own negation.
-/

def diagonalSubset (x : ZFSet.{0}) (s : Nat → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun y => ∃ n, finiteOrd n = y ∧ y ∉ s n) x

theorem diagonal_subset_of (x : ZFSet.{0}) (s : Nat → ZFSet.{0}) :
    diagonalSubset x s ⊆ x :=
  ZFSet.sep_subset

theorem diagonal_subset_test {x : ZFSet.{0}} (ind : InductiveObject x)
    (s : Nat → ZFSet.{0}) (n : Nat) :
    finiteOrd n ∈ diagonalSubset x s ↔ finiteOrd n ∉ s n := by
  rw [diagonalSubset, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, k, e, missed⟩
    exact finiteOrd_injective e ▸ missed
  · intro missed
    exact ⟨contains_ordinals ind n, n, rfl, missed⟩

theorem diagonal_subset_fresh {x : ZFSet.{0}} (ind : InductiveObject x)
    (s : Nat → ZFSet.{0}) (n : Nat) :
    diagonalSubset x s ≠ s n := by
  intro eq
  have test := diagonal_subset_test ind s n
  rw [eq] at test
  have missed : finiteOrd n ∉ s n := fun h => (test.mp h) h
  exact missed (test.mpr missed)

/-!
### 16.119  Exercise. Turn recurring new subsets into an obstruction

**Problem.** Take an inductive input x. Assume that for each successor round, the diagonal
subset formed from that round's sequence of evaluated names
belongs to the final domain. Prove that x has no internal
power witness.

**Difficulty.** ★★★★★

**Conceptual hint.** Use the round forced by a proposed
witness. A diagonal at an unrelated round need not help.

**Strategy.** Apply Section 16.117 to choose one round for
every admitted subset. Use Section 16.118 at that same
round and inspect the index assigned to its diagonal.

**Solution.** If a witness existed, all admitted subsets
of x would have names at some fixed successor round.
Its diagonal is a subset of x and is admitted by
hypothesis, so that round assigns it a name. The value
of this name is one entry in the round's evaluated
sequence. The diagonal differs from that entry at the
finite ordinal with the same index, a contradiction.

Admission of these diagonals is an extra condition.
The preceding fragment supplies separation for internal
parameters. A round's external enumeration need not
be an internal parameter, so those separation results
do not by themselves establish the condition.
-/

theorem no_roster_power_witness_of_round_diagonals [Encodable P] (p : P)
    (L : Nat → PresentedName P) (A : P → Prop) {x : ZFSet.{0}} (ind : InductiveObject x)
    (admission : ∀ k,
      diagonalSubset x (fun n => value A (outputReflectedRound L (k + 1) n).val) ∈
        valueDomain A (Set.range (outputReflectedRoster L))) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    ¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x := by
  change ¬ ∃ u ∈ valueDomain A (Set.range (outputReflectedRoster L)),
    ∀ z ∈ valueDomain A (Set.range (outputReflectedRoster L)),
      z ∈ u ↔ containedIn (valueDomain A (Set.range (outputReflectedRoster L))) z x
  intro witness
  obtain ⟨k, bound⟩ := roster_power_witness_bounds_subsets p L A x witness
  let s : Nat → ZFSet.{0} := fun n => value A (outputReflectedRound L (k + 1) n).val
  obtain ⟨t, ⟨j, rfl⟩, eq⟩ := bound _ (admission k) (diagonal_subset_of x s)
  exact diagonal_subset_fresh ind s j eq.symm

end MathBooks.Forcing
