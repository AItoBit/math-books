import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P] [Encodable P]

/-!
### 16.132  Approximate the relative powerset by admitted values

The uniform bound in Section 16.130 is a condition
for obtaining one internal witness. Even without that
bound we can obtain a sequence of admitted approximations.
Each approximation contains only subsets of the input.
Every admitted subset occurs in the approximations at
arbitrarily large indices.

**Theorem.** Fix a filter with uniform truth for the
combined roster and an admitted name t. There is a
sequence S of admitted values satisfying the two
coverage properties just described for the value of t.

**Proof.** At index n, take a round at least as large
as both the input's round and the successor round of
index n. Section 16.128 supplies an admitted power
name using a list that retains the chosen round.
Section 16.104 reads each member of its value as
an intersection with the input value. Such an
intersection is always a subset. Any subset already
named at the successor round of index n occurs in
this value, since intersecting that subset with the
input leaves the subset unchanged.

Choose one such admitted value at each index. Given
an admitted subset and a lower bound N on the index,
choose a round in which that subset has a name, and
take n at least as large as both that round and N.
The approximation at n then contains the subset.
-/

theorem roster_power_approximations (p : P)
    (L : Nat → PresentedName P) {A : P → Prop} (ha : ForcingFilter A)
    (good : UniformTruth (Set.range (outputReflectedRoster L)) A)
    {t : NameTree P} (ht : t ∈ Set.range (outputReflectedRoster L)) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    ∃ S : Nat → ZFSet.{0}, (∀ n, S n ∈ M) ∧
      (∀ n z, z ∈ S n → z ⊆ value A t) ∧
      ∀ z ∈ M, z ⊆ value A t → ∀ N, ∃ n ≥ N, z ∈ S n := by
  let T := Set.range (outputReflectedRoster L)
  let M := valueDomain A T
  have closed : ClosedNames T := output_reflected_children p L
  obtain ⟨j, hj⟩ := (mem_output_reflected_roster L).mp ht
  obtain ⟨b, hb⟩ := ha.1
  have available (n : Nat) : ∃ u ∈ M, (∀ z ∈ u, z ⊆ value A t) ∧
      ∀ z ∈ valueDomain A (outputRoundRange L (n + 1)), z ⊆ value A t → z ∈ u := by
    let r := max j (n + 1)
    have input : t ∈ outputRoundRange L r := output_round_mono L (le_max_left _ _) hj
    obtain ⟨J, keeps, sub, stores⟩ := output_round_admits_earlier_power p L r
    refine ⟨_, ⟨powerTree J b t, stores b t input, rfl⟩, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, e⟩ := (earlier_power_membership J sub ha good closed ht hb z).mp hz
      rw [← e]
      exact ZFSet.subset_def.mpr fun _ h => (ZFSet.mem_inter.mp h).1
    · intro z hz hsub
      obtain ⟨s, hs, reads⟩ := hz
      obtain ⟨i, e⟩ := keeps (output_round_mono L (le_max_right _ _) hs)
      apply (earlier_power_membership J sub ha good closed ht hb z).mpr
      refine ⟨i, ?_⟩
      rw [(congrArg (value A) e).trans reads]
      apply ZFSet.ext
      intro y
      rw [ZFSet.mem_inter]
      exact ⟨And.right, fun hy => ⟨ZFSet.subset_def.mp hsub hy, hy⟩⟩
  let S : Nat → ZFSet.{0} := fun n => Classical.choose (available n)
  have spec (n : Nat) : S n ∈ M ∧ (∀ z ∈ S n, z ⊆ value A t) ∧
      ∀ z ∈ valueDomain A (outputRoundRange L (n + 1)), z ⊆ value A t → z ∈ S n :=
    Classical.choose_spec (available n)
  refine ⟨S, fun n => (spec n).1, fun n => (spec n).2.1, ?_⟩
  rintro z ⟨s, hs, reads⟩ hsub N
  obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp hs
  let n := max k N
  have stage : s ∈ outputRoundRange L (n + 1) :=
    output_round_mono L (le_trans (le_max_left k N) (Nat.le_succ n)) hk
  exact ⟨n, le_max_right k N, (spec n).2.2 z ⟨s, stage, reads⟩ hsub⟩

/-!
### 16.133  Recover the exact relative powerset outside the domain

**Lemma.** Let M be transitive and let S be a sequence
of admitted objects. Assume each member of each S n
is a subset of x, and every admitted subset of x
belongs to some S n. The ambient union of the range
of S is the relative powerset of x over M.

**Proof.** An element of one S n belongs to M by
transitivity and is a subset of x by hypothesis.
Conversely an admitted subset of x belongs to an
S n by coverage and hence belongs to the ambient
union. The two directions are exactly the membership
rule from Section 16.111.

This identity concerns a set formed in the surrounding
set theory. It leaves open whether the range used to
form that union is itself admitted.
-/

theorem relative_power_eq_sUnion_of_cover {M : Domain} (tr : TransitiveDomain M)
    (x : ZFSet.{0}) (S : Nat → ZFSet.{0}) (inside : ∀ n, S n ∈ M)
    (sound : ∀ n z, z ∈ S n → z ⊆ x)
    (cover : ∀ z ∈ M, z ⊆ x → ∃ n, z ∈ S n) :
    relativePower M x = ZFSet.sUnion (ZFSet.range S) := by
  apply ZFSet.ext
  intro z
  rw [mem_relative_power, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨hz, sub⟩
    obtain ⟨n, hit⟩ := cover z hz sub
    exact ⟨S n, ZFSet.mem_range.mpr ⟨n, rfl⟩, hit⟩
  · rintro ⟨y, hy, hz⟩
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hy
    exact ⟨tr (S n) (inside n) z hz, sound n z hz⟩

/-!
### 16.134  An admitted collection is sufficient

**Lemma.** In a transitive domain, an admitted internal
union witness for an admitted family agrees with the
ambient union.

**Proof.** Every member of the internal witness is
admitted, so its test gives an admitted family member
and ordinary union membership. Conversely, if z is
in the ambient union, the corresponding family member
is admitted by transitivity, and its member z is
admitted as well. The internal test now puts z in
the witness. Extensionality gives equality.

**Theorem.** In a transitive domain with internal
unions, an admitted collection of approximations as
in Section 16.133 suffices for an internal power
witness at x.

**Proof.** Apply internal unions to the range of S.
The preceding lemma identifies the resulting admitted
object with the ambient union of that range. The
approximation identity then identifies it with the
relative powerset. Section 16.112 supplies the exact
internal subset test.
-/

theorem internal_union_eq_sUnion {M : Domain} (tr : TransitiveDomain M)
    {f u : ZFSet.{0}} (hf : f ∈ M) (hu : u ∈ M)
    (read : ∀ z ∈ M, z ∈ u ↔ ∃ y ∈ M, y ∈ f ∧ z ∈ y) :
    u = ZFSet.sUnion f := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sUnion]
  constructor
  · intro hz
    obtain ⟨y, _, hy, hit⟩ := (read z (tr u hu z hz)).mp hz
    exact ⟨y, hy, hit⟩
  · rintro ⟨y, hy, hit⟩
    have admitted := tr f hf y hy
    exact (read z (tr y admitted z hit)).mpr ⟨y, admitted, hy, hit⟩

theorem power_witness_of_approximation_collection {M : Domain}
    (tr : TransitiveDomain M) (unions : UnionsInside M) (x : ZFSet.{0})
    (S : Nat → ZFSet.{0}) (family : ZFSet.range S ∈ M)
    (sound : ∀ n z, z ∈ S n → z ⊆ x)
    (cover : ∀ z ∈ M, z ⊆ x → ∃ n, z ∈ S n) :
    ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x := by
  have inside (n : Nat) : S n ∈ M :=
    tr _ family _ (ZFSet.mem_range.mpr ⟨n, rfl⟩)
  obtain ⟨u, hu, reading⟩ := unions (ZFSet.range S) family
  have e := (internal_union_eq_sUnion tr family hu reading).trans
    (relative_power_eq_sUnion_of_cover tr x S inside sound cover).symm
  exact ⟨u, hu, (power_witness_eq_relative tr hu).mpr e⟩

/-!
### 16.135  Exercise. Missing a subset and missing a collection

**Problem.** Suppose a transitive domain with internal
unions admits an approximation sequence member by
member. Assume the coverage of Section 16.132 at a
fixed input x, but assume x has no internal power
witness. Show that the range of the sequence is
absent from the domain. Show also that for any
admitted approximation u all of whose elements are
subsets of x, arbitrarily late members of the
sequence contain a subset missed by u.

**Difficulty.** ★★★★★

**Conceptual hint.** Distinguish the admission of each
member of a proposed family from admission of the
family as one object.

**Strategy.** Apply Section 16.134 to a hypothetical
admitted range. For the second part, test u as a
power witness, then apply coverage to a missed subset.

**Solution.** Admission of the range would permit an
internal union, and Section 16.134 would then provide
a witness, contrary to the hypothesis. For the
second assertion, if u contained every admitted
subset of x, its membership test would be the
internal subset test. Indeed, each member is a
subset, and containment is ordinary inclusion for
admitted candidates. There is consequently an
admitted subset absent from u. The coverage
assumption puts that same subset in some sequence
member beyond any selected index.
-/

theorem no_admitted_range_of_approximations_without_power {M : Domain}
    (tr : TransitiveDomain M) (unions : UnionsInside M) (x : ZFSet.{0})
    (S : Nat → ZFSet.{0})
    (sound : ∀ n z, z ∈ S n → z ⊆ x)
    (cover : ∀ z ∈ M, z ⊆ x → ∃ n, z ∈ S n)
    (noPower : ¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x) :
    ZFSet.range S ∉ M :=
  fun range_admitted => noPower
    (power_witness_of_approximation_collection tr unions x S range_admitted sound cover)

theorem arbitrarily_late_approximation_escapes {M : Domain} (tr : TransitiveDomain M)
    {x u : ZFSet.{0}} (hu : u ∈ M) (sound : ∀ z ∈ u, z ⊆ x)
    (S : Nat → ZFSet.{0})
    (cover : ∀ z ∈ M, z ⊆ x → ∀ N, ∃ n ≥ N, z ∈ S n)
    (noPower : ¬ ∃ w ∈ M, ∀ z ∈ M, z ∈ w ↔ containedIn M z x) :
    ∀ N, ∃ n ≥ N, ∃ z ∈ S n, z ∉ u := by
  have missed : ∃ z ∈ M, z ⊆ x ∧ z ∉ u := by
    by_contra noGap
    apply noPower
    refine ⟨u, hu, ?_⟩
    intro z hz
    rw [contained_iff tr hz]
    refine ⟨sound z, ?_⟩
    intro subset
    by_contra absent
    exact noGap ⟨z, hz, subset, absent⟩
  obtain ⟨z, hz, subset, absent⟩ := missed
  intro N
  obtain ⟨n, later, hit⟩ := cover z hz subset N
  exact ⟨n, later, z, hit, absent⟩

end MathBooks.Forcing
