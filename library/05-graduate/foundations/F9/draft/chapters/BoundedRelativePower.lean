import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P] [Encodable P]

/-!
### 16.128  A stored power name for a selected round

The combined roster includes a power name computed
from a list surrounding any selected outer round.
We need both the name's admission and the inclusion
of that round in its list.

**Lemma.** For each outer round r, there is a list J
whose range contains the round and is included in
the final roster. For every input in round r and
every label b, the power name computed from J with
that input and label belongs to the final roster.

**Proof.** Start with the output seeds of round r,
and then the ambient roster seeds of that list.
For each index j of round r, the first seed
insertion retains its entry through a left request.
A second left request retains the same entry in J.
In the first reflected subround over the output
seeds, the initial roster extension retains every
entry of J and builds the specified power name for
each such entry. The next outer round contains
that subround. The final roster therefore contains
the entries and their power names.
-/

theorem output_round_admits_earlier_power (p : P)
    (L : Nat → PresentedName P) (r : Nat) :
    ∃ J : Nat → NameTree P,
      outputRoundRange L r ⊆ Set.range J ∧
      Set.range J ⊆ Set.range (outputReflectedRoster L) ∧
      ∀ b t, t ∈ outputRoundRange L r →
        powerTree J b t ∈ Set.range (outputReflectedRoster L) := by
  let R := outputReflectedRound L r
  let seed := outputRosterSeeds R
  let requests := ambientRosterSeeds seed
  let J := fun j => (requests j).val
  have intoJ : outputRoundRange L r ⊆ Set.range J := by
    rintro u ⟨j, rfl⟩
    let a : OutputRosterRequest := .inl j
    let b : AmbientRosterRequest P := .inl (Encodable.encode a)
    exact ⟨Encodable.encode b, by
      simp only [J, requests, b, ambientRosterSeeds, Encodable.encodek,
        ambientRosterOutput, seed, a, outputRosterSeeds, outputRosterEntry, R]⟩
  have lift : Set.range (localRoster (initialRosterSeeds requests)) ⊆
      Set.range (outputReflectedRoster L) := by
    intro u hu
    have retained : u ∈ Set.range (reflectedRoster seed) :=
      (mem_reflected_roster seed).mpr ⟨1, hu⟩
    exact (mem_output_reflected_roster L).mpr ⟨r + 1, retained⟩
  obtain ⟨retain, _, _, _, powers, _, _, _⟩ := initial_roster_extension p requests
  exact ⟨J, intoJ, fun _ hu => lift (retain hu), fun b t ht => lift (powers b t (intoJ ht))⟩

/-!
### 16.129  A uniform round bound is sufficient

**Theorem.** Work in a filter with uniform truth for the
combined roster. Fix a name t from that roster. If all
admitted subsets of its value have names in a single
successor round, then the value of t has an internal
power witness.

**Proof.** The input name occurs in some round. Increase
the proposed bound to a round containing both the
input name and the earlier subset names. Use Section
16.128 there, with an accepted label from the filter.
Each admitted subset z has a representative in the
chosen round and hence an entry in J. The intersection
of its value z with the input value is z itself. The
coverage criterion of Section 16.105 therefore gives
exactly the internal subset test for this power name.
The roster admits the name, so its value is an
internal witness.
-/

theorem roster_power_witness_of_round_bound (p : P)
    (L : Nat → PresentedName P) {A : P → Prop} (ha : ForcingFilter A)
    (good : UniformTruth (Set.range (outputReflectedRoster L)) A)
    {t : NameTree P} (ht : t ∈ Set.range (outputReflectedRoster L)) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    (∃ k, ∀ z ∈ M, z ⊆ value A t → z ∈ valueDomain A (outputRoundRange L (k + 1))) →
    ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z (value A t) := by
  let M := valueDomain A (Set.range (outputReflectedRoster L))
  change (∃ k, ∀ z ∈ M, z ⊆ value A t →
    z ∈ valueDomain A (outputRoundRange L (k + 1))) → _
  rintro ⟨k, coverage⟩
  obtain ⟨j, hj⟩ := (mem_output_reflected_roster L).mp ht
  let r := max j (k + 1)
  have input : t ∈ outputRoundRange L r := output_round_mono L (le_max_left _ _) hj
  obtain ⟨J, keeps, sub, stores⟩ := output_round_admits_earlier_power p L r
  obtain ⟨b, hb⟩ := ha.1
  have closed := output_reflected_children p L
  refine ⟨_, ⟨powerTree J b t, stores b t input, rfl⟩, ?_⟩
  apply (earlier_power_criterion J sub ha good closed ht hb).mpr
  intro z hz contained
  obtain ⟨s, hs, same⟩ := coverage z hz contained
  obtain ⟨i, e⟩ := keeps (output_round_mono L (le_max_right _ _) hs)
  refine ⟨i, ?_⟩
  have entry := (congrArg (value A) e).trans same
  rw [entry]
  apply ZFSet.ext
  intro y
  rw [ZFSet.mem_inter]
  exact ⟨And.right, fun hy => ⟨ZFSet.subset_def.mp contained hy, hy⟩⟩

/-!
### 16.130  Exercise. Read failure one round at a time

**Problem.** In the setting of Section 16.129, prove
that a power witness exists if and only if a single
successor round covers all admitted subsets of the
input. Express failure using a new admitted subset
for each proposed bound.

**Difficulty.** ★★★★★

**Conceptual hint.** Use the children of a proposed
witness to obtain a bound, rather than trying to
enumerate all smaller subsets externally.

**Strategy.** Combine Sections 16.117 and 16.129.
Negate the bound one round at a time.

**Solution.** A witness has a name in some outer
round. Its children are retained in a suitable
successor round, and each admitted subset is
the value of one of those children. Conversely
Section 16.129 turns a uniform bound into a
witness. If a witness is absent and some round
has no missed admitted subset, that round is a
uniform bound, a contradiction. If every round
misses some admitted subset, applying this to
the bound of a proposed witness is a
contradiction. The missed subset is allowed to
depend on the round.
-/

theorem roster_power_at_iff_round_bound (p : P)
    (L : Nat → PresentedName P) {A : P → Prop} (ha : ForcingFilter A)
    (good : UniformTruth (Set.range (outputReflectedRoster L)) A)
    {t : NameTree P} (ht : t ∈ Set.range (outputReflectedRoster L)) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    (∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z (value A t)) ↔
    ∃ k, ∀ z ∈ M, z ⊆ value A t → z ∈ valueDomain A (outputRoundRange L (k + 1)) :=
  ⟨roster_power_witness_bounds_subsets p L A (value A t),
    roster_power_witness_of_round_bound p L ha good ht⟩

theorem roster_no_power_at_iff_round_gaps (p : P)
    (L : Nat → PresentedName P) {A : P → Prop} (ha : ForcingFilter A)
    (good : UniformTruth (Set.range (outputReflectedRoster L)) A)
    {t : NameTree P} (ht : t ∈ Set.range (outputReflectedRoster L)) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    (¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z (value A t)) ↔
    ∀ k, ∃ z ∈ M, z ⊆ value A t ∧ z ∉ valueDomain A (outputRoundRange L (k + 1)) := by
  let M := valueDomain A (Set.range (outputReflectedRoster L))
  change (¬ ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z (value A t)) ↔ _
  have equivalent :
      (∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z (value A t)) ↔
      ∃ k, ∀ z ∈ M, z ⊆ value A t → z ∈ valueDomain A (outputRoundRange L (k + 1)) :=
    roster_power_at_iff_round_bound p L ha good ht
  rw [equivalent]
  constructor
  · intro noBound k
    by_contra noGap
    apply noBound
    refine ⟨k, ?_⟩
    intro z hz sub
    by_contra missed
    exact noGap ⟨z, hz, sub, missed⟩
  · rintro gaps ⟨k, bound⟩
    obtain ⟨z, hz, sub, missed⟩ := gaps k
    exact missed (bound z hz sub)

/-!
### 16.131  A criterion for forcing the power sentence

**Theorem.** A condition forces the power sentence in
the combined roster precisely when, in every eligible
filter that accepts the condition, each admitted input
has a successor round covering its admitted subsets.
The round may depend on the filter and the input.

**Proof.** The uniform truth criterion translates
forcing at the condition into truth in the indicated
filters. The formula reading for Power says that
each admitted input must have a witness. Present
each input by one of its names and apply Section
16.130 in the relevant direction. These translations
introduce no common bound across all inputs or across
all filters.

The criterion identifies the remaining issue as a
uniform bound for the subsets of a specified input
inside a specified filter. Earlier rounds are already
available, and the name construction is ready if
such a bound can be proved.
-/

theorem forces_power_iff_roster_round_bounds (p : P)
    (L : Nat → PresentedName P) {v : Nat → NameTree P}
    (hv : OnDomain (Set.range (outputReflectedRoster L)) v) :
    let T := Set.range (outputReflectedRoster L)
    forcesFormula T powerF v p ↔
      ∀ A, RelativeGeneric A (AtomicTests T) → UniformTruth T A → A p →
        ∀ t ∈ T, ∃ k, ∀ z ∈ valueDomain A T, z ⊆ value A t →
          z ∈ valueDomain A (outputRoundRange L (k + 1)) := by
  let T := Set.range (outputReflectedRoster L)
  have supply : UniformSupply T :=
    uniform_supply (outputReflectedRoster L) 0 (output_reflected_children p L)
  change forcesFormula T powerF v p ↔ _
  rw [uniform_semantics supply hv powerF p]
  constructor
  · intro trueAt A gen good hp t ht
    have powers := (power_read (valueDomain A T) (value A ∘ v)).mp (trueAt A gen good hp)
    exact (roster_power_at_iff_round_bound p L gen.1 good ht).mp
      (powers (value A t) ⟨t, ht, rfl⟩)
  · intro bounds A gen good hp
    apply (power_read (valueDomain A T) (value A ∘ v)).mpr
    rintro _ ⟨t, ht, rfl⟩
    exact (roster_power_at_iff_round_bound p L gen.1 good ht).mpr (bounds A gen good hp t ht)

end MathBooks.Forcing
