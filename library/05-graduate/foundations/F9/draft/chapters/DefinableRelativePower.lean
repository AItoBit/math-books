import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.136  Replacement collects a uniformly defined sequence

Let w be an admitted set whose members are precisely
the finite ordinals. Suppose each value S n of an
external sequence is admitted, and a single internal
formula with admitted parameters relates the finite
ordinal n to exactly S n among admitted objects.

**Theorem.** Under the replacement scheme, the range
of S is admitted as one set.

**Proof.** Each member of w is a finite ordinal. Under
the formula's reading two outputs for that ordinal
must both equal S n, so the relation is single-valued
on w. Replacement gives an admitted image set. For a
member of this image, choose its input in w and use
the formula's reading to identify its value as S n.
Conversely for any n, the corresponding input belongs
to w, the output S n belongs to the domain, and the
formula relates that input to the output. Thus the
image and sequence range have the same elements.
-/

theorem replacement_collects_ordinal_sequence {M : Domain} (replace : ReplacementScheme M)
    {w : ZFSet.{0}} (hw : w ∈ M) (read : ∀ z, z ∈ w ↔ z ∈ finitePart)
    (S : Nat → ZFSet.{0}) (inside : ∀ n, S n ∈ M) (f : Formula)
    (a : Nat → ZFSet.{0}) (parameters : ParametersIn M a)
    (interprets : ∀ n y, y ∈ M → (Relates M f a (finiteOrd n) y ↔ y = S n)) :
    ZFSet.range S ∈ M := by
  have single : SingleOn M f a w := by
    intro z hz y hy v hv py pv
    obtain ⟨n, rfl⟩ := (read z).mp hz
    exact ((interprets n y hy).mp py).trans ((interprets n v hv).mp pv).symm
  obtain ⟨u, hu, image⟩ := replace f a parameters w hw single
  have e : u = ZFSet.range S := by
    apply ZFSet.ext
    intro y
    rw [image y, ZFSet.mem_range]
    constructor
    · rintro ⟨hy, z, hz, relates⟩
      obtain ⟨n, rfl⟩ := (read z).mp hz
      exact ⟨n, ((interprets n y hy).mp relates).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨inside n, finiteOrd n, (read _).mpr ⟨n, rfl⟩,
        (interprets n (S n) (inside n)).mpr rfl⟩
  exact e ▸ hu

/-!
### 16.137  A uniform internal definition supplies a power witness

**Corollary.** Assume a transitive domain has internal
unions and the replacement scheme. A sequence of
admitted approximations that is uniformly defined in
the sense of Section 16.136 and covers all admitted
subsets of an input has an admitted union. This union
is an internal power witness for the input.

**Proof.** Replacement at the ordinal index set gives
the admitted collection of approximations. The
subsets-only condition and the coverage condition
are precisely those of Section 16.134. Apply that
theorem. The approximation sequence need only cover
each subset at some index, and need not be increasing.
-/

theorem power_witness_of_definable_ordinal_cover {M : Domain} (tr : TransitiveDomain M)
    (unions : UnionsInside M) (replace : ReplacementScheme M)
    {w : ZFSet.{0}} (hw : w ∈ M) (read : ∀ z, z ∈ w ↔ z ∈ finitePart)
    (x : ZFSet.{0}) (S : Nat → ZFSet.{0}) (inside : ∀ n, S n ∈ M)
    (f : Formula) (a : Nat → ZFSet.{0}) (parameters : ParametersIn M a)
    (interprets : ∀ n y, y ∈ M → (Relates M f a (finiteOrd n) y ↔ y = S n))
    (sound : ∀ n z, z ∈ S n → z ⊆ x)
    (cover : ∀ z ∈ M, z ⊆ x → ∃ n, z ∈ S n) :
    ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x := by
  have family := replacement_collects_ordinal_sequence replace hw read S inside f a parameters interprets
  exact power_witness_of_approximation_collection tr unions x S family sound cover

/-!
### 16.138  Exercise. Read the constant approximation

**Problem.** Suppose a transitive domain with Union
and Replacement contains the set of all finite
ordinals. Show that an internal power witness at x
exists exactly when a uniformly defined covering
sequence of admitted subsets-only approximations
exists. For the forward direction use a constant
sequence and give its defining formula.

**Difficulty.** ★★★★

**Conceptual hint.** The formula may ignore the input
register. A third register can carry a parameter.

**Strategy.** Keep the witness u in register 2 and
test equality of register 1 with register 2. Use the
witness's membership test for the soundness and
coverage of the constant sequence.

**Solution.** The equality atom reads as equality of
the output y with u, since assigning the input to
register 0 and the output to register 1 leaves
register 2 intact. This uniformly defines the
constant sequence with value u using admitted
parameters. If z belongs to u, transitivity
admits z and the defining membership test makes
it an ordinary subset of x. Conversely, an
admitted subset belongs to u, so any index covers
it. In the reverse direction apply Section
16.137. The constant construction uses the very
witness whose existence we assumed. It does not
give an independent formula for the round-based
approximations in Section 16.132.
-/

theorem constant_ordinal_sequence_formula (M : Domain) (u y : ZFSet.{0}) (n : Nat) :
    Relates M (.equal 1 2) (fun _ => u) (finiteOrd n) y ↔ y = u := by
  simp [Relates, evaluateFormula, assign]

theorem internal_power_iff_definable_ordinal_cover {M : Domain} (tr : TransitiveDomain M)
    (unions : UnionsInside M) (replace : ReplacementScheme M)
    {w : ZFSet.{0}} (hw : w ∈ M) (read : ∀ z, z ∈ w ↔ z ∈ finitePart)
    (x : ZFSet.{0}) :
    (∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x) ↔
    ∃ (S : Nat → ZFSet.{0}) (f : Formula) (a : Nat → ZFSet.{0}),
      (∀ n, S n ∈ M) ∧ ParametersIn M a ∧
      (∀ n y, y ∈ M → (Relates M f a (finiteOrd n) y ↔ y = S n)) ∧
      (∀ n z, z ∈ S n → z ⊆ x) ∧
      ∀ z ∈ M, z ⊆ x → ∃ n, z ∈ S n := by
  constructor
  · rintro ⟨u, hu, witness⟩
    refine ⟨fun _ => u, .equal 1 2, fun _ => u, fun _ => hu, fun _ => hu,
      fun n y _ => constant_ordinal_sequence_formula M u y n, ?_, ?_⟩
    · intro _ z hz
      have inside := tr u hu z hz
      exact (contained_iff tr inside).mp ((witness z inside).mp hz)
    · intro z hz sub
      exact ⟨0, (witness z hz).mpr ((contained_iff tr hz).mpr sub)⟩
  · rintro ⟨S, f, a, inside, parameters, interprets, sound, cover⟩
    exact power_witness_of_definable_ordinal_cover tr unions replace hw read x S inside
      f a parameters interprets sound cover

/-!
### 16.139  Compare the definition criterion with the round criterion

**Theorem.** In a filter with uniform truth for the
combined roster, a fixed admitted input has a covering
successor round exactly when it has a uniformly defined
sequence of admitted approximations with the coverage
above.

**Proof.** The accepted indexed collector provides
the required index set inside the value domain.
Section 16.100 gives internal Union, and the ambient
output construction supplies Replacement by Section
16.85. The previous exercise therefore characterizes
the existence of the internal witness. Section 16.130
characterizes the same existence by a single round
bound. Composing the two equivalences gives the claim.

The two criteria isolate different obligations in a
direct proof. The first can be checked by controlling
where subset values appear. The second can be checked
by supplying one internal formula with admitted
parameters. Definability of a sequence in the
surrounding set theory alone does not meet the
second criterion.
-/

theorem roster_round_bound_iff_definable_cover {P : Type} [Preorder P] [Encodable P]
    (p : P) (L : Nat → PresentedName P) {A : P → Prop} (ha : ForcingFilter A)
    (good : UniformTruth (Set.range (outputReflectedRoster L)) A)
    {t : NameTree P} (ht : t ∈ Set.range (outputReflectedRoster L)) :
    let M := valueDomain A (Set.range (outputReflectedRoster L))
    (∃ k, ∀ z ∈ M, z ⊆ value A t → z ∈ valueDomain A (outputRoundRange L (k + 1))) ↔
    ∃ (S : Nat → ZFSet.{0}) (f : Formula) (a : Nat → ZFSet.{0}),
      (∀ n, S n ∈ M) ∧ ParametersIn M a ∧
      (∀ n y, y ∈ M → (Relates M f a (finiteOrd n) y ↔ y = S n)) ∧
      (∀ n z, z ∈ S n → z ⊆ value A t) ∧
      ∀ z ∈ M, z ⊆ value A t → ∃ n, z ∈ S n := by
  let T := Set.range (outputReflectedRoster L)
  let M := valueDomain A T
  have closed : ClosedNames T := output_reflected_children p L
  have tr : TransitiveDomain M := domain_transitive closed A
  obtain ⟨_, unions, collectors⟩ := output_reflected_local_names p L
  have unionLaw : UnionsInside M := domain_unions closed unions ha
  have replace : ReplacementScheme M :=
    replacement_of_ambient_outputs (output_reflected_subset L)
      (dense_reflection_of_direct (output_reflected_direct p L)) ha good
      closed (output_reflected_outputs L)
  obtain ⟨b, hb⟩ := ha.1
  let w := value A (indexedCollector b)
  have hw : w ∈ M := ⟨indexedCollector b, collectors b, rfl⟩
  have read (z : ZFSet.{0}) : z ∈ w ↔ z ∈ finitePart := by
    change z ∈ value A (indexedCollector b) ↔ z ∈ finitePart
    rw [indexedCollector_value hb, collectOrd_mem hb]
  have atInput :
      (∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z (value A t)) ↔
      ∃ k, ∀ z ∈ M, z ⊆ value A t → z ∈ valueDomain A (outputRoundRange L (k + 1)) :=
    roster_power_at_iff_round_bound p L ha good ht
  exact atInput.symm.trans (internal_power_iff_definable_ordinal_cover tr unionLaw replace hw read _)

end MathBooks.Forcing
