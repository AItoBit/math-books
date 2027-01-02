import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.156  Read the denial at every natural-number condition

The witness classification concerns an input. Power is
one sentence about all admitted inputs. Return to the
indexed ordinal collector to turn its obstruction into
the denial of the sentence.

**Theorem.** Take the natural numbers in their usual
order and accept every condition. For every seed list,
the original reflected roster fails the internal power
property. Every condition in this order forces the
denial of Power for every assignment into the roster.

**Proof.** The collector at label zero is admitted by
Section 16.100. Since zero is accepted, Section 16.149
excludes an internal power witness there. The universal
property would produce just such a witness when tested at
the collector.

Now fix a condition p and an assignment. The forcing
clause for denial asks us to rule out forcing Power
at every refinement q of p. If such a q forced Power,
q would be accepted in the filter of Section 16.150.
Uniform truth reads the forced assertion in the same
value domain. Section 10.43 then gives the internal
power property, which the collector has already refuted.
This works for all p because the single filter accepts
every q used in the test.
-/

theorem original_nat_roster_fails_power (L : Nat → PresentedName Nat) :
    ¬ PowersInside (valueDomain (fun _ : Nat => True) (Set.range (outputReflectedRoster L))) := by
  let A : Nat → Prop := fun _ => True
  let T := Set.range (outputReflectedRoster L)
  let t := indexedCollector (0 : Nat)
  have ht : t ∈ T := (output_reflected_local_names 0 L).2.2 0
  have inside : value A t ∈ valueDomain A T := ⟨t, ht, rfl⟩
  intro powers
  exact output_reflected_no_collector_power 0 L nat_all_conditions_generic
    (b := 0) trivial (powers _ inside)

theorem original_nat_roster_forces_denial_of_power
    (L : Nat → PresentedName Nat) (p : Nat) (v : Nat → NameTree Nat)
    (hv : OnDomain (Set.range (outputReflectedRoster L)) v) :
    forcesFormula (Set.range (outputReflectedRoster L)) (.neg powerF) v p := by
  let A : Nat → Prop := fun _ => True
  let T := Set.range (outputReflectedRoster L)
  have good : UniformTruth T A :=
    full_generic_uniform_truth nat_all_conditions_generic (output_reflected_children p L)
  change Refutes p (forcesFormula T powerF v)
  intro q _ yes
  have read := (good powerF v hv).mp ⟨q, trivial, yes⟩
  exact original_nat_roster_fails_power L ((power_read _ _).mp read)

/-!
### 16.157  Produce two readings of the same fragment

**Definition.** The base fragment is the union of the
fixed roster sentences of Section 16.102 and the two
schemes of Section 16.25. We compare this fragment with
Power added and with its denial added.

**Theorem.** The whole ambient domain realizes the
positive extension. The natural-number roster realizes
the negative extension and its value domain is transitive.

**Proof.** Every fixed roster sentence belongs to the
ambient fixed part, and the same two schemes appear on
both sides. The ambient fixed part also contains Power.
Thus each assumption of the positive extension can
be read in Section 16.32.

For the negative extension, keep the same natural-number
roster and the filter accepting every condition. At zero,
Section 16.102 forces each old assumption, while Section
16.156 forces the new denial. Uniform truth makes all
these assertions hold in the value domain. The roster has
an entry at zero and is closed under children, giving
nonemptiness and transitivity.
-/

def rosterBase : Set Formula := RosterFixedPart ∪ SchemaPart

theorem ambient_roster_with_power :
    Realizes Set.univ (insert powerF rosterBase) := by
  apply realized_smaller ambient_reading
  intro f hf
  rcases Set.mem_insert_iff.mp hf with rfl | old
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · change f ∈ RosterFixedPart ∪ SchemaPart at old
    rcases old with fixed | scheme
    · rcases fixed with core | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl core)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact Or.inr scheme

theorem nat_roster_with_denial_of_power (L : Nat → PresentedName Nat) :
    let M := valueDomain (fun _ : Nat => True) (Set.range (outputReflectedRoster L))
    TransitiveDomain M ∧ Realizes M (insert (.neg powerF) rosterBase) := by
  let A : Nat → Prop := fun _ => True
  let T := Set.range (outputReflectedRoster L)
  have closed := output_reflected_children 0 L
  have good : UniformTruth T A :=
    full_generic_uniform_truth nat_all_conditions_generic closed
  have ne : T.Nonempty := ⟨outputReflectedRoster L 0, 0, rfl⟩
  have joint : ForcesTheory T 0 (insert (.neg powerF) rosterBase) := by
    intro f hf v hv
    rcases Set.mem_insert_iff.mp hf with rfl | base
    · exact original_nat_roster_forces_denial_of_power L 0 v hv
    · exact output_reflected_forces_theory 0 L f base v hv
  exact ⟨domain_transitive closed A, realized_at ne joint good trivial⟩

/-!
### 16.158  Close the independence argument

**Theorem.** For any proof system sound for the readings
of Section 16.1, the base fragment of Section 16.157
derives neither Power nor its denial. Adding either
alternative yields a consistent theory for that system.

**Proof.** The ambient reading witnesses the positive
extension. For the negative extension choose the constant
sequence of leaf names as the starting roster and use the
natural-number reading of Section 16.157. By Section 16.20
the negative reading rules out entailment of Power. The
positive reading rules out entailment of the denial. A
derivation in a sound system would give one of the ruled-out
entailments. Apply Section 16.3 to each enlarged theory
with its own reading to prove the two consistency claims.

In particular this applies to the explicit reading
calculus of Section 16.8. The conclusion concerns the
stated fragment and its interpretation in the value
domains of this book.
-/

theorem roster_power_independence {R : ProofSystem} (sound : SoundRules R) :
    (¬ R rosterBase powerF) ∧ (¬ R rosterBase (.neg powerF)) ∧
    ConsistentFor R (insert powerF rosterBase) ∧
    ConsistentFor R (insert (.neg powerF) rosterBase) := by
  let L : Nat → PresentedName Nat :=
    fun _ => ⟨leaf Nat, leaf_countably_branching Nat⟩
  have yes : HasReading (insert powerF rosterBase) :=
    ⟨Set.univ, ambient_roster_with_power⟩
  have no : HasReading (insert (.neg powerF) rosterBase) :=
    ⟨_, (nat_roster_with_denial_of_power L).2⟩
  exact ⟨fun d => blocks_proof no (sound _ _ d),
    fun d => blocks_denial yes (sound _ _ d),
    model_consistent sound yes, model_consistent sound no⟩

/-!
### 16.159  Exercise. Deleting assumptions preserves this independence

**Problem.** Let Γ be any subtheory of the base fragment
of Section 16.157. Show that the reading calculus proves
neither Power nor its denial from Γ, and that both
enlargements by one of these alternatives are consistent.

**Difficulty.** ★★★★

**Conceptual hint.** Change the list of assumptions while
keeping each of the two domains used in Section 16.158.

**Strategy.** Check membership in each enlarged subtheory
by separating its added sentence from its old members.
Restrict the two earlier readings with those inclusions.

**Solution.** In the positive case the extra sentence is
still Power. Every other assumption belongs to the earlier
base fragment by the inclusion hypothesis. The ambient
reading therefore remains valid on the enlarged subtheory.
In the negative case repeat the membership test with the
denial and keep the natural-number reading. Apply soundness
to each proposed proof, using the opposite reading to
exclude its entailment. Each enlarged subtheory has its
own reading, proving consistency by Section 16.3.
-/

theorem roster_subtheory_power_independence {Γ : Set Formula} (sub : Γ ⊆ rosterBase) :
    (¬ ReadingProof Γ powerF) ∧ (¬ ReadingProof Γ (.neg powerF)) ∧
    ConsistentFor ReadingProof (insert powerF Γ) ∧
    ConsistentFor ReadingProof (insert (.neg powerF) Γ) := by
  have included (f : Formula) : insert f Γ ⊆ insert f rosterBase := by
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | old
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (sub old)
  let L : Nat → PresentedName Nat :=
    fun _ => ⟨leaf Nat, leaf_countably_branching Nat⟩
  have yes : HasReading (insert powerF Γ) :=
    ⟨Set.univ, realized_smaller ambient_roster_with_power (included powerF)⟩
  have no : HasReading (insert (.neg powerF) Γ) :=
    ⟨_, realized_smaller (nat_roster_with_denial_of_power L).2 (included (.neg powerF))⟩
  exact ⟨fun d => blocks_proof no (reading_sound _ _ d),
    fun d => blocks_denial yes (reading_sound _ _ d),
    model_consistent reading_sound yes, model_consistent reading_sound no⟩

end MathBooks.Forcing
