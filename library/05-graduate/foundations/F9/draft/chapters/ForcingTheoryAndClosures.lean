import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.184  An absent pair name for an admitted pair of values

The power tree in Section 16.181 has one slot for each
position of the enumeration. Pairing offers a smaller
test. Its root always has two Boolean slots, even if
the two children happen to coincide. Choosing a guard
different from the roster guard therefore rules out
this literal tree as well.

**Lemma.** Let b be the guard of the coded roster. If
p differs from b, the pair tree at p is absent,
regardless of its two children.

**Proof.** Inspect the Boolean slot false. Its guard
in the pair tree is p. If the tree belonged to the
roster, every root guard would be b by Section 16.181.
Thus p would equal b, contrary to the hypothesis.

**Corollary.** For the Nat roster guarded at zero,
literal pair closure fails. Apply the constructor at
one to the name at position zero twice. The pair is
among those covered by the closure requirement even
though the two inputs are equal.
-/

theorem coded_membership_missing_pair_guard {Q : Type}
    (E : Nat → ZFSet.{0}) {b p : Q} (different : p ≠ b)
    (s t : NameTree Q) :
    pairTree p s t ∉ Set.range (codedMembershipName E b) := by
  intro present
  let root : slots (pairTree p s t) := false
  have guard : labelAt (pairTree p s t) root = b :=
    coded_membership_root_guard E b present root
  exact different guard

theorem coded_nat_roster_not_pair_closed (E : Nat → ZFSet.{0}) :
    ¬ PairClosed (Set.range (codedMembershipName E (0 : Nat))) := by
  intro closed
  let t := codedMembershipName E (0 : Nat) 0
  have admitted : t ∈ Set.range (codedMembershipName E (0 : Nat)) := ⟨0, rfl⟩
  exact coded_membership_missing_pair_guard E (Nat.succ_ne_zero 0) t t
    (closed 1 t admitted t admitted)

/-!
### 16.185  Exercise. A roster that forces every sentence of the displayed theory

**Problem.** Exhibit a coded Nat roster with a countable
transitive value domain that forces the fixed sentences
and both schemes at every condition, yet fails both
literal pair closure and literal power closure.
Use the ambient reading proved in this book as the
starting point.

**Difficulty.** ★★★★★

**Conceptual hint.** Use the collapse to secure a
transitive domain before coding its membership by names.

**Strategy.** Pass from the countable reading in Section
16.175 to the roster in Section 16.180. Test the two
literal closures at condition one.

**Solution.** Section 16.175 gives a countable transitive
realization of the displayed theory by first reflecting
witnesses and then collapsing membership. Apply Section
16.180 to obtain a roster with guard zero, the same
value domain and forcing of the theory at all
conditions. The absence of the required power tree
follows from Section 16.181. The two Boolean slots
in the pair name give its failure of admission by
Section 16.184.

The exercise shows that these two literal closure
conditions, used to prove forcing in another argument,
can fail together for this explicit kind of model.
The argument starts from a fixed ambient realization
and provides no construction from a general syntactic
consistency premise.
-/

theorem fixed_theory_forced_without_pair_or_power_closure :
    ∃ (M : Domain) (E : Nat → ZFSet.{0}),
      M.Countable ∧ TransitiveDomain M ∧
      valueDomain (fun _ : Nat => True) (Set.range (codedMembershipName E 0)) = M ∧
      (∀ p : Nat, ForcesTheory (Set.range (codedMembershipName E 0)) p
        (FixedPart ∪ SchemaPart)) ∧
      ¬ PairClosed (Set.range (codedMembershipName E (0 : Nat))) ∧
      ¬ PowerClosed (codedMembershipName E (0 : Nat)) := by
  obtain ⟨M, small, tr, model⟩ := countable_transitive_fixed_theory_reading
  obtain ⟨E, _, _, domainEq, all⟩ := exists_coded_nat_forces_theory M tr small model
  exact ⟨M, E, small, tr, domainEq, all, coded_nat_roster_not_pair_closed E,
    coded_nat_roster_not_power_closed E⟩

/-!
### 16.186  A consistency hypothesis needs a specific proof system

Section 16.27 assumes a passage from derivability to a
specified kind of set-theoretic reading. Soundness gives
the implication in Section 16.3 from the existence of
a reading to consistency. To see the difficulty in the
reverse direction, use a sentence demanding a set that
belongs to itself.

**Definition.** The self-membership sentence binds
register zero in the formula asserting membership of
register zero in itself. The assumption rules derive
exactly the sentences supplied as assumptions.

**Lemma.** The assumption rules are sound. The
self-membership sentence is false at every assignment
over every domain of the book's ambient sets.

**Proof.** Any assignment satisfying the assumptions
satisfies a member of the assumption set. For the
second assertion, expand the existential. A witness x
would make the updated register zero equal to x.
The body would therefore assert that x belongs to x.
Well-foundedness of ambient membership rules this out.
-/

def selfMembershipSentence : Formula := .someAt 0 (.member 0 0)

def assumptionRules : ProofSystem := fun Γ f => f ∈ Γ

theorem assumption_rules_sound : SoundRules assumptionRules := by
  intro Γ f premise M a _ truths
  exact truths f premise

theorem self_membership_sentence_false (M : Domain) (a : Nat → ZFSet.{0}) :
    ¬ evaluateFormula M selfMembershipSentence a := by
  intro holds
  obtain ⟨x, _, body⟩ := holds
  change assign a 0 x 0 ∈ assign a 0 x 0 at body
  rw [assigned] at body
  exact ZFSet.mem_irrefl x body

/-!
### 16.187  Exercise. Consistency without an ambient reading

**Problem.** For the assumption rules, put only the
self-membership sentence into the theory. Show that
the theory is consistent in the sense of Section 16.3
and that it has no reading in the sense of Section 16.1.
Also show that the rules derive the stipulated
sentence itself.

**Difficulty.** ★★★★

**Conceptual hint.** Rules can be sound even when they
derive very few consequences of a theory.

**Strategy.** A derivation of the contradiction would
identify a negation with an existential. For a putative
reading, use a constant assignment from its nonempty
domain.

**Solution.** The self-membership sentence belongs to
its singleton theory and hence is derivable. The
contradiction is a negated equality. Since the outer
constructors of the two formulas are different, that
formula is absent and consistency follows. If a
reading existed, choose any x in its nonempty domain
and assign x to every register. The assignment ranges
in the domain. Realization would make the
self-membership sentence true, contradicting Section
16.186. Therefore soundness alone cannot supply
the source-from-consistency premise of Section 16.27.
The example makes a claim about these assumption rules
and the displayed semantics.
-/

theorem assumption_consistent_without_reading :
    let Γ : Set Formula := {selfMembershipSentence}
    SoundRules assumptionRules ∧ assumptionRules Γ selfMembershipSentence ∧
      ConsistentFor assumptionRules Γ ∧ ¬ HasReading Γ := by
  refine ⟨assumption_rules_sound, rfl, ?_, ?_⟩
  · intro derivation
    have equality : crashF = selfMembershipSentence := derivation
    cases equality
  · rintro ⟨M, model⟩
    obtain ⟨x, inside⟩ := model.1
    let a : Nat → ZFSet.{0} := fun _ => x
    have adm : ParametersIn M a := fun _ => inside
    exact self_membership_sentence_false M a
      (model.2 a adm selfMembershipSentence rfl)

end MathBooks.Forcing
