import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P]

/-!
### 16.63  Reading quantifiers with a sign

Section 16.62 showed that a quantified cut can change
when the domain grows. The example uses an existential
test to find a new witness. A negation reverses the
direction in which this evidence can be transported.

To record this distinction, start with a sign. Pass
it unchanged to both parts of a conjunction and reverse
it under a negation. Permit an existential quantifier
only when the current sign is positive. Both types of
atomic formulas are allowed at either sign. Separately,
a quantifier-free formula has neither an existential
quantifier nor one inside a subformula.

**Lemma.** A quantifier-free formula is permitted at
both signs. Induct on the formula. Atoms need no check;
conjunction uses the hypotheses on its two parts.
For negation use the induction hypothesis with the
reversed sign. No existential case meets the hypothesis. □
-/

def DomainSign : Bool → Formula → Prop
  | _, .member _ _ | _, .equal _ _ => True
  | b, .both f g => DomainSign b f ∧ DomainSign b g
  | b, .neg f => DomainSign (!b) f
  | b, .someAt _ f => b = true ∧ DomainSign b f

def WithoutQuantifiers : Formula → Prop
  | .member _ _ | .equal _ _ => True
  | .both f g => WithoutQuantifiers f ∧ WithoutQuantifiers g
  | .neg f => WithoutQuantifiers f
  | .someAt _ _ => False

theorem domain_sign_of_without_quantifiers {f : Formula}
    (free : WithoutQuantifiers f) (b : Bool) : DomainSign b f := by
  induction f generalizing b with
  | member => exact True.intro
  | equal => exact True.intro
  | both f g ihf ihg => exact ⟨ihf free.1 b, ihg free.2 b⟩
  | neg f ih => exact ih free (!b)
  | someAt i f ih => exact False.elim free

/-!
### 16.64  Forcing along domain inclusion

**Theorem.** Fix an assignment of names and a condition
in the preorder, and enlarge the domain from T to U.
For a formula permitted at positive sign, a forcing
proof over T transfers to U. For a formula permitted
at negative sign, a forcing proof over U transfers to T.

**Proof.** Prove the two directions simultaneously by
induction on the formula, allowing every assignment
and every condition in the induction hypotheses.
The atomic tests ignore the domain, and both arguments
of a conjunction transfer in the indicated direction.
For a negation, hold a stronger condition fixed. If a
counterexample to the negation exists in the destination
domain, transfer the inner formula in the opposite
direction to contradict the original negation.
For a positively signed existential, take any stronger
condition and keep its refinement and witness. Membership
of the witness transfers by inclusion. Apply the positive
induction hypothesis to the assignment after inserting
that witness. An existential at negative sign is excluded
by the sign test. □
-/

theorem forcing_domain_sign {T U : Set (NameTree P)} (sub : T ⊆ U)
    (f : Formula) :
    (DomainSign true f → ∀ v p, forcesFormula T f v p → forcesFormula U f v p) ∧
    (DomainSign false f → ∀ v p, forcesFormula U f v p → forcesFormula T f v p) := by
  induction f with
  | member => exact ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
  | equal => exact ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
  | both f g ihf ihg =>
    exact ⟨fun sign v p h => ⟨ihf.1 sign.1 v p h.1, ihg.1 sign.2 v p h.2⟩,
      fun sign v p h => ⟨ihf.2 sign.1 v p h.1, ihg.2 sign.2 v p h.2⟩⟩
  | neg f ih =>
    constructor
    · intro sign v p h q qp counter
      exact h q qp (ih.2 sign v q counter)
    · intro sign v p h q qp counter
      exact h q qp (ih.1 sign v q counter)
  | someAt i f ih =>
    constructor
    · intro sign v p dense q qp
      obtain ⟨r, ⟨t, ht, witness⟩, rq⟩ := dense q qp
      exact ⟨r, ⟨t, sub ht, ih.1 sign.2 (assign v i t) r witness⟩, rq⟩
    · intro sign
      have impossible : false = true := sign.1
      cases impossible

/-!
### 16.65  Quantifier-free cuts agree as trees

The preceding result requires domain inclusion because
it transports a witness from one domain to the other.
For a quantifier-free formula the two domains can even
be unrelated.

**Lemma.** Quantifier-free forcing is the same over any
two domains. Enlarge each domain to their union. The
positive and negative directions of Section 16.64 give
equivalence with forcing over the union, using the two
signs from Section 16.63.

**Theorem.** A cut with a quantifier-free test is the same
name tree over any two domains, for the same tree,
register and parameter assignment.

**Proof.** Write the cut using a table indexed by a slot
of the input and a condition. With the slot child written
into the test register, the preceding lemma identifies
the truth of the table entry in both domains. Propositional
and function extensionality identify the tables. Apply
the cut construction to those equal tables. This compares
the name trees before any evaluation. □
-/

theorem forces_without_quantifiers (T U : Set (NameTree P)) {f : Formula}
    (free : WithoutQuantifiers f) (v : Nat → NameTree P) (p : P) :
    forcesFormula T f v p ↔ forcesFormula U f v p := by
  have t := forcing_domain_sign (Set.subset_union_left : T ⊆ T ∪ U) f
  have u := forcing_domain_sign (Set.subset_union_right : U ⊆ T ∪ U) f
  have pos := domain_sign_of_without_quantifiers free true
  have neg := domain_sign_of_without_quantifiers free false
  exact ⟨fun h => u.2 neg v p (t.1 pos v p h),
    fun h => t.2 neg v p (u.1 pos v p h)⟩

theorem cut_without_quantifiers (T U : Set (NameTree P)) (t : NameTree P)
    (i : Nat) {f : Formula} (free : WithoutQuantifiers f) (v : Nat → NameTree P) :
    cutTree T t i f v = cutTree U t i f v := by
  have table :
      (fun j : slots t => fun q : P => forcesFormula T f (assign v i (childAt t j)) q) =
      (fun j : slots t => fun q : P => forcesFormula U f (assign v i (childAt t j)) q) := by
    funext j q
    exact propext (forces_without_quantifiers T U free _ q)
  exact congrArg (cutFromTable t) table

/-!
### 16.66  Directional inclusion of evaluated cuts

Equality of the tables in Section 16.65 implies
equality of trees. For an implication between tests,
there is an inclusion at the level of values.

**Proposition.** Keep the input tree, register,
assignment and acceptance predicate fixed. When the
domain grows, the value of a positively signed cut can
only grow, and the value of a negatively signed cut
can only shrink.

**Proof.** Transfer a membership witness by retaining
its input slot and condition. The guard and the
evaluation of the child are unchanged. Only eligibility
for the test needs a proof. Use the corresponding
direction of Section 16.64 at the condition carried by
the slot, with the same child written into the test
register. This gives membership in the destination
value. □
-/

theorem cut_value_subset_of_tables {A : P → Prop} {T U : Set (NameTree P)}
    (t : NameTree P) (i : Nat) (f : Formula) (v : Nat → NameTree P)
    (transfer : ∀ (j : slots t) (q : P),
      forcesFormula T f (assign v i (childAt t j)) q →
      forcesFormula U f (assign v i (childAt t j)) q) :
    value A (cutTree T t i f v) ⊆ value A (cutTree U t i f v) := by
  rw [ZFSet.subset_def]
  intro z hz
  obtain ⟨d, active, same⟩ := (value_mem A (cutTree T t i f v) z).mp hz
  change CutSlot T t i f v at d
  let e : CutSlot U t i f v :=
    ⟨d.1, ⟨d.2.val, d.2.property.1, transfer d.1 d.2.val d.2.property.2⟩⟩
  exact (value_mem A (cutTree U t i f v) z).mpr ⟨e, active, same⟩

theorem cut_value_domain_sign {A : P → Prop} {T U : Set (NameTree P)}
    (sub : T ⊆ U) (t : NameTree P) (i : Nat) (f : Formula) (v : Nat → NameTree P) :
    (DomainSign true f → value A (cutTree T t i f v) ⊆ value A (cutTree U t i f v)) ∧
    (DomainSign false f → value A (cutTree U t i f v) ⊆ value A (cutTree T t i f v)) := by
  have move := forcing_domain_sign sub f
  exact ⟨fun sign => cut_value_subset_of_tables t i f v
    (fun j q => move.1 sign (assign v i (childAt t j)) q),
    fun sign => cut_value_subset_of_tables t i f v
    (fun j q => move.2 sign (assign v i (childAt t j)) q)⟩

/-!
### 16.67  Exercise. An atomic output test still needs a witness domain

**Problem.** Take an accepted guard p. Let t be the
one-slot name with label p and child a leaf, and let y
have the same guard and child t. Start with the domain
containing the leaf and t, and enlarge it by adding y.
Use t as input and as every parameter. With the atomic
test “the name in register 2 is a member of the witness
in register 1,” compute the two output values. Compare
the cut trees for the same test and parameters.

**Difficulty.** ★★★★★

**Conceptual hint.** The atomic test ignores the
domain once its two names are supplied. Forming an
output slot first asks whether a witness can be supplied.

**Strategy.** Check membership in the leaf and in the
one-slot tree at every condition below p. For the larger
domain prove that any selected output must be y.

**Solution.** The old assignment remains admitted, and
the atomic test is quantifier-free, so the two cut trees
agree by Section 16.65. For an output witness, the leaf
cannot contain t. If t contained itself at a stronger
condition, the one-slot test would force t equal to
the leaf. The active slot rules this out by the equality
test of Section 8.13. Thus no output slot is available
over the smaller domain.

Over the larger domain y contains t by the one-slot
test and reflexivity, so the guard p supplies an output
slot. Any selected witness at any eligible slot is
in the larger domain and satisfies the test there.
Its condition is below p, so the two old candidates
are impossible. The selected name is therefore y.
Since p is accepted, the output value is exactly the
singleton of the value of y. □
-/

theorem output_can_change_for_atomic_test {A : P → Prop} (p : P) (hp : A p) :
    let t := gate p (leaf P)
    let y := gate p t
    let T : Set (NameTree P) := {leaf P, t}
    let U : Set (NameTree P) := insert y T
    let v : Nat → NameTree P := fun _ => t
    let f : Formula := .member 2 1
    T ⊆ U ∧ OnDomain T v ∧
    cutTree T t 0 f v = cutTree U t 0 f v ∧
    value A (outputTree T t f v) = ∅ ∧
    value A (outputTree U t f v) = {value A y} := by
  let t := gate p (leaf P)
  let y := gate p t
  let T : Set (NameTree P) := {leaf P, t}
  let U : Set (NameTree P) := insert y T
  let v : Nat → NameTree P := fun _ => t
  let f : Formula := .member 2 1
  have excludes (q : P) (qp : q ≤ p) {s : NameTree P} (hs : s ∈ T) :
      ¬ ForcedMem q t s := by
    rcases (show s = leaf P ∨ s = t from hs) with rfl | rfl
    · exact empty_target q t
    · intro h
      have eq := (gate_mem_iff q p t (leaf P) qp).mp h
      exact (forced_empty_iff q t).mp eq () ⟨q, le_rfl, qp⟩
  have onlyNew (d : OutputSlot U t f v) : pickOutput d = y := by
    obtain ⟨present, test⟩ := picked d
    change ForcedMem d.2.val t (pickOutput d) at test
    rcases (show pickOutput d = y ∨ pickOutput d ∈ T from present) with same | old
    · exact same
    · exact False.elim (excludes d.2.val d.2.property.1 old test)
  refine ⟨fun _ h => Or.inr h, fun _ => Or.inr rfl,
    cut_without_quantifiers T U t 0 (f := f) True.intro v, ?_, ?_⟩
  · apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨d, _, _⟩ := (value_mem A (outputTree T t f v) z).mp hz
      change OutputSlot T t f v at d
      obtain ⟨present, test⟩ := picked d
      change ForcedMem d.2.val t (pickOutput d) at test
      exact False.elim (excludes d.2.val d.2.property.1 present test)
    · intro hz
      exact False.elim (ZFSet.notMem_empty z hz)
  · apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨d, _, eq⟩ := (value_mem A (outputTree U t f v) z).mp hz
      change OutputSlot U t f v at d
      change value A (pickOutput d) = z at eq
      rw [onlyNew d] at eq
      exact ZFSet.mem_singleton.mpr eq.symm
    · intro hz
      have test : ForcedMem p t y := (gate_mem_iff p p t t le_rfl).mpr (forced_refl t p)
      let d : OutputSlot U t f v := ⟨(), ⟨p, le_rfl, y, Or.inl rfl, test⟩⟩
      exact (value_mem A (outputTree U t f v) z).mpr
        ⟨d, hp, (congrArg (value A) (onlyNew d)).trans (ZFSet.mem_singleton.mp hz).symm⟩

end MathBooks.Forcing
