import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P]

/-!
### 16.72  Witness reflection for quantified cuts

The counterexample in Section 16.62 changes a
quantified cut by adding a witness. Equality of cuts
can therefore require more than retaining the
parameters. Fix nested domains T and U. Use forcing
over U for every test in the following two conditions.

**Definitions.** Direct reflection says that a
witness from U at a particular condition can be
replaced by one from T at that same condition, when
the other parameters come from T. Dense reflection
only requires that, if witnesses from U are available
densely below a condition, witnesses from T are also
available densely below it. The refinements in this
second assertion may differ.

**Lemma.** Direct reflection implies dense
reflection. Given a stronger condition, use the
density hypothesis to obtain a refinement and a
witness. Apply direct reflection at the refinement
and keep the same refinement. □
-/

def DirectWitnessReflection (T U : Set (NameTree P)) : Prop :=
  ∀ (i : Nat) (f : Formula) (v : Nat → NameTree P), OnDomain T v →
    ∀ q : P, (∃ x ∈ U, forcesFormula U f (assign v i x) q) →
      ∃ x ∈ T, forcesFormula U f (assign v i x) q

def DenseWitnessReflection (T U : Set (NameTree P)) : Prop :=
  ∀ (i : Nat) (f : Formula) (v : Nat → NameTree P), OnDomain T v →
    ∀ p : P, LocalDense p {q | ∃ x ∈ U, forcesFormula U f (assign v i x) q} →
      LocalDense p {q | ∃ x ∈ T, forcesFormula U f (assign v i x) q}

theorem dense_reflection_of_direct {T U : Set (NameTree P)}
    (reflects : DirectWitnessReflection T U) : DenseWitnessReflection T U := by
  intro i f v hv p dense q qp
  obtain ⟨r, witness, rq⟩ := dense q qp
  exact ⟨r, reflects i f v hv r witness, rq⟩

/-!
### 16.73  The exact reflection criterion

**Theorem.** For T contained in U, dense reflection
is equivalent to agreement of forcing on every
formula at every assignment from T and every
condition.

**Proof.** Assume dense reflection and induct on the
formula. Atoms agree by definition. Conjunction
uses both induction hypotheses, and negation uses
the equivalence at each stronger condition. For an
existential going from T to U, keep the same
refinements and witnesses and use their membership
in U. Going from U to T, use dense reflection.
In either case, assigning the chosen T-witness to
the bound register keeps the assignment in T, so
the induction hypothesis applies to the body.

Conversely, test the agreement hypothesis on the
existential formula. It changes dense availability
in U into dense availability in T with the body
tested over T. At each refinement, the witness is
in T, so agreement applied to the updated assignment
allows us to test the body over U instead. This is
the required dense reflection. □
-/

theorem dense_reflection_iff_forcing_agrees {T U : Set (NameTree P)} (sub : T ⊆ U) :
    DenseWitnessReflection T U ↔
      ∀ (f : Formula) (v : Nat → NameTree P), OnDomain T v →
        ∀ p : P, forcesFormula T f v p ↔ forcesFormula U f v p := by
  constructor
  · intro reflects f
    induction f with
    | member => intro v hv p; exact Iff.rfl
    | equal => intro v hv p; exact Iff.rfl
    | both f g ihf ihg =>
      intro v hv p
      exact and_congr (ihf v hv p) (ihg v hv p)
    | neg f ih =>
      intro v hv p
      rw [forcesFormula, forcesFormula, Refutes, Refutes]
      exact forall_congr' fun q =>
        imp_congr_right fun _ => not_congr (ih v hv q)
    | someAt i f ih =>
      intro v hv p
      rw [forcesFormula, forcesFormula]
      constructor
      · intro dense q qp
        obtain ⟨r, ⟨x, hx, test⟩, rq⟩ := dense q qp
        exact ⟨r, ⟨x, sub hx, (ih _ (assign_domain hv i hx) r).mp test⟩, rq⟩
      · intro dense q qp
        obtain ⟨r, ⟨x, hx, test⟩, rq⟩ := reflects i f v hv p dense q qp
        exact ⟨r, ⟨x, hx, (ih _ (assign_domain hv i hx) r).mpr test⟩, rq⟩
  · intro agrees i f v hv p dense q qp
    have old := (agrees (.someAt i f) v hv p).mpr dense
    obtain ⟨r, ⟨x, hx, test⟩, rq⟩ := old q qp
    exact ⟨r, ⟨x, hx, (agrees f _ (assign_domain hv i hx) r).mp test⟩, rq⟩

/-!
### 16.74  Compare the tables of quantified cuts

**Corollary.** Assume T is contained in U, T is closed
under children, and U densely reflects witnesses into T. For a cut of a T-input with
a T-assignment, the domain can be changed from T to
U without changing the tree.

**Proof.** For each slot of the input, its child
belongs to T. Thus putting that child in the test
register preserves admission of the parameters.
Section 16.73 gives equivalence of the two forcing
tests at every slot and condition. Propositional
and function extensionality identify the tables,
so their cuts are equal. □

The argument concerns the cut table and its original
children. It does not identify output trees, which
require a further selection of witnesses.

**Example.** Dense reflection fails in the one-slot
example from Section 16.62. Set the acceptance test
identically true. Reflection would identify the two
cut trees by the corollary, but the empty set belongs
to the value of exactly the bigger-domain cut. □
-/

theorem cut_eq_of_dense_reflection {T U : Set (NameTree P)}
    (sub : T ⊆ U) (reflects : DenseWitnessReflection T U) (closed : ClosedNames T)
    {t : NameTree P} (ht : t ∈ T) (i : Nat) (f : Formula)
    {v : Nat → NameTree P} (hv : OnDomain T v) :
    cutTree T t i f v = cutTree U t i f v := by
  have table :
      (fun j : slots t => fun q : P => forcesFormula T f (assign v i (childAt t j)) q) =
      (fun j : slots t => fun q : P => forcesFormula U f (assign v i (childAt t j)) q) := by
    funext j q
    exact propext ((dense_reflection_iff_forcing_agrees sub).mp reflects
      f _ (assign_domain hv i (closed t ht j)) q)
  exact congrArg (cutFromTable t) table

theorem reflection_fails_for_gated_domain (p : P) :
    let t := gate p (leaf P)
    let y := gate p t
    let T : Set (NameTree P) := {leaf P, t}
    let U : Set (NameTree P) := insert y T
    ¬ DenseWitnessReflection T U := by
  dsimp only
  intro reflects
  obtain ⟨sub, closed, _, hv, absent, present⟩ :=
    cut_changes_on_domain_extension (A := fun _ : P => True) p trivial
  have eq := cut_eq_of_dense_reflection sub reflects closed (Or.inr rfl) 0
    (.someAt 1 (.member 2 1)) hv
  rw [eq] at absent
  exact absent present

/-!
### 16.75  A fixed ambient domain for requests

Use the set of all countably branching presentations
as the fixed ambient domain. It contains the tree of
each presented name. Section 16.57 shows that a cut of
a presented input over this ambient domain again has
a presentation.

There are three kinds of requests at a round. A request
can retain a named input, take its cut with finite
parameters, or find a witness for an ambient test at a
specified condition. The last request chooses a
presented witness if one exists, and otherwise retains
the first name. Its specification follows directly
from the chosen witness property. The test domain
does not change with the round.
-/

def branchingAmbient (P : Type) : Set (NameTree P) :=
  {t | CountablyBranching t}

noncomputable def chooseReflectedName (fallback : PresentedName P)
    (i : Nat) (f : Formula) (v : Nat → NameTree P) (q : P) : PresentedName P := by
  classical
  exact if h : ∃ t : PresentedName P,
      forcesFormula (branchingAmbient P) f (assign v i t.val) q
    then Classical.choose h
    else fallback

theorem chosen_reflected_name_forces (fallback : PresentedName P)
    (i : Nat) (f : Formula) (v : Nat → NameTree P) (q : P)
    (h : ∃ t : PresentedName P, forcesFormula (branchingAmbient P) f (assign v i t.val) q) :
    forcesFormula (branchingAmbient P) f
      (assign v i (chooseReflectedName fallback i f v q).val) q := by
  unfold chooseReflectedName
  rw [dite_eq_left h]
  exact Classical.choose_spec h

abbrev AmbientRosterRequest (P : Type) :=
  Nat ⊕ ((Nat × Query Nat) ⊕ (P × Query Nat))

noncomputable def ambientRosterOutput [Countable P] (L : Nat → PresentedName P) :
    AmbientRosterRequest P → PresentedName P
  | .inl n => L n
  | .inr (.inl (n, q)) =>
    let t := L n
    let f := parseScript q.1
    let w := (fun j => (L j).val) ∘ pad 0 q.2.1
    ⟨cutTree (branchingAmbient P) t.val q.2.2 f w,
      cut_countably_branching t.property (branchingAmbient P) q.2.2 f w⟩
  | .inr (.inr (p, q)) =>
    let f := parseScript q.1
    let w := (fun j => (L j).val) ∘ pad 0 q.2.1
    chooseReflectedName (L 0) q.2.2 f w p

noncomputable def ambientRosterSeeds [Encodable P]
    (L : Nat → PresentedName P) (n : Nat) : PresentedName P :=
  match Encodable.decode n with
  | none => L 0
  | some r => ambientRosterOutput L r

/-!
### 16.76  Close each round after filling its requests

Decode the initial-roster requests into seeds for the
next round and enlarge these seeds by the construction
of Section 16.68. Every ambient request already occurs
in the seed list at its own code, so gets retained in the
enlargement. In particular every old input is retained
by the first tag. Encode a round and a place within that
round to obtain a single roster.

**Lemma.** The round ranges increase. The range of the
single roster consists precisely of the trees in at
least one round, and it is contained in the ambient
domain.

**Proof.** Retention supplies each successor inclusion;
compose inclusions for greater round indices. Decode
an address to obtain a round, using the first seed in
round zero at an invalid code. Conversely, encode an
address for the selected round and entry. Each such
entry carries its proof of countable branching. □
-/

theorem ambient_request_mem [Encodable P] (p : P)
    (L : Nat → PresentedName P) (r : AmbientRosterRequest P) :
    (ambientRosterOutput L r).val ∈ Set.range
      (fun j => (enlargePresentedRoster (ambientRosterSeeds L) j).val) :=
  (initial_roster_extension p (ambientRosterSeeds L)).1
    ⟨Encodable.encode r, by simp only [ambientRosterSeeds, Encodable.encodek]⟩

noncomputable def reflectedRounds [Encodable P] (L : Nat → PresentedName P) :
    Nat → Nat → PresentedName P
  | 0 => L
  | k + 1 => enlargePresentedRoster (ambientRosterSeeds (reflectedRounds L k))

noncomputable def reflectedRoundRange [Encodable P] (L : Nat → PresentedName P)
    (k : Nat) : Set (NameTree P) :=
  Set.range fun j => (reflectedRounds L k j).val

theorem reflected_round_mono [Encodable P] (p : P) (L : Nat → PresentedName P) :
    Monotone (reflectedRoundRange L) :=
  monotone_nat_of_le_succ fun k => by
    rintro _ ⟨i, rfl⟩
    exact ambient_request_mem p (reflectedRounds L k) (.inl i)

noncomputable def reflectedRoster [Encodable P] (L : Nat → PresentedName P)
    (n : Nat) : NameTree P :=
  match (Encodable.decode n : Option (Nat × Nat)) with
  | none => (L 0).val
  | some (k, j) => (reflectedRounds L k j).val

theorem mem_reflected_roster [Encodable P] (L : Nat → PresentedName P) {t : NameTree P} :
    t ∈ Set.range (reflectedRoster L) ↔ ∃ k, t ∈ reflectedRoundRange L k := by
  constructor
  · rintro ⟨n, rfl⟩
    cases e : (Encodable.decode n : Option (Nat × Nat)) with
    | none => exact ⟨0, 0, by simp only [reflectedRoster, e, reflectedRounds]⟩
    | some pair =>
      rcases pair with ⟨k, j⟩
      exact ⟨k, j, by simp only [reflectedRoster, e]⟩
  · rintro ⟨k, j, e⟩
    exact ⟨Encodable.encode (k, j),
      by simpa only [reflectedRoster, Encodable.encodek] using e⟩

theorem reflected_subset_ambient [Encodable P] (L : Nat → PresentedName P) :
    Set.range (reflectedRoster L) ⊆ branchingAmbient P := by
  intro t ht
  obtain ⟨k, i, rfl⟩ := (mem_reflected_roster L).mp ht
  exact (reflectedRounds L k i).property

/-!
### 16.77  Put the relevant parameters in one round

A request can encode a finite list of indices even
though an assignment is an infinite sequence. To use
this fact at the limit, first bring the finitely many
relevant parameter names together.

**Lemma.** Given a starting round and an assignment
into the final range, some round at least that late
has a padded indexed assignment that agrees on the
free registers of a specified formula.

**Proof.** Each entry below the width of the formula
appears in some round. Induct on the length of the
initial segment. Start with the requested starting
round for the empty segment. To add an entry, take
the larger of its round and the round for the
preceding segment and use the inclusions of Section
16.76. Pad the assignment outside the segment with
the first name in the common round. Represent the
padded assignment by a finite list of indices in
that round, using Section 16.26e. Agreement on the
free registers follows in two steps, first for the
padding and then for the list of indices. □
-/

theorem reflected_assignment_at [Encodable P] (p : P) (L : Nat → PresentedName P)
    (k : Nat) (f : Formula) (v : Nat → NameTree P)
    (hv : OnDomain (Set.range (reflectedRoster L)) v) :
    ∃ n, k ≤ n ∧ ∃ xs : List Nat,
      Agrees f v ((fun j => (reflectedRounds L n j).val) ∘ pad 0 xs) := by
  have bound (m : Nat) : ∃ n, k ≤ n ∧ ∀ j < m, v j ∈ reflectedRoundRange L n := by
    induction m with
    | zero => exact ⟨k, le_rfl, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    | succ m ih =>
      obtain ⟨n, kn, early⟩ := ih
      obtain ⟨l, last⟩ := (mem_reflected_roster L).mp (hv m)
      refine ⟨max n l, le_trans kn (le_max_left n l), fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with smaller | same
      · exact reflected_round_mono p L (le_max_left n l) (early j smaller)
      · subst j
        exact reflected_round_mono p L (le_max_right n l) last
  obtain ⟨n, kn, params⟩ := bound (width f)
  let V := fun j => (reflectedRounds L n j).val
  let w : Nat → NameTree P := fun j => if j < width f then v j else V 0
  have hw : OnDomain (Set.range V) w := by
    intro j
    by_cases h : j < width f
    · simpa only [w, ite_eq_left h, V, reflectedRoundRange] using params j h
    · exact ⟨0, by simp only [w, ite_eq_right h]⟩
  obtain ⟨xs, same⟩ := represent_assignment V 0 f hw
  refine ⟨n, kn, xs, fun j free => ?_⟩
  have eq : v j = w j := by simp only [w, ite_eq_left (free_lt free)]
  exact eq.trans (same j free)

/-!
### 16.78  Direct reflection at the final range

**Theorem.** The range of the roster of Section 16.76
reflects individual witnesses from the branching
ambient domain at the same condition.

**Proof.** Fix a proposed witness and bring the free
parameters into a common round by Section 16.77.
Request a witness at the given condition for the
script and its coded assignment in that round. The
original witness passes this coded test because the
assignments agree on free registers after inserting
the witness. Thus the request chooses a passing
presented name, which occurs in the next round.
Returning from the coded to the original assignment
preserves the test again. The selected name is in
the final range and serves at the given condition. □
-/

theorem reflected_roster_direct [Encodable P] (p : P) (L : Nat → PresentedName P) :
    DirectWitnessReflection (Set.range (reflectedRoster L)) (branchingAmbient P) := by
  intro i f v hv q h
  obtain ⟨t, ht, witness⟩ := h
  obtain ⟨n, _, xs, same⟩ := reflected_assignment_at p L 0 f v hv
  let R := reflectedRounds L n
  let w := (fun j => (R j).val) ∘ pad 0 xs
  let r : AmbientRosterRequest P := .inr (.inr (q, script f, xs, i))
  have witness' : ∃ x : PresentedName P,
      forcesFormula (branchingAmbient P) f (assign w i x.val) q :=
    ⟨⟨t, ht⟩, (forcing_agrees (branchingAmbient P) (agrees_write same i t) q).mp witness⟩
  let y := (ambientRosterOutput R r).val
  have present : y ∈ reflectedRoundRange L (n + 1) := ambient_request_mem p R r
  have verified : forcesFormula (branchingAmbient P) f (assign w i y) q := by
    change forcesFormula (branchingAmbient P) f
      (assign w i (chooseReflectedName (R 0) i (parseScript (script f)) w q).val) q
    rw [parse_script]
    exact chosen_reflected_name_forces (R 0) i f w q witness'
  exact ⟨y, (mem_reflected_roster L).mpr ⟨n + 1, present⟩,
    (forcing_agrees (branchingAmbient P) (agrees_write same i y) q).mpr verified⟩

/-!
### 16.79  Exercise. Local closure of the reflected roster

**Problem.** Prove that the reflected roster is closed
under children, guarded pairs and unions, and that it
contains all indexed ordinal collectors.

**Difficulty.** ★★★★

**Conceptual hint.** At each successor, the requested
seeds are enlarged by a locally closed roster.

**Strategy.** For a pair of earlier names, take the
larger of their two round indices before using a
local closure clause. For a collector, no earlier
input is needed.

**Solution.** Take a round containing the input and
retain it at the successor. This successor is locally
closed by Section 16.55a applied to the enlarged seed
list, so it contains the given child or union. For
pairing, first carry both names to the larger round
by the inclusions, and then retain both at the
successor and use its pairing clause. The indexed
collector belongs already to the first successor
round. Each output thus appears in the final list. □
-/

theorem reflected_roster_locally_closed [Encodable P] (p : P)
    (L : Nat → PresentedName P) :
    let T := Set.range (reflectedRoster L)
    ClosedNames T ∧ PairClosed T ∧
      (∀ t ∈ T, unionTree t ∈ T) ∧ (∀ b, indexedCollector b ∈ T) := by
  have next k := (localRoster_closed p
    (initialRosterSeeds (ambientRosterSeeds (reflectedRounds L k)))).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t h i
    obtain ⟨k, hk⟩ := (mem_reflected_roster L).mp h
    exact (mem_reflected_roster L).mpr
      ⟨k + 1, (next k).1 t (reflected_round_mono p L (Nat.le_succ k) hk) i⟩
  · intro b s hs t ht
    obtain ⟨k, hk⟩ := (mem_reflected_roster L).mp hs
    obtain ⟨m, hm⟩ := (mem_reflected_roster L).mp ht
    let n := max k m
    have es := reflected_round_mono p L (le_trans (le_max_left k m) (Nat.le_succ n)) hk
    have et := reflected_round_mono p L (le_trans (le_max_right k m) (Nat.le_succ n)) hm
    exact (mem_reflected_roster L).mpr ⟨n + 1, (next n).2.1 b s es t et⟩
  · intro t h
    obtain ⟨k, hk⟩ := (mem_reflected_roster L).mp h
    exact (mem_reflected_roster L).mpr
      ⟨k + 1, (next k).2.2.1 t (reflected_round_mono p L (Nat.le_succ k) hk)⟩
  · intro b
    exact (mem_reflected_roster L).mpr ⟨1, (next 0).2.2.2 b⟩

/-!
### 16.80  Closing the same roster under quantified cuts

**Theorem.** For an encodable preorder and a starting
condition, the reflected roster is closed under its
own cuts, for all formulas and all admitted parameter
assignments.

**Proof.** Find a round containing the input and move
the free parameters into this or a later round. In
that round request the cut over the fixed branching
ambient domain. Its script and finite assignment
describe an ambient cut with the same free
parameters, so Section 16.26b identifies this tree
with the desired ambient cut. By direct reflection
and child closure, Section 16.74 identifies that
ambient cut with the cut over the final roster
itself. The requested tree occurs in the successor
round and therefore lies in the final range. □

This gives the exact cut clause, including for
quantified formulas, on a roster with the local
properties of Section 16.79. It does not give the
remaining clauses of Section 16.27, which still
involve powers, searches and selected output names
for the final roster.
-/

theorem reflected_roster_cut_closed [Encodable P] (p : P)
    (L : Nat → PresentedName P) : CutClosed (Set.range (reflectedRoster L)) := by
  intro f i v hv t ht
  let T := Set.range (reflectedRoster L)
  let U := branchingAmbient P
  obtain ⟨k, hk⟩ := (mem_reflected_roster L).mp ht
  obtain ⟨n, kn, xs, same⟩ := reflected_assignment_at p L k f v hv
  obtain ⟨j, rfl⟩ := reflected_round_mono p L kn hk
  let R := reflectedRounds L n
  let w := (fun j => (R j).val) ∘ pad 0 xs
  let r : AmbientRosterRequest P := .inr (.inl (j, script f, xs, i))
  have mem := ambient_request_mem p R r
  change cutTree U (R j).val i (parseScript (script f)) w ∈ reflectedRoundRange L (n + 1) at mem
  rw [parse_script] at mem
  have eq : cutTree T (R j).val i f v = cutTree U (R j).val i f w :=
    (cut_eq_of_dense_reflection (reflected_subset_ambient L)
      (dense_reflection_of_direct (reflected_roster_direct p L))
      (reflected_roster_locally_closed p L).1 ht i f hv).trans
      (cut_tree_local U (R j).val i same)
  rw [eq]
  exact (mem_reflected_roster L).mpr ⟨n + 1, mem⟩

end MathBooks.Forcing
