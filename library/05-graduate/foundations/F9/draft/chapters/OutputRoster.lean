import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P]

/-!
### 16.86  Schedule output requests before reflecting

Retain every old entry. Add a request consisting of an input
index, the script of a formula, and a finite list of parameter
indices. Decode the list with default index zero, as in
Section 9.31. Interpret the output construction in the fixed
ambient domain of countably branching trees.

**Lemma.** Each new request produces a presented name. The
input name is already countably branching. Section 16.58
counts the possible pairs of an input slot and a condition,
and every child chosen in the ambient domain is countably
branching by definition. Thus the whole output tree carries
the requisite proof.
-/

abbrev OutputRosterRequest := Nat ⊕ (Nat × List Token × List Nat)

noncomputable def outputRosterEntry [Countable P] (L : Nat → PresentedName P) :
    OutputRosterRequest → PresentedName P
  | .inl j => L j
  | .inr (j, code, xs) =>
    let w := (fun k => (L k).val) ∘ pad 0 xs
    ⟨outputTree (branchingAmbient P) (L j).val (parseScript code) w,
      output_countably_branching (L j).property (branchingAmbient P)
        (fun _ hs => hs) (parseScript code) w⟩

noncomputable def outputRosterSeeds [Countable P] (L : Nat → PresentedName P)
    (j : Nat) : PresentedName P :=
  match Encodable.decode j with
  | none => L 0
  | some r => outputRosterEntry L r

/-!
### 16.87  Alternate the two enlargements

Begin with the given list. At a successor, complete the list
of output requests and take the reflected roster of those
seeds. The resulting list has its own countable presentations,
so repeat the procedure. Enumerate the outer rounds by pairs
of natural numbers. A code which decodes to no pair returns
the first seed.

**Lemma.** Every requested tree enters the immediately
following round. Its request code puts it among the seeds of
that round, and the inner reflection retains each seed in its
zero round. Old entries are requests of the first kind. Hence
the round ranges increase, and membership in the final range
means membership in at least one round.
-/

noncomputable def outputReflectedRound [Encodable P] (L : Nat → PresentedName P) :
    Nat → Nat → PresentedName P
  | 0 => L
  | k + 1 => fun j =>
    ⟨reflectedRoster (outputRosterSeeds (outputReflectedRound L k)) j,
      reflected_subset_ambient _ ⟨j, rfl⟩⟩

noncomputable def outputRoundRange [Encodable P] (L : Nat → PresentedName P)
    (k : Nat) : Set (NameTree P) :=
  Set.range fun j => (outputReflectedRound L k j).val

theorem output_request_next [Encodable P] (L : Nat → PresentedName P)
    (k : Nat) (r : OutputRosterRequest) :
    (outputRosterEntry (outputReflectedRound L k) r).val ∈ outputRoundRange L (k + 1) := by
  change _ ∈ Set.range (reflectedRoster (outputRosterSeeds (outputReflectedRound L k)))
  apply (mem_reflected_roster _).mpr
  exact ⟨0, Encodable.encode r,
    by simp only [reflectedRounds, outputRosterSeeds, Encodable.encodek]⟩

theorem output_round_mono [Encodable P] (L : Nat → PresentedName P) :
    Monotone (outputRoundRange L) :=
  monotone_nat_of_le_succ fun k => by
    rintro _ ⟨j, rfl⟩
    exact output_request_next L k (.inl j)

noncomputable def outputReflectedRoster [Encodable P] (L : Nat → PresentedName P)
    (n : Nat) : NameTree P :=
  match (Encodable.decode n : Option (Nat × Nat)) with
  | none => (L 0).val
  | some (k, j) => (outputReflectedRound L k j).val

theorem mem_output_reflected_roster [Encodable P] (L : Nat → PresentedName P)
    {t : NameTree P} :
    t ∈ Set.range (outputReflectedRoster L) ↔ ∃ k, t ∈ outputRoundRange L k := by
  constructor
  · rintro ⟨n, rfl⟩
    cases e : (Encodable.decode n : Option (Nat × Nat)) with
    | none => exact ⟨0, 0, by simp only [outputReflectedRoster, e, outputReflectedRound]⟩
    | some ij =>
      rcases ij with ⟨i, j⟩
      exact ⟨i, j, by simp only [outputReflectedRoster, e]⟩
  · rintro ⟨k, j, e⟩
    exact ⟨Encodable.encode (k, j),
      by simpa only [outputReflectedRoster, Encodable.encodek] using e⟩

/-!
### 16.88  Find a common round for the free registers

**Lemma.** Suppose a formula is evaluated with an assignment
into the final range. Starting from any given round, some
later round supplies a finite code agreeing with the assignment
on the free registers. The code need only describe a single
round, although the original assignment can use infinitely
many rounds.

**Proof.** Induct on the length of the initial segment of the
assignment. When a new entry is needed, choose a round
containing it and take the maximum with the earlier bound.
At the width of the formula, pad outside the segment with the
first entry in that round. Section 9.31 represents the padded
assignment by a finite list of indices, and every free
register lies below the recorded width.
-/

theorem output_assignment_at [Encodable P] (L : Nat → PresentedName P)
    (k : Nat) (f : Formula) (v : Nat → NameTree P)
    (hv : OnDomain (Set.range (outputReflectedRoster L)) v) :
    ∃ n, k ≤ n ∧ ∃ xs : List Nat,
      Agrees f v ((fun j => (outputReflectedRound L n j).val) ∘ pad 0 xs) := by
  have bound (m : Nat) : ∃ n, k ≤ n ∧ ∀ j < m, v j ∈ outputRoundRange L n := by
    induction m with
    | zero => exact ⟨k, le_rfl, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    | succ m ih =>
      obtain ⟨n, kn, early⟩ := ih
      obtain ⟨l, last⟩ := (mem_output_reflected_roster L).mp (hv m)
      refine ⟨max n l, le_trans kn (le_max_left n l), fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with smaller | same
      · exact output_round_mono L (le_max_left n l) (early j smaller)
      · subst j
        exact output_round_mono L (le_max_right n l) last
  obtain ⟨n, kn, params⟩ := bound (width f)
  let V := fun j => (outputReflectedRound L n j).val
  let w : Nat → NameTree P := fun j => if j < width f then v j else V 0
  have hw : OnDomain (Set.range V) w := by
    intro j
    by_cases h : j < width f
    · simpa only [w, ite_eq_left h, V, outputRoundRange] using params j h
    · exact ⟨0, by simp only [w, ite_eq_right h]⟩
  obtain ⟨xs, same⟩ := represent_assignment V 0 f hw
  refine ⟨n, kn, xs, fun j free => ?_⟩
  have eq : v j = w j := by simp only [w, ite_eq_left (free_lt free)]
  exact eq.trans (same j free)

/-!
### 16.89  Reflect at a successor and retain the witness

**Theorem.** The final range lies in the ambient domain and
has direct witness reflection there.

**Proof.** Every entry carries a branching certificate.
For reflection, replace the free parameters by the code from
Section 16.88. All names in that coded assignment belong to
the selected round, hence to its successor. The successor
itself is a reflected roster inside the same ambient domain.
Put the original ambient witness into the designated register
of the coded assignment. Agreement on the free registers
preserves the forcing test. Direct reflection in the successor
provides a witness at the same condition. This name is in the
final range, and updating the original assignment with it
preserves the test in the other direction.
-/

theorem output_reflected_subset [Encodable P] (L : Nat → PresentedName P) :
    Set.range (outputReflectedRoster L) ⊆ branchingAmbient P := by
  intro t ht
  obtain ⟨k, j, rfl⟩ := (mem_output_reflected_roster L).mp ht
  exact (outputReflectedRound L k j).property

theorem output_reflected_direct [Encodable P] (p : P) (L : Nat → PresentedName P) :
    DirectWitnessReflection (Set.range (outputReflectedRoster L)) (branchingAmbient P) := by
  intro i f v hv q h
  obtain ⟨t, ht, witness⟩ := h
  obtain ⟨n, _, xs, same⟩ := output_assignment_at L 0 f v hv
  let w := (fun j => (outputReflectedRound L n j).val) ∘ pad 0 xs
  have on : OnDomain (outputRoundRange L (n + 1)) w :=
    fun j => output_round_mono L (Nat.le_succ n) ⟨pad 0 xs j, rfl⟩
  have test := (forcing_agrees (branchingAmbient P) (agrees_write same i t) q).mp witness
  have direct : DirectWitnessReflection (outputRoundRange L (n + 1)) (branchingAmbient P) :=
    reflected_roster_direct p (outputRosterSeeds (outputReflectedRound L n))
  obtain ⟨y, hy, force⟩ := direct i f w on q ⟨t, ht, test⟩
  exact ⟨y, (mem_output_reflected_roster L).mpr ⟨n + 1, hy⟩,
    (forcing_agrees (branchingAmbient P) (agrees_write same i y) q).mpr force⟩

/-!
### 16.90  Exercise. Take the exact output from the common round

**Problem.** Prove that the final roster contains its
ambient outputs, for arbitrary formulas and all admitted
assignments. Also show that adding these requests has not
destroyed closure under children.

**Difficulty.** ★★★★★

**Conceptual hint.** The input and the free parameters may
first occur in different rounds. The final roster is not
itself the list used to evaluate a request.

**Strategy.** Use the input's occurrence as the lower bound
in Section 16.88. Compare the output tables in the same
ambient domain. For a child, go to the successor of a round
containing its parent.

**Solution.** The common round contains the input and supplies
a finite code for the parameters. Request an output at the
input's index in that round with the script of the given
formula and the finite parameter code. It enters the successor
by Section 16.87. Section 16.26c identifies output trees
computed in a fixed domain on assignments agreeing at the
free registers. It identifies exactly the requested tree,
so that tree belongs to the final roster. A parent's entry
persists to the successor. This successor is an inner
reflected roster and contains every child of the parent by
Section 16.79. Each child therefore belongs to the final
roster as well.
-/

theorem output_reflected_outputs [Encodable P] (L : Nat → PresentedName P) :
    ContainsAmbientOutputs (Set.range (outputReflectedRoster L)) (branchingAmbient P) := by
  intro t ht f v hv
  obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp ht
  obtain ⟨n, kn, xs, same⟩ := output_assignment_at L k f v hv
  obtain ⟨j, rfl⟩ := output_round_mono L kn hk
  let r : OutputRosterRequest := .inr (j, script f, xs)
  have built := output_request_next L n r
  change outputTree (branchingAmbient P) (outputReflectedRound L n j).val
    (parseScript (script f)) ((fun i => (outputReflectedRound L n i).val) ∘ pad 0 xs) ∈
      outputRoundRange L (n + 1) at built
  rw [parse_script, ← output_tree_local (branchingAmbient P) _ same] at built
  exact (mem_output_reflected_roster L).mpr ⟨n + 1, built⟩

theorem output_reflected_children [Encodable P] (p : P) (L : Nat → PresentedName P) :
    ClosedNames (Set.range (outputReflectedRoster L)) := by
  intro t ht i
  obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp ht
  have closed : ClosedNames (outputRoundRange L (k + 1)) :=
    (reflected_roster_locally_closed p (outputRosterSeeds (outputReflectedRound L k))).1
  exact (mem_output_reflected_roster L).mpr
    ⟨k + 1, closed t (output_round_mono L (Nat.le_succ k) hk) i⟩

/-!
### 16.91  Replacement on the constructed value domain

**Theorem.** For any seed list and initial condition in an
encodable preorder there is a prepared filter containing
that condition such that the value domain of the roster
satisfies the Replacement scheme.

**Proof.** Apply the uniform supply theorem of Section 9.37
to the final list with default index zero. Child closure
was proved in Section 16.90. The supplied filter has uniform
truth for the list. Direct reflection gives dense reflection
by Section 16.72. Now Section 16.85 applies using inclusion
in the fixed ambient domain and the ambient output property.
This conclusion concerns the scheme on the value domain.
Membership of the output tree computed with the final
roster itself is a separate closure question.
-/

theorem output_reflected_replacement [Encodable P] (p : P)
    (L : Nat → PresentedName P) :
    ∃ A : P → Prop,
      RelativeGeneric A (AtomicTests (Set.range (outputReflectedRoster L))) ∧
      UniformTruth (Set.range (outputReflectedRoster L)) A ∧ A p ∧
      ReplacementScheme (valueDomain A (Set.range (outputReflectedRoster L))) := by
  have closed := output_reflected_children p L
  obtain ⟨A, generic, truth, hp⟩ := uniform_supply (outputReflectedRoster L) 0 closed p
  refine ⟨A, generic, truth, hp, ?_⟩
  exact replacement_of_ambient_outputs (output_reflected_subset L)
    (dense_reflection_of_direct (output_reflected_direct p L)) generic.1 truth
    closed (output_reflected_outputs L)

/-!
### 16.92  Keep quantified cuts while adding the output requests

**Theorem.** The same final roster is closed under its
quantified cuts. Its cut algorithm uses the final roster
as the test domain.

**Proof.** Choose the common round for the input and the free
registers. Its successor is an inner reflected roster, is
closed under children, and contains its own cut of the input
at the coded assignment. Both the successor and the final
range reflect witnesses from the fixed ambient domain.
Section 16.74 identifies each of their cuts with a cut over
that ambient domain. Section 16.26b compares those two
ambient cuts, since the assignments agree on the free
registers. Thus the successor contains exactly the required
final cut.
-/

theorem output_reflected_cuts [Encodable P] (p : P) (L : Nat → PresentedName P) :
    CutClosed (Set.range (outputReflectedRoster L)) := by
  intro f i v hv t ht
  let T := Set.range (outputReflectedRoster L)
  let U := branchingAmbient P
  obtain ⟨k, hk⟩ := (mem_output_reflected_roster L).mp ht
  obtain ⟨n, kn, xs, same⟩ := output_assignment_at L k f v hv
  let S := outputRoundRange L (n + 1)
  let seeds := outputRosterSeeds (outputReflectedRound L n)
  let w := (fun j => (outputReflectedRound L n j).val) ∘ pad 0 xs
  have on : OnDomain S w :=
    fun j => output_round_mono L (Nat.le_succ n) ⟨pad 0 xs j, rfl⟩
  have input : t ∈ S := output_round_mono L (le_trans kn (Nat.le_succ n)) hk
  have cuts : CutClosed S := reflected_roster_cut_closed p seeds
  have built := cuts f i w on t input
  have intoAmbient : S ⊆ U := reflected_subset_ambient seeds
  have reflects : DenseWitnessReflection S U :=
    dense_reflection_of_direct (reflected_roster_direct p seeds)
  have children : ClosedNames S := (reflected_roster_locally_closed p seeds).1
  have late : cutTree S t i f w = cutTree U t i f w :=
    cut_eq_of_dense_reflection intoAmbient reflects children input i f on
  have finalEq : cutTree T t i f v = cutTree U t i f v :=
    cut_eq_of_dense_reflection (output_reflected_subset L)
      (dense_reflection_of_direct (output_reflected_direct p L))
      (output_reflected_children p L) ht i f hv
  change cutTree T t i f v ∈ T
  rw [finalEq, cut_tree_local U t i same, ← late]
  exact (mem_output_reflected_roster L).mpr ⟨n + 1, built⟩

/-!
### 16.93  Force both schemes on the same roster

**Corollary.** For every admitted assignment and every
condition, the roster forces the displayed Separation and
Replacement instances for arbitrary formulas. The finite
registers introduced by each sentence are fresh.

**Proof.** For Separation, apply Section 10.35 to the exact
cut closure and uniform supply of the final roster. For
Replacement, fix any prepared filter containing the
condition. Its value domain satisfies the semantic scheme
by Section 16.85, since the roster contains the ambient
outputs. It is also transitive by child closure. Section
10.87 reads the Replacement sentence in this value domain.
Apply the reading to the values of the admitted assignment
and use the uniform truth criterion of Section 9.38. The
filter was arbitrary among those in that criterion, which
is why the conclusion is a forcing statement.
-/

theorem output_reflected_forces_schemes [Encodable P] (p : P)
    (L : Nat → PresentedName P) (v : Nat → NameTree P)
    (hv : OnDomain (Set.range (outputReflectedRoster L)) v)
    (i : Nat) (f g : Formula) :
    forcesFormula (Set.range (outputReflectedRoster L))
        (separationF i (firstFresh f i) (firstFresh f i + 1) f) v p ∧
      forcesFormula (Set.range (outputReflectedRoster L))
        (replaceF (firstFresh g 1) (firstFresh g 1 + 1) g) v p := by
  let T := Set.range (outputReflectedRoster L)
  have closed : ClosedNames T := output_reflected_children p L
  have supply : UniformSupply T := uniform_supply (outputReflectedRoster L) 0 closed
  refine ⟨forced_separation closed (output_reflected_cuts p L) supply hv p i f, ?_⟩
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen good _
  apply (replace_read (spare_indices g) (domain_transitive closed B) _).mpr
  have adm : ParametersIn (valueDomain B T) (value B ∘ v) :=
    fun k => ⟨v k, hv k, rfl⟩
  exact replacement_of_ambient_outputs (output_reflected_subset L)
    (dense_reflection_of_direct (output_reflected_direct p L)) gen.1 good
    closed (output_reflected_outputs L) g _ adm

end MathBooks.Forcing
