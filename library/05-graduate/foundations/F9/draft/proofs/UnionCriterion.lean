/-
F9 · Chapter 10 · Draft insertion after Section 10.23

The eight declarations below characterize the selectors for which the
union construction works. The argument needs the preorder and the
construction through 10.19. In particular it does not assume genericity.

To replay from the project root, build MathBooks.Forcing with Lake and run
lake env lean -Ddoc.verso=true library/05-graduate/foundations/F9/draft/proofs/UnionCriterion.lean

The proofs passed Lean 4.36 in isolation with Sections 10.18 and 10.19 on
the common earlier interface. The declarations of those sections and the
earlier prerequisites match be0d63a4. The audit uses only propext,
Classical.choice and Quot.sound, or no axioms. The combined print proof
with that revision has 289 pages, 277 sections and 75 solved exercises.
The registered 283-page chapter draft is unchanged by this insertion file.

For integration, move the six sections into MathBooks/Forcing.lean between
10.23 and 10.24 and add these rows in the same position in obligations.tsv.
Preserve letter suffixes in both section-link patterns in print/build.py.
Replay the combined source, audit, production build and reader checks,
then retire this staging file. The volume is still in progress.

section	kind	statement	declarations
10.23a	definition	Select pairs of natural numbers having a positive coordinate.	awayFromOrigin
10.23a	exercise	Find a nonempty upward closed selector lacking an accepted common strengthening for compatible labels.	no_joint_label
10.23a	solution	The origin is the only common strengthening of the coordinate vectors and is rejected.	no_joint_label
10.23b	lemma	A path through two gates flattens to all common strengthenings of the labels.	flattened_gates
10.23c	lemma	The union of the evaluated gates sees exactly the two separate acceptance tests.	evaluated_gates
10.23d	exercise	Find a member witnessing failure of the union equation for the selector away from the origin.	flat_counterexample
10.23d	solution	The empty set separates the union of the values from the value of the flattened name.	flat_counterexample
10.23e	theorem	With nonemptiness, equality of a single membership test for every pair of labels characterizes forcing filters.	gate_filter_iff
10.23f	corollary	For a nonempty selector, commuting with all union names characterizes forcing filters.	union_filter_iff
10.23f	boundary	The empty selector passes every gate test but fails the filter axioms.	rejected_gate_test
-/

import MathBooks.Forcing

set_option doc.verso.suggestions false
set_option warningAsError true

namespace MathBooks.Forcing

variable {P : Type} [Preorder P] {I X : Type}
variable {T : Set (NameTree P)} {A : P → Prop}
variable {s t : NameTree P} {p : P}

/-!
# Forcing

## 10. Preservation of axioms
-/

/-!
### 10.23a  Exercise. Is upward closure enough?

**Problem.** Give an upward closed, nonempty selector
on the coordinatewise order of pairs of natural numbers
and two accepted labels with no accepted common
strengthening. Require the two labels to be compatible.

**Difficulty.** ★★

**Conceptual hint.** A common strengthening may exist in
the order while lying outside the selector.

**Strategy.** Consider the points with at least one
positive coordinate. Try the two coordinate unit vectors.

**Solution.** Take exactly those points. Positivity of
either coordinate persists under an increase. Both unit
vectors qualify. The origin lies below both, so they are
compatible. Any common strengthening has first coordinate
at most zero from the second vector and second coordinate
at most zero from the first vector. Neither coordinate
can be positive. Thus the selector contains no witness
to directedness for this pair. □
-/

def awayFromOrigin (r : Nat × Nat) : Prop :=
  0 < r.1 ∨ 0 < r.2

theorem no_joint_label :
    (∀ p q, awayFromOrigin q → q ≤ p → awayFromOrigin p) ∧
    awayFromOrigin (1,0) ∧ awayFromOrigin (0,1) ∧
    Joint (1,0) (0,1) ∧
    ¬ ∃ r, awayFromOrigin r ∧ r ≤ (1,0) ∧ r ≤ (0,1) := by
  refine ⟨?_, Or.inl (by decide), Or.inr (by decide),
    ⟨(0,0), by decide, by decide⟩, ?_⟩
  · intro p q h hq
    exact h.imp (fun a => lt_of_lt_of_le a hq.1)
      (fun a => lt_of_lt_of_le a hq.2)
  · rintro ⟨r, hr, h₁, h₂⟩
    exact hr.elim (fun a => a.not_ge h₂.1)
      (fun a => a.not_ge h₁.2)

/-!
### 10.23b  A two-level test of the construction

Can union detect whether a selector really is a filter?
Put the leaf behind a gate labelled q, then put this
gate behind a gate labelled p. We may choose p and q
freely.

**Lemma 10.23b.** For any selector A, the empty set belongs
to the value of the flattened name precisely when some
accepted condition strengthens both p and q.

**Proof.** Each of the two gates has a single slot. The
first two indices in a flattened slot must therefore be
the two unit indices. The remaining data are a condition
r and the two comparisons with p and q. Membership gives
acceptance of r. Conversely, put any such accepted r into
the slot together with those two unit indices. Its child
is the leaf, whose value is empty. □

Notice that we have not appealed to Section 10.18. Its
hypothesis is exactly what we want to investigate.
-/

theorem flattened_gates (A : P → Prop) (p q : P) :
    ∅ ∈ value A (unionTree (gate p (gate q (leaf P)))) ↔
      ∃ r, A r ∧ r ≤ p ∧ r ≤ q := by
  rw [value_mem]
  constructor
  · rintro ⟨⟨_, _, r, hrp, hrq⟩, hr, _⟩
    exact ⟨r, hr, hrp, hrq⟩
  · rintro ⟨r, hr, hrp, hrq⟩
    exact ⟨⟨(), (), r, hrp, hrq⟩, hr, blank_value A⟩

/-!
### 10.23c  Computing the other side

**Lemma 10.23c.** For the same two gates, the empty set
belongs to the union of the evaluated value precisely
when A accepts both p and q.

**Proof.** To witness membership in the union, choose a
member y of the outer value such that the empty set is
in y. The outer membership forces acceptance of p and
identifies y as the value of the inner gate. Its membership
test forces acceptance of q. Conversely, if p and q are
accepted, take the inner value for y. It belongs to the
outer value, and it contains the empty set because the
leaf evaluates to the empty set. □

Comparing the two tests isolates the issue. Flattening
asks for one condition. Taking the union after evaluation
asks two separate questions of the selector.
-/

theorem evaluated_gates (A : X → Prop) (p q : X) :
    ∅ ∈ ZFSet.sUnion (value A (gate p (gate q (leaf X)))) ↔
      A p ∧ A q := by
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨hp, rfl⟩ := (gate_mem A p _ y).mp hy
    exact ⟨hp, ((gate_mem A q _ _).mp hz).1⟩
  · rintro ⟨hp, hq⟩
    refine ⟨value A (gate q (leaf X)), ?_, ?_⟩
    · exact (gate_mem A p _ _).mpr ⟨hp, rfl⟩
    · exact (gate_mem A q _ _).mpr ⟨hq, blank_value A⟩

/-!
### 10.23d  Exercise. A failed union equation

**Problem.** Use the selector of Section 10.23a and the
two unit vectors as labels in the preceding construction.
Give a particular set that distinguishes the two sides
of the union equation.

**Difficulty.** ★★

**Conceptual hint.** Use a membership question that
depends only on a path of length two.

**Strategy.** Apply Lemma 10.23b to one side and Lemma
10.23c to the other. Check the order of the labels.

**Solution.** Take the empty set. It belongs to the union
of the value since both vectors are selected. If it
belonged to the value of the union name, a selected point
would lie below both vectors, contradicting Section 10.23a.
Thus the two sets have different members. □
-/

theorem flat_counterexample :
    let t := gate (1,0) (gate (0,1) (leaf (Nat × Nat)))
    ∅ ∈ ZFSet.sUnion (value awayFromOrigin t) ∧
      ∅ ∉ value awayFromOrigin (unionTree t) := by
  intro t
  obtain ⟨_, hp, hq, _, bad⟩ := no_joint_label
  exact ⟨(evaluated_gates _ _ _).mpr ⟨hp, hq⟩,
    fun h => bad ((flattened_gates _ _ _).mp h)⟩

/-!
### 10.23e  A characterization of filters

**Theorem 10.23e.** A nonempty selector A is a forcing
filter if and only if it passes the following test for
every pair of labels. Build the two gates of Section
10.23b. Test membership of the empty set on the two
sides of the union equation in Section 10.19. The
answers must agree.

**Proof.** A filter satisfies the whole set equality by
Section 10.19. For the converse use Lemmas 10.23b and
10.23c. Agreement says that an accepted common strengthening
exists exactly when both labels are accepted. Its reverse
implication is directedness. For upward closure suppose
q is accepted and q is below p. The point q itself is
an accepted common strengthening of p and q. The forward
implication therefore gives acceptance of p. Nonemptiness
was assumed. □
-/

theorem gate_filter_iff (A : P → Prop) (hne : ∃ p, A p) :
    ForcingFilter A ↔ ∀ p q : P,
      let t := gate p (gate q (leaf P))
      ∅ ∈ value A (unionTree t) ↔ ∅ ∈ ZFSet.sUnion (value A t) := by
  constructor
  · intro ha p q t
    rw [union_value ha]
  · intro test
    have both (p q : P) :
        (∃ r, A r ∧ r ≤ p ∧ r ≤ q) ↔ A p ∧ A q :=
      (flattened_gates A p q).symm.trans
        ((test p q).trans (evaluated_gates A p q))
    refine ⟨hne, ?_, ?_⟩
    · intro p q hq h
      exact ((both p q).mp ⟨q, hq, h, le_rfl⟩).1
    · intro p q hp hq
      exact (both p q).mpr ⟨hp, hq⟩

/-!
### 10.23f  What the gate test cannot detect

**Corollary 10.23f.** For a nonempty selector, the union
equation holds for every name if and only if the selector
is a forcing filter.

**Proof.** If the equation holds for all names, apply it
to the two-gate names and test membership of the empty
set. Theorem 10.23e applies. In the converse direction
Section 10.19 supplies the equation for every
name. □

**Boundary example.** Rejecting every condition passes
every two-gate test but does not define a filter. In fact
neither side of the test can have a witness. One requires
an accepted common strengthening and the other requires
two accepted labels. A filter must contain a condition.
This explains the nonemptiness hypothesis in Theorem 10.23e.
-/

theorem union_filter_iff (A : P → Prop) (hne : ∃ p, A p) :
    (∀ t, value A (unionTree t) = ZFSet.sUnion (value A t)) ↔
      ForcingFilter A := by
  constructor
  · intro h
    apply (gate_filter_iff A hne).mpr
    intro p q t
    rw [h t]
  · exact fun h => union_value h

theorem rejected_gate_test (P : Type) [Preorder P] :
    let A : P → Prop := fun _ => False
    (∀ p q : P, ∅ ∈ value A
      (unionTree (gate p (gate q (leaf P)))) ↔
      ∅ ∈ ZFSet.sUnion (value A (gate p (gate q (leaf P))))) ∧
    ¬ ForcingFilter A := by
  intro A
  constructor
  · intro p q
    rw [flattened_gates, evaluated_gates]
    simp [A]
  · intro h
    obtain ⟨_, bad⟩ := h.1
    exact bad

end MathBooks.Forcing

#print axioms MathBooks.Forcing.awayFromOrigin
#print axioms MathBooks.Forcing.no_joint_label
#print axioms MathBooks.Forcing.flattened_gates
#print axioms MathBooks.Forcing.evaluated_gates
#print axioms MathBooks.Forcing.flat_counterexample
#print axioms MathBooks.Forcing.gate_filter_iff
#print axioms MathBooks.Forcing.union_filter_iff
#print axioms MathBooks.Forcing.rejected_gate_test
