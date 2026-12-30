import MathBooks.Forcing

set_option doc.verso.suggestions false
set_option warningAsError true

namespace MathBooks.Forcing

variable {P : Type} [Preorder P] {I X : Type}
variable {T : Set (NameTree P)} {A : P → Prop}
variable {s t : NameTree P} {p : P}

/-!
## 9. Formulas and the forcing theorem

### 9.1  A language for asking questions

Consider the assertion that one set has a member different
from a specified set. Two atomic comparisons must refer to
the same proposed witness. We need a way to keep its identity
while asking both questions.

A *formula* here is a finite expression in the language of
membership and equality. Variables are numbered by natural
numbers. An atomic formula compares two variables. The
constructor both joins two formulas by conjunction. The
constructor neg denies a formula. Finally someAt binds a
specified variable in its body and asks for a witness.

In our example, variable one denotes the container and variable
two denotes the forbidden member. Bind variable zero and ask
that zero belong to one and that zero differ from two.
Section 9.3 will verify the exact reading of this expression.
This chapter uses assignments to interpret variables, so
binding will act on the assignment rather than rewrite the
syntax.
-/

inductive Formula where
  | member (i j : Nat)
  | equal (i j : Nat)
  | both (f g : Formula)
  | neg (f : Formula)
  | someAt (i : Nat) (f : Formula)

def exampleFormula : Formula :=
  .someAt 0 (.both (.member 0 1) (.neg (.equal 0 2)))

/-!
### 9.2  Reassigning one variable

An *assignment* sends each variable number to an object.
Reassign variable i to x by returning x at i and retaining
the old assignment at every other index. At i the equality
test succeeds by reflexivity. At another index the inequality
selects the old value.

If the same variable is reassigned twice, the second value
shadows the first. Prove equality of the resulting assignments
pointwise. At i both sides read the last value. At a distinct
j, the left side passes through two updates, each preserving
the entry at j. On the right the single update also preserves
it. Both sides return the original entry.

The argument applies equally to names and sets. It uses
decidable equality of the variable numbers and no comparison
of the assigned objects.
-/

universe uF
variable {Y : Type uF}

def assign (v : Nat → Y) (i : Nat) (x : Y) (j : Nat) : Y :=
  if j = i then x else v j

theorem assigned (v : Nat → Y) (i : Nat) (x : Y) :
    assign v i x i = x := by simp [assign]

theorem unassigned (v : Nat → Y) (x : Y) {i j : Nat}
    (h : j ≠ i) : assign v i x j = v j := by simp [assign, h]

theorem shadow (v : Nat → Y) (i : Nat) (x y : Y) :
    assign (assign v i x) i y = assign v i y := by
  funext j
  by_cases h : j = i
  · subst j
    rw [assigned, assigned]
  · rw [unassigned _ _ h, unassigned _ _ h, unassigned _ _ h]

/-!
### 9.3  Exercise. Read the bound variable

**Problem.** Evaluate the example of Section 9.1 over a domain
D of sets under an assignment v. Prove that the result says
that some x in D belongs to the entry at one and differs from
the entry at two.

**Difficulty.** ★★

**Conceptual hint.** Membership and equality look up their
arguments in the current assignment. Conjunction and denial
have their usual logical meanings.

**Strategy.** For a binder at i range over x in D and evaluate
the body after reassigning i to x. Apply Section 9.2 to each
of the four variable occurrences.

**Solution.** The outer binder chooses x in D. The two
occurrences of zero now both read x. Since one and two
differ from zero, the other two lookups retain their values.
The first comparison is the requested membership. The
second is equality to the entry at two, under negation.
These reductions work in either direction with the same x.
-/

def evaluateFormula (D : Set ZFSet.{0}) :
    Formula → (Nat → ZFSet.{0}) → Prop
  | .member i j, v => v i ∈ v j
  | .equal i j, v => v i = v j
  | .both f g, v => evaluateFormula D f v ∧ evaluateFormula D g v
  | .neg f, v => ¬ evaluateFormula D f v
  | .someAt i f, v =>
    ∃ x ∈ D, evaluateFormula D f (assign v i x)

theorem example_read (D : Set ZFSet.{0}) (v : Nat → ZFSet.{0}) :
    evaluateFormula D exampleFormula v ↔
      ∃ x ∈ D, x ∈ v 1 ∧ x ≠ v 2 := by
  simp [exampleFormula, evaluateFormula, assign]

/-!
### 9.4  From name assignments to set assignments

Fix a collection T of names and a predicate A on conditions.
The *value domain* consists of exactly the sets obtained by
evaluating names in T. Call a name assignment admissible if
each entry belongs to T. Replacing one entry with another
name in T preserves admissibility. Indeed, the new entry has
the required membership by hypothesis and every other entry
retains its old membership.

Evaluation commutes with reassignment. To compare the two
assignments, take an index j. If j equals the updated index,
both paths return the value of the inserted name. Otherwise
both return the evaluation of the old entry at j. Function
extensionality gives equality.

This identity reconciles two operations. The interpretation
of the binder updates an assignment of sets, while forcing
will have to act on an assignment of names.
-/

def valueDomain (A : P → Prop) (T : Set (NameTree P)) :
    Set ZFSet.{0} := {z | ∃ t ∈ T, value A t = z}

def OnDomain (T : Set (NameTree P)) (v : Nat → NameTree P) :=
  ∀ i, v i ∈ T

omit [Preorder P] in
theorem assign_domain {v : Nat → NameTree P}
    (hv : OnDomain T v) (i : Nat) (hs : s ∈ T) :
    OnDomain T (assign v i s) := by
  intro j
  by_cases h : j = i
  · subst j
    rw [assigned]
    exact hs
  · rw [unassigned _ _ h]
    exact hv j

omit [Preorder P] in
theorem value_assign (A : P → Prop) (v : Nat → NameTree P)
    (i : Nat) (s : NameTree P) :
    value A ∘ assign v i s = assign (value A ∘ v) i (value A s) := by
  funext j
  simp only [Function.comp_apply, assign]
  split <;> rfl

/-!
### 9.5  Exercise. Pull a witness back to a name

**Problem.** Define truth at A using the value domain and
the evaluated assignment. Show that truth of an existential
formula is equivalent to truth of its body after inserting
some name in T.

**Difficulty.** ★★★

**Conceptual hint.** Membership in the value domain includes
evidence of a representing name.

**Strategy.** Unpack that evidence in one direction. For the
reverse implication exhibit the value of the supplied name
as witness. Use Section 9.4 in both calculations.

**Solution.** If the existential assertion is true, choose
its set witness and a name x in T whose value is that set.
Substitute the equality. Commutation of reassignment and
evaluation identifies the given body assertion with truth
after inserting x. Conversely, if the body holds for an
inserted x, commute the two operations and use its value
as set witness. Its membership in the domain is witnessed
by x itself. No uniqueness of the representing name is needed.
-/

def TrueAt (T : Set (NameTree P)) (A : P → Prop) (f : Formula)
    (v : Nat → NameTree P) :=
  evaluateFormula (valueDomain A T) f (value A ∘ v)

omit [Preorder P] in
theorem exists_read (T : Set (NameTree P)) (B : P → Prop)
    (v : Nat → NameTree P) (i : Nat) (f : Formula) :
    TrueAt T B (.someAt i f) v ↔
      ∃ x ∈ T, TrueAt T B f (assign v i x) := by
  unfold TrueAt
  rw [evaluateFormula]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, by rw [value_assign]; exact h⟩
  · rintro ⟨x, hx, h⟩
    rw [value_assign] at h
    exact ⟨value B x, ⟨x, hx, rfl⟩, h⟩

/-!
### 9.6  The recursive forcing clauses

Keep T fixed. The two atomic clauses use Chapter 8 on the
names assigned to the two variables. A condition forces a
conjunction when it forces both parts. To force a negation,
it must *refute* the inner assertion, meaning that no stronger
condition, including the current one, forces it.

For an existential formula form the set of conditions at
which the body is forced after inserting some name from T
at the bound variable. Require this witness set to be dense
below the current condition. Both the stronger condition and
the name can depend on the refinement we are asked to meet.

The recursion is on the formula. Although the existential
clause changes the assignment, its recursive call uses the
body, which is an immediate subexpression. The collection T
is unchanged. Later we must say which dense sets a filter
must meet for this definition to describe truth.
-/

def Refutes (p : P) (F : P → Prop) : Prop :=
  ∀ q, q ≤ p → ¬ F q

def forcesFormula (T : Set (NameTree P)) :
    Formula → (Nat → NameTree P) → P → Prop
  | .member i j, v, p => ForcedMem p (v i) (v j)
  | .equal i j, v, p => ForcedEq p (v i) (v j)
  | .both f g, v, p =>
    forcesFormula T f v p ∧ forcesFormula T g v p
  | .neg f, v, p => Refutes p (forcesFormula T f v)
  | .someAt i f, v, p =>
    LocalDense p {q | ∃ t ∈ T, forcesFormula T f (assign v i t) q}

/-!
### 9.7  Persistence by induction on formulas

Suppose p forces a formula and q is below p. For either
atomic case use Section 8.9. For a conjunction, apply the
two induction hypotheses to the two assertions forced at
p. Both now hold at q.

For a negation, any r below q is below p by transitivity,
so the original refusal already forbids the inner assertion
there. For an existential formula, any such r is a legitimate
input to the original density hypothesis. Return its witness
unchanged.

Only conjunction required the induction hypotheses on
subformulas. The last two cases follow from restricting a
universal quantifier. In particular we did not have to keep
one existential witness fixed across unrelated refinements.
-/

theorem formula_persistent (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) {p q : P}
    (h : forcesFormula T f v p) (e : q ≤ p) :
    forcesFormula T f v q := by
  induction f with
  | member i j =>
    rw [forcesFormula] at h ⊢
    exact mem_persistent h e
  | equal i j =>
    rw [forcesFormula] at h ⊢
    exact eq_persistent h e
  | both f g ih ik =>
    rw [forcesFormula] at h ⊢
    exact ⟨ih h.1, ik h.2⟩
  | neg f ih =>
    rw [forcesFormula] at h ⊢
    exact fun r hr => h r (le_trans hr e)
  | someAt i f ih =>
    rw [forcesFormula] at h ⊢
    exact fun r hr => h r (le_trans hr e)

/-!
### 9.8  Exercise. A dense decision

**Problem.** For a predicate F on conditions, put in the
decision test every condition satisfying F and every condition
refuting F in the sense of Section 9.6. Prove density without
assuming persistence of F.

**Difficulty.** ★★★

**Conceptual hint.** Start with p and ask whether F holds
anywhere below p.

**Strategy.** In the negative case test p itself for the
second alternative.

**Solution.** If some q below p satisfies F then q is the
required refinement by the first alternative. Otherwise,
given any q below p, evidence of F there would provide the
excluded witness. Thus p refutes F. Take p as its own
refinement and use the second alternative. This establishes
density even for predicates unrelated to formulas.
-/

def decideTest (F : P → Prop) : Set P :=
  {p | F p ∨ Refutes p F}

theorem decide_dense (F : P → Prop) : DenseBelow (decideTest F) := by
  intro p
  by_cases h : ∃ q, q ≤ p ∧ F q
  · obtain ⟨q, hq, f⟩ := h
    exact ⟨q, Or.inl f, hq⟩
  · have no : Refutes p F := fun q hq f => h ⟨q, hq, f⟩
    exact ⟨p, Or.inr no, le_rfl⟩

/-!
### 9.9  Which extra tests are needed?

For a bound variable and a body, the *witness set* consists
of conditions forcing the body for some inserted name in T.
It is the set used by the existential clause. We now specify
the additional hits required for a formula at an assignment.

Call the filter *prepared* for atomic formulas without any
extra requests. Atomic genericity will be imposed separately.
A conjunction needs preparation for both parts. A negation
needs preparation for the inner assertion and a hit on its
decision test from Section 9.8.

For an existential formula require preparation for the body
at every assignment obtained by inserting a name in T. Also
require hits on the escape tests for the witness set at each
base whenever those tests are dense. This recursive condition
records exactly the hypotheses we will supply to the
induction steps below.
-/

def WitnessSet (T : Set (NameTree P)) (i : Nat) (f : Formula)
    (v : Nat → NameTree P) : Set P :=
  {q | ∃ t ∈ T, forcesFormula T f (assign v i t) q}

def Prepared (T : Set (NameTree P)) (B : P → Prop) :
    Formula → (Nat → NameTree P) → Prop
  | .member _ _, _ => True
  | .equal _ _, _ => True
  | .both f g, v => Prepared T B f v ∧ Prepared T B g v
  | .neg f, v =>
    Prepared T B f v ∧ Meets B (decideTest (forcesFormula T f v))
  | .someAt i f, v =>
    (∀ x ∈ T, Prepared T B f (assign v i x)) ∧
    ∀ p, DenseBelow (EscapeSet p (WitnessSet T i f v)) →
      Meets B (EscapeSet p (WitnessSet T i f v))

/-!
### 9.10  One condition for a conjunction

For a fixed filter, *formula truth* means that some condition
in it forces the formula precisely when the formula holds
under evaluation. Suppose we know this equivalence for each
part of a conjunction.

If p in the filter forces both parts then the two known
equivalences apply with the same witness p. We obtain both
assertions under evaluation and hence the conjunction.

Conversely, truth of the conjunction supplies two evaluated
assertions. Obtain forcing witnesses p and q separately using
the two equivalences. The filter has a common strengthening r
of p and q. Section 9.7 transfers both forcing assertions to r.
Thus r witnesses the forced conjunction. Directedness enters
exactly when combining the two potentially different witnesses.
-/

def FormulaTruth (T : Set (NameTree P)) (A : P → Prop)
    (f : Formula) (v : Nat → NameTree P) : Prop :=
  (∃ p, A p ∧ forcesFormula T f v p) ↔ TrueAt T A f v

variable {v : Nat → NameTree P} {f g : Formula}

theorem both_truth (ha : ForcingFilter A)
    (hf : FormulaTruth T A f v) (hg : FormulaTruth T A g v) :
    FormulaTruth T A (.both f g) v := by
  constructor
  · rintro ⟨p, hp, yes⟩
    rw [forcesFormula] at yes
    exact And.intro (hf.mp ⟨p, hp, yes.1⟩) (hg.mp ⟨p, hp, yes.2⟩)
  · intro yes
    change TrueAt T A f v ∧ TrueAt T A g v at yes
    obtain ⟨p, hp, h⟩ := hf.mpr yes.1
    obtain ⟨q, hq, k⟩ := hg.mpr yes.2
    obtain ⟨r, hr, rp, rq⟩ := ha.2.2 _ _ hp hq
    refine ⟨r, hr, ?_⟩
    rw [forcesFormula]
    exact ⟨formula_persistent T f v h rp,
      formula_persistent T g v k rq⟩

/-!
### 9.11  Exercise. Where negation uses a hit

**Problem.** Given formula truth for f, prove it for the
negation of f assuming a hit on the decision test for forcing
f. Identify the direction using that hit.

**Difficulty.** ★★★★

**Conceptual hint.** A condition refuting f excludes a witness
below it. Compare two conditions of the filter by directedness.

**Strategy.** For the converse split the decision hit according
to its two alternatives.

**Solution.** Let p in the filter force the negation. Truth
of f would supply a condition q in the filter forcing f.
Persist this assertion to a common strengthening of p and q.
It contradicts refusal at p. Conversely, assume f is false
under evaluation. A decision hit forcing f would imply its
truth by the hypothesis for f. Therefore the hit refutes f,
which means that it forces the negation. Only this direction
uses the hit.
-/

theorem neg_truth (ha : ForcingFilter A)
    (hf : FormulaTruth T A f v)
    (hit : Meets A (decideTest (forcesFormula T f v))) :
    FormulaTruth T A (.neg f) v := by
  constructor
  · rintro ⟨p, hp, no⟩
    rw [forcesFormula] at no
    change ¬ TrueAt T A f v
    intro yes
    obtain ⟨q, hq, h⟩ := hf.mpr yes
    obtain ⟨r, _, rp, rq⟩ := ha.2.2 _ _ hp hq
    exact no r rp (formula_persistent T f v h rq)
  · intro no
    change ¬ TrueAt T A f v at no
    obtain ⟨p, hp, side⟩ := hit
    rcases side with yes | refuse
    · exact False.elim (no (hf.mp ⟨p, hp, yes⟩))
    · exact ⟨p, hp, by rw [forcesFormula]; exact refuse⟩

/-!
### 9.12  Existential soundness

Suppose a condition p in the filter forces the existential
formula. Assume preparation and formula truth for the body
at every relevant updated assignment. By definition the witness
set is dense below p. Its escape test is dense everywhere by
Section 5.2. Preparation supplies a hit on this test.

Since p belongs to the filter, Section 5.3 turns that hit
into a hit on the witness set. Take the resulting condition q,
the name x in T and the assertion that q forces the body
under reassignment to x. By soundness for this updated body,
the body is true under evaluation. Section 9.5 turns the
name witness into an existential assertion over the value
domain.

The proof chooses a name only after the filter has met the
witness set. The forcing condition p itself need not have
provided a specific witness in its definition.
-/

theorem existential_sound (ha : ForcingFilter A)
    {i : Nat}
    (ready : Prepared T A (.someAt i f) v)
    (smaller : ∀ x ∈ T, FormulaTruth T A f (assign v i x))
    (h : ∃ p, A p ∧ forcesFormula T (.someAt i f) v p) :
    TrueAt T A (.someAt i f) v := by
  obtain ⟨p, hp, dense⟩ := h
  rw [forcesFormula] at dense
  rw [Prepared] at ready
  have d := (escape_test p (WitnessSet T i f v)).mpr dense
  have hit := (no_escape ha hp _).mp (ready.2 p d)
  obtain ⟨q, hq, x, hx, yes⟩ := hit
  apply (exists_read T A v i f).mpr
  exact ⟨x, hx, (smaller x hx).mp ⟨q, hq, yes⟩⟩

/-!
### 9.13  Recovering an existential witness

For the converse assume truth of the existential assertion
over the value domain. By Section 9.5 some name x in T gives
a true body under reassignment. Use the converse of formula
truth for this updated body. We obtain a condition p in the
filter forcing that body for x.

We claim that p already forces the existential assertion.
Given any q below p, the body for x persists to q by
Section 9.7. Hence q belongs to the witness set using x
itself. The reflexive bound makes q an adequate refinement
of q. This proves local density at p.

The argument did not require a separate hit on the witness
set. The evaluated assertion gave a single name at the start
of the proof and we retained that name throughout.
-/

theorem existential_truth {i : Nat}
    (smaller : ∀ x ∈ T, FormulaTruth T A f (assign v i x))
    (yes : TrueAt T A (.someAt i f) v) :
    ∃ p, A p ∧ forcesFormula T (.someAt i f) v p := by
  obtain ⟨x, hx, y⟩ := (exists_read T A v i f).mp yes
  obtain ⟨p, hp, h⟩ := (smaller x hx).mpr y
  refine ⟨p, hp, ?_⟩
  rw [forcesFormula]
  intro q hq
  have k := formula_persistent T f (assign v i x) h hq
  exact ⟨q, ⟨x, hx, k⟩, le_rfl⟩

/-!
### 9.14  Truth for a prepared formula

**Theorem.** Suppose T is closed under children, A is generic
for its atomic tests and the assignment takes values in T.
For each formula for which A is prepared at that assignment,
truth under evaluation is equivalent to having a forcing
witness in A.

**Proof.** Induct on the formula keeping the assignment
arbitrary. Use Section 8.31 at its two assigned names for
each atomic case. A conjunction gives preparation for both
parts. Apply the two induction hypotheses and Section 9.10.
For a negation pass preparation down to the body and use the
decision hit in Section 9.11.

For a binder update the assignment with any x in T.
Section 9.4 gives admissibility and preparation gives the
body hypothesis there. Apply the induction hypothesis at
each of these assignments. Section 9.12 gives soundness and
Section 9.13 recovers a forcing witness.
-/

theorem formula_truth (closed : ClosedNames T)
    (gen : RelativeGeneric A (AtomicTests T))
    (hv : OnDomain T v) (ready : Prepared T A f v) :
    FormulaTruth T A f v := by
  induction f generalizing v with
  | member i j =>
    exact (atomic_truth closed gen (hv i) (hv j)).1
  | equal i j =>
    exact (atomic_truth closed gen (hv i) (hv j)).2
  | both f g ih ik =>
    rw [Prepared] at ready
    exact both_truth gen.1 (ih hv ready.1) (ik hv ready.2)
  | neg f ih =>
    rw [Prepared] at ready
    exact neg_truth gen.1 (ih hv ready.1) ready.2
  | someAt i f ih =>
    have step : ∀ x ∈ T, FormulaTruth T A f (assign v i x) := by
      intro x hx
      rw [Prepared] at ready
      exact ih (assign_domain hv i hx) (ready.1 x hx)
    exact ⟨existential_sound gen.1 ready step,
      existential_truth step⟩

/-!
### 9.15  How to schedule additional requests

There is a practical gap in Section 9.14. Where can we find
a prepared filter? We will build a schedule for one formula
and one assignment at a time. This avoids any assumption that
all assignments can be enumerated together.

Say a family B *visits* a list of tests K if it meets every
dense entry of K. If the index type is encodable, number the
tests by decoding a natural number. At an unused code place
the whole preorder. At a successful code take the corresponding
test.

Visiting this numbered schedule suffices for visiting K.
Fix an index i and use the scheduled implication at the
encoding of i. The decoding law returns i. After substituting
that identity both the density premise and the required hit
refer to the original entry K at i.
-/

def Visits (B : P → Prop) (K : I → Set P) : Prop :=
  ∀ i, DenseBelow (K i) → Meets B (K i)

def numbered [Encodable I] (K : I → Set P) (n : Nat) : Set P :=
  match Encodable.decode n with
  | none => Set.univ
  | some i => K i

theorem visits_numbered [Encodable I] {K : I → Set P}
    (h : Visits A (numbered K)) : Visits A K := by
  intro i
  have t := h (Encodable.encode i)
  simpa only [numbered, Encodable.encodek] using t

/-!
### 9.16  One schedule per formula

Suppose L indexes the chosen names and both the index type
and the preorder are encodable. Use a binder schedule with
two kinds of entries. A base condition selects the escape
test for the witness set. A name index and a natural number
select a request of the body at the assignment updated with
that name. The parameter sub denotes the schedule for the
body at any assignment.

Now construct a sequence recursively. Atomic formulas ask
only for the whole preorder here, since we will schedule
the atomic tests separately. For conjunction, number the
disjoint union of the two sequences. For negation put the
decision test first, then the sequence for its body.
For a binder number the two kinds of entries just described.

A disjoint union keeps track of which component supplied an
index. It places no requirement on whether two requests
happen to describe identical sets of conditions.
-/

def binderRequests (L : I → NameTree P) (i : Nat)
    (f : Formula) (v : Nat → NameTree P)
    (sub : (Nat → NameTree P) → Nat → Set P) :
    P ⊕ (I × Nat) → Set P
  | .inl p => EscapeSet p (WitnessSet (Set.range L) i f v)
  | .inr (j, n) => sub (assign v i (L j)) n

def formulaRoster [Encodable I] [Encodable P]
    (L : I → NameTree P) :
    Formula → (Nat → NameTree P) → Nat → Set P
  | .member _ _, _ => fun _ => Set.univ
  | .equal _ _, _ => fun _ => Set.univ
  | .both f g, v =>
    numbered (Sum.elim (formulaRoster L f v) (formulaRoster L g v))
  | .neg f, v => fun n =>
    match n with
    | 0 => decideTest (forcesFormula (Set.range L) f v)
    | k + 1 => formulaRoster L f v k
  | .someAt i f, v =>
    numbered (binderRequests L i f v (formulaRoster L f))

/-!
### 9.17  Exercise. Unpack a binder schedule

**Problem.** Prove that visiting a disjoint union of two
lists gives visits to both. Then show that visits to the
binder requests give preparation if the schedule for the
body works at every assignment.

**Difficulty.** ★★★★

**Conceptual hint.** One direction of the binder schedule
chooses a base. The other chooses both a name and a body
request number.

**Strategy.** Use the two canonical injections of the sum
type. For each requested name in the range of L expose an
index for it before invoking the body hypothesis.

**Solution.** Test the left injection on each index of the
first list and the right injection on each index of the
second. For the binder, write the requested name as L at j.
Apply the body hypothesis at the updated assignment. Each
number n is covered by the right injection of the pair j
and n. For the remaining escape tests use the left injection
of each base condition. This gives both preparation clauses.
-/

theorem visits_split {J : Type} {K : I → Set P} {H : J → Set P}
    (h : Visits A (Sum.elim K H)) : Visits A K ∧ Visits A H :=
  ⟨fun i => h (.inl i), fun j => h (.inr j)⟩

theorem binder_prepared (L : I → NameTree P) (i : Nat)
    (f : Formula) (v : Nat → NameTree P)
    (sub : (Nat → NameTree P) → Nat → Set P)
    (ih : ∀ w, Visits A (sub w) → Prepared (Set.range L) A f w)
    (h : Visits A (binderRequests L i f v sub)) :
    Prepared (Set.range L) A (.someAt i f) v := by
  rw [Prepared]
  constructor
  · rintro _ ⟨j, rfl⟩
    apply ih
    exact fun n => h (.inr (j, n))
  · exact fun p => h (.inl p)

/-!
### 9.18  Visits give preparation

Induct on the formula, keeping the assignment arbitrary.
The two atomic cases ask for no additional hits. For a
conjunction, recover visits to the combined unnumbered list
using Section 9.15. Split those visits by Section 9.17
and apply the two induction hypotheses to the two lists.

For a negation, every request of the body at n occurs at
the successor of n. The induction hypothesis gives preparation
for the body. The entry at zero is the decision test, which
is dense by Section 9.8. The implication for that entry
therefore supplies the required hit.

For a binder, remove the numbering with Section 9.15 and
apply the binder argument of Section 9.17. Its body premise
is exactly the induction hypothesis with the assignment
still arbitrary.
-/

theorem visits_prepare [Encodable I] [Encodable P]
    (L : I → NameTree P) (f : Formula) (v : Nat → NameTree P)
    (h : Visits A (formulaRoster L f v)) :
    Prepared (Set.range L) A f v := by
  induction f generalizing v with
  | member i j => trivial
  | equal i j => trivial
  | both f g ih ik =>
    rw [formulaRoster] at h
    obtain ⟨hf, hg⟩ := visits_split (visits_numbered h)
    rw [Prepared]
    exact ⟨ih _ hf, ik _ hg⟩
  | neg f ih =>
    rw [formulaRoster] at h
    rw [Prepared]
    exact ⟨ih _ (fun n => h (n+1)), h 0 (decide_dense _)⟩
  | someAt i f ih =>
    rw [formulaRoster] at h
    exact binder_prepared L i f v _ ih (visits_numbered h)

/-!
### 9.19  Existence through every base

For a specified domain, formula and assignment, write
ReadyThrough for the assertion that through every condition
there is an atomic generic filter also prepared for this
formula at this assignment. Suppose L lists the names and
the two encodings of Section 9.16 are available.

Given the base p, form the disjoint union of the atomic
roster and the sequence just constructed. The sum of their
encodable index types is encodable. Apply the screened
existence theorem from Chapter 4. We obtain a filter through
p visiting that combined list.

Split the visits. On the formula side Section 9.18 gives
preparation. On the atomic side Section 8.32 writes each
required test as a roster entry. Its visit implication gives
a hit whenever it is dense. These are all the promises
in ReadyThrough.
-/

def ReadyThrough (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) : Prop :=
  ∀ p : P, ∃ B, RelativeGeneric B (AtomicTests T) ∧
    Prepared T B f v ∧ B p

theorem supply_prepared [Encodable I] [Encodable P]
    (L : I → NameTree P) (f : Formula) (v : Nat → NameTree P) :
    ReadyThrough (Set.range L) f v := by
  intro p
  let K := Sum.elim (atomicRoster L) (formulaRoster L f v)
  obtain ⟨B, hb, hp, hits⟩ := generic_for_codes K p
  obtain ⟨atms, forms⟩ := visits_split (show Visits B K from hits)
  refine ⟨B, ⟨hb, ?_⟩, visits_prepare L f v forms, hp⟩
  intro U hu
  rw [← roster_tests] at hu
  obtain ⟨j, rfl⟩ := hu
  exact atms j

/-!
### 9.20  Exercise. Two calculations with local density

**Problem.** Show that density of U below p and density of V
below each member of U imply density of V below p. Then show
that a persistent predicate refuted densely below p is
refuted at p.

**Difficulty.** ★★★

**Conceptual hint.** The first problem moves through an
intermediate condition. The second asks how an alleged
positive witness would behave along a refinement.

**Strategy.** For the first, apply the second density statement
to the intermediate condition itself. For the second, transfer
the alleged positive assertion to a refuting condition.

**Solution.** From r below p pass to q in U below r and then
to w in V below q. Transitivity places w below r. For
refutation, suppose F holds at r below p. Choose q below r
refuting F by density. Persistence gives F at q. Refutation
at q contradicts this using reflexivity.
-/

theorem local_compose {U V : Set P}
    (d : LocalDense p U) (h : ∀ q ∈ U, LocalDense q V) :
    LocalDense p V := by
  intro r hr
  obtain ⟨q, hq, qr⟩ := d r hr
  obtain ⟨w, hw, wq⟩ := h q hq q le_rfl
  exact ⟨w, hw, le_trans wq qr⟩

theorem refutation_closed {F : P → Prop}
    (stable : ∀ q r, F q → r ≤ q → F r)
    (d : LocalDense p {q | Refutes q F}) : Refutes p F := by
  intro r hr yes
  obtain ⟨q, no, qr⟩ := d r hr
  exact no q le_rfl (stable r q yes qr)

/-!
### 9.21  Closure under dense forcing

If conditions forcing a formula are dense below p, then p
forces the formula. Induct on the formula. Sections 8.10
and 8.11 supply the two atomic cases.

For a conjunction, every requested refinement can be met
by a condition forcing both parts. Project its first proof
to obtain density for the first part. Project its second
proof to obtain density for the second. The two induction
hypotheses give both parts at p.

For negation the hypothesis supplies densely many refutations
of the inner forcing predicate. That predicate persists by
Section 9.7. Apply the second calculation of Section 9.20.
For a binder the hypothesis supplies densely many conditions
below which the witness set is locally dense. Apply the
first calculation of Section 9.20. The resulting density
of the witness set below p is exactly the existential
forcing clause.
-/

theorem formula_closure (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) (p : P)
    (d : LocalDense p {q | forcesFormula T f v q}) :
    forcesFormula T f v p := by
  induction f with
  | member i j => exact mem_closure d
  | equal i j => exact eq_closure d
  | both f g ih ik =>
    rw [forcesFormula]
    constructor
    · apply ih
      intro r hr
      obtain ⟨q, h, hq⟩ := d r hr
      exact ⟨q, h.1, hq⟩
    · apply ik
      intro r hr
      obtain ⟨q, h, hq⟩ := d r hr
      exact ⟨q, h.2, hq⟩
  | neg f ih =>
    rw [forcesFormula]
    exact refutation_closed
      (fun _ _ h e => formula_persistent T f v h e) d
  | someAt i f ih =>
    rw [forcesFormula]
    exact local_compose d (fun _ h => h)

/-!
### 9.22  A semantic criterion for formulas

**Theorem.** Suppose the collection is closed under children,
the assignment is admissible and ReadyThrough holds for
this formula and assignment. Then p forces the formula
exactly when it is true in every atomic generic filter
through p prepared for that formula and assignment.

**Proof.** In the forward direction use p as the witness
in Section 9.14. For the converse use Section 9.21. Fix
q below p and choose a prepared generic filter through q.
It contains p by weakening. The hypothesis gives truth
there, so Section 9.14 supplies a condition r in that
filter forcing the formula.

Choose a common strengthening u of q and r in the filter.
By Section 9.7 it inherits the assertion at r. Its bound
by q supplies the required local density witness. The domain
throughout this proof is the set of values of the specified
collection of names. A model-theoretic application must
justify its own domain and closure assumptions.
-/

theorem formula_semantics (closed : ClosedNames T)
    (hv : OnDomain T v) (supply : ReadyThrough T f v) (p : P) :
    forcesFormula T f v p ↔
      ∀ B, RelativeGeneric B (AtomicTests T) →
        Prepared T B f v → B p → TrueAt T B f v := by
  constructor
  · intro h B gen ready hp
    exact (formula_truth closed gen hv ready).mp ⟨p, hp, h⟩
  · intro h
    apply formula_closure
    intro q hq
    obtain ⟨B, gen, ready, bq⟩ := supply q
    have bp := gen.1.2.1 p q bq hq
    have truth := h B gen ready bp
    obtain ⟨r, br, fr⟩ :=
      (formula_truth closed gen hv ready).mpr truth
    obtain ⟨u, _, uq, ur⟩ := gen.1.2.2 q r bq br
    exact ⟨u, formula_persistent T f v fr ur, uq⟩

/-!
### 9.23  Which variables can be read?

The order of choices in Section 9.19 matters. We supplied a
filter after choosing a particular formula and assignment.
To use the same filter throughout an argument we now put
these choices after the choice of filter. The obstacle is
the assignment, an entire sequence of names. The formula
reads only part of it.

An occurrence of k is *free* if no binder for k encloses
it. At an atom either displayed position counts. Take the
union at a conjunction, leave the test unchanged at negation
and remove i at a binder for i. Assignments *agree for a
formula* if they coincide at every free index.

Return to the question in Section 9.1. Its two atoms
mention zero, but the outer binder removes both occurrences.
The remaining indices are one and two. Indeed the free test
requires an index different from zero that is either zero
or one in the first atom, or zero or two in the second.
Eliminating the two zero cases gives the claimed list.
Conversely one and two pass the test by the respective atom.
-/

def Free (k : Nat) : Formula → Prop
  | .member i j => k = i ∨ k = j
  | .equal i j => k = i ∨ k = j
  | .both f g => Free k f ∨ Free k g
  | .neg f => Free k f
  | .someAt i f => k ≠ i ∧ Free k f

def Agrees (f : Formula) (a b : Nat → Y) : Prop :=
  ∀ k, Free k f → a k = b k

theorem example_free (k : Nat) :
    Free k exampleFormula ↔ k = 1 ∨ k = 2 := by
  simp only [exampleFormula, Free]
  constructor
  · rintro ⟨hne, (h | h) | (h | h)⟩
    · exact False.elim (hne h)
    · exact Or.inl h
    · exact False.elim (hne h)
    · exact Or.inr h
  · rintro (rfl | rfl) <;> simp

/-!
### 9.24  Exercise. Agreement below a binder

**Problem.** Suppose two assignments agree for an existential
formula binding i. Prove agreement for the body when the
same object replaces both entries at i. Also project
agreement for a conjunction to each conjunct.

**Difficulty.** ★★

**Conceptual hint.** Before insertion the assignments can
differ at the new variable even if it occurs in the body.

**Strategy.** Split a free index of the body according to
whether it equals i. For the conjunction, insert each free
index into the appropriate side of the union.

**Solution.** At i both entries now return the inserted
object. At any other free index k of the body, the inequality
with i makes k free in the entire existential formula. Use
the original agreement there, since insertion left both
entries unchanged. For the first conjunct a free occurrence
gives the left alternative in the free test for the whole
formula. Use the right alternative for the second. Each
application of the original agreement now has its required
hypothesis.
-/

theorem agree_under {a b : Nat → Y} {i : Nat}
    (h : Agrees (.someAt i f) a b) (x : Y) :
    Agrees f (assign a i x) (assign b i x) := by
  intro k hk
  by_cases e : k = i
  · subst k
    rw [assigned, assigned]
  · rw [unassigned _ _ e, unassigned _ _ e]
    exact h k ⟨e, hk⟩

theorem agree_parts {a b : Nat → Y}
    (h : Agrees (.both f g) a b) :
    Agrees f a b ∧ Agrees g a b :=
  ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩

/-!
### 9.25  Locality of evaluation

**Theorem.** Two assignments agreeing for a formula give
equivalent evaluations over the same domain D of sets. The
entries outside the domain need no special treatment. The
domain constrains which witnesses a binder may introduce.

**Proof.** Induct on the formula, keeping both assignments
arbitrary. For an atom its two indices are free. Rewrite
both arguments of membership or equality using agreement.
The resulting comparisons are identical.

For a conjunction, Section 9.24 gives the two agreements.
Apply induction to both. The resulting equivalences
transport the two components of a proof in either direction.
Negation preserves the equivalence because a refutation on
one side can be applied after transporting a proof from the
other.

At a binder compare the two searches using the very same
candidate x in D. By Section 9.24 the reassigned functions
agree for the body, so induction gives equivalent tests for
x. In either direction keep the witness and its domain
membership, and transport the body proof. This reasoning
also covers an empty search domain.
-/

theorem evaluation_agrees (D : Set ZFSet.{0})
    {a b : Nat → ZFSet.{0}} (h : Agrees f a b) :
    evaluateFormula D f a ↔ evaluateFormula D f b := by
  induction f generalizing a b with
  | member i j =>
    rw [evaluateFormula, evaluateFormula, h i (Or.inl rfl),
      h j (Or.inr rfl)]
  | equal i j =>
    rw [evaluateFormula, evaluateFormula, h i (Or.inl rfl),
      h j (Or.inr rfl)]
  | both f g ih ik =>
    obtain ⟨u, w⟩ := agree_parts h
    exact and_congr (ih u) (ik w)
  | neg f ih =>
    exact not_congr (ih h)
  | someAt i f ih =>
    rw [evaluateFormula, evaluateFormula]
    exact exists_congr fun x => and_congr_right fun _ =>
      ih (agree_under h x)

/-!
### 9.26  Locality of forcing

**Theorem.** Fix the collection of names. Agreement on the
free indices preserves forcing at every condition.

**Proof.** Induct with the condition and assignments
arbitrary. The atomic cases again rewrite the two names.
For conjunction project agreement and transport each
forced conjunct. At negation inspect every stronger q. By
induction the two inner forcing assertions at q are
equivalent. Each refusal therefore gives the other.

The binder needs equality of two witness sets. To check a
condition q for membership in either set, keep the same
name x in the collection and compare the two forced bodies
at q. Section 9.24 gives agreement after insertion. Induction
identifies the tests. Extensionality gives equality of the
sets, so their local density at the original condition is
the same. This argument uses neither genericity nor closure
under children.
-/

theorem forcing_agrees (T : Set (NameTree P))
    {w : Nat → NameTree P} (h : Agrees f v w) (p : P) :
    forcesFormula T f v p ↔ forcesFormula T f w p := by
  induction f generalizing v w p with
  | member i j =>
    rw [forcesFormula, forcesFormula, h i (Or.inl rfl),
      h j (Or.inr rfl)]
  | equal i j =>
    rw [forcesFormula, forcesFormula, h i (Or.inl rfl),
      h j (Or.inr rfl)]
  | both f g ih ik =>
    obtain ⟨u, z⟩ := agree_parts h
    exact and_congr (ih u p) (ik z p)
  | neg f ih =>
    rw [forcesFormula, forcesFormula, Refutes, Refutes]
    exact forall_congr' fun q =>
      imp_congr_right fun _ => not_congr (ih h q)
  | someAt i f ih =>
    rw [forcesFormula, forcesFormula]
    have eq : WitnessSet T i f v = WitnessSet T i f w := by
      ext q
      exact exists_congr fun x => and_congr_right fun _ =>
        ih (agree_under h x) q
    exact iff_of_eq (congrArg (LocalDense p) eq)

/-!
### 9.27  Transporting a truth equivalence

Suppose a single filter A already satisfies the equivalence
in Section 9.10 at assignment w. Let v agree with w for the
formula. Then the same filter satisfies the equivalence
at v.

Start with the assertion that some p in A forces the formula
at v. By Section 9.26 we may keep p and its membership in A
while passing between the two forcing assertions. Apply
the known equivalence at w. We have reached evaluation at
the assignment sending k to the value of w at k under A.

On every free index, equal names have equal values by
application of the valuation function. Thus the two
assignments of values agree for the formula. Section 9.25
transports the evaluation back to v over the unchanged
domain. Each step is reversible.

The argument transfers a conclusion. It never has to
identify the two lists of requests that would be used to
build a prepared filter from scratch.
-/

theorem truth_agrees {w : Nat → NameTree P}
    (h : Agrees f v w) (known : FormulaTruth T A f w) :
    FormulaTruth T A f v := by
  have he : Agrees f (value A ∘ v) (value A ∘ w) :=
    fun k hk => congrArg (value A) (h k hk)
  have cond : (∃ p, A p ∧ forcesFormula T f v p) ↔
      ∃ p, A p ∧ forcesFormula T f w p :=
    exists_congr fun p => and_congr_right fun _ =>
      forcing_agrees T h p
  exact cond.trans (known.trans (evaluation_agrees _ he).symm)

/-!
### 9.28  Exercise. An invisible and a visible change

**Problem.** Change the old entry at a variable bound by an
outer existential quantifier. Show that forcing is unchanged.
Then exhibit a free entry whose change reverses a membership
test at a given condition p.

**Difficulty.** ★★★

**Conceptual hint.** A bound occurrence reads an inserted
value. An atomic occurrence can read an old one.

**Strategy.** Start the atomic test with leaves at all
indices and replace just the target by an active gate.

**Solution.** Each index free in the existential formula
differs from the changed index. The assignments agree
there by Section 9.2. Apply Section 9.26. For the test of
membership of zero in one, the initial target is a leaf.
Section 8.13 excludes forced membership. Put a gate labelled
p over a leaf at index one. Index zero still gives the leaf.
The gate is active at p by reflexivity. Section 8.14 reduces
the new comparison to forced equality of a leaf with itself,
which holds by Section 8.12. The atomic calculation makes
sense for any T because no quantifier searches T here.
-/

theorem shadow_forcing (T : Set (NameTree P))
    (v : Nat → NameTree P) (i : Nat) (t : NameTree P)
    (f : Formula) (p : P) :
    forcesFormula T (.someAt i f) (assign v i t) p ↔
      forcesFormula T (.someAt i f) v p :=
  forcing_agrees T (f := .someAt i f)
    (fun _ hk => unassigned v t hk.1) p

theorem free_matters (p : P) (T : Set (NameTree P)) :
    let a := fun _ : Nat => leaf P
    let b := assign a 1 (gate p (leaf P))
    ¬ forcesFormula T (.member 0 1) a p ∧
      forcesFormula T (.member 0 1) b p := by
  dsimp only
  rw [forcesFormula, forcesFormula, assigned,
    unassigned _ _ (by decide : 0 ≠ 1)]
  exact ⟨empty_target p _, (gate_mem_iff p p _ _ le_rfl).mpr
    (forced_refl _ p)⟩

/-!
### 9.29  A finite bound on the indices

Define the *width* of an atom to be one plus the larger of
its two indices. Take the maximum at conjunction. Pass the
width through both negation and binding unchanged. The bound
can keep indices that were removed by binding. We want an
upper bound, without any requirement of minimality.

**Lemma.** Each free index is strictly below the width.

**Proof.** For either kind of atom the index equals one of
the displayed indices, so it is at most their maximum and
strictly below its successor. At conjunction a free occurrence
belongs to one of the two parts. Apply induction there and
use the corresponding inequality with the maximum. At
negation use exactly the same bound. At a binder discard
the inequality with the bound variable and apply induction
to the remaining fact that the index is free in the body.
-/

def width : Formula → Nat
  | .member i j => max i j + 1
  | .equal i j => max i j + 1
  | .both f g => max (width f) (width g)
  | .neg f => width f
  | .someAt _ f => width f

theorem free_lt {k : Nat} (h : Free k f) : k < width f := by
  induction f with
  | member i j | equal i j =>
    rw [Free] at h
    rw [width]
    rcases h with rfl | rfl
    · exact Nat.lt_succ_of_le (le_max_left _ _)
    · exact Nat.lt_succ_of_le (le_max_right _ _)
  | both f g ih ik =>
    rw [Free] at h
    rw [width]
    rcases h with u | z
    · exact lt_of_lt_of_le (ih u) (le_max_left _ _)
    · exact lt_of_lt_of_le (ik z) (le_max_right _ _)
  | neg f ih => exact ih h
  | someAt i f ih => exact ih h.2

/-!
### 9.30  Recording a finite part of an assignment

Take an indexed family L and a default index d. A list of
indices determines an infinite assignment. Read its first
index at zero and the tail at successive positions. Upon
exhausting the list return d forever. Apply L to the result.

**Lemma.** For any prescribed length n, the first n entries
of an assignment in the range of L can be reproduced this
way.

**Proof.** Induct on n with the assignment arbitrary. An
empty list suffices for length zero, since there is no
natural number strictly below zero. For length n plus one,
choose an index i representing the zeroth entry. Apply
induction to the shifted assignment whose entry k is the
original entry at k plus one. It still takes values in the
range. Prepend i to the resulting list.

The new list gives the required entry at zero by the choice
of i. At a successor position below the new bound, the
predecessor lies below n and lookup uses the tail. The
induction hypothesis therefore supplies exactly the
required equality.
-/

def pad (d : I) : List I → Nat → I
  | [], _ => d
  | i :: _, 0 => i
  | _ :: is, n + 1 => pad d is n

theorem cover_prefix (L : I → Y) (d : I) (n : Nat)
    (v : Nat → Y) (h : ∀ i, v i ∈ Set.range L) :
    ∃ xs : List I, ∀ k < n, v k = L (pad d xs k) := by
  induction n generalizing v with
  | zero =>
    exact ⟨[], fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := h 0
    obtain ⟨xs, hx⟩ := ih (fun k => v (k+1)) (fun k => h (k+1))
    refine ⟨i :: xs, ?_⟩
    intro k hk
    cases k with
    | zero => exact hi.symm
    | succ k => exact hx k (Nat.lt_of_succ_lt_succ hk)

/-!
### 9.31  Exercise. A finite representative

**Problem.** Given a formula and an admissible assignment
in the range of L, produce a list representing the assignment
on all free indices. Check the effect of the default on a
two-entry list and compute the width of the opening formula.

**Difficulty.** ★★★

**Conceptual hint.** A bound larger than necessary causes
no problem if every free occurrence lies below it.

**Strategy.** Apply Section 9.30 with the width in place
of n. For the calculation take indices eight and three.

**Solution.** Obtain a list matching the assignment below
the width. A free index lies there by Section 9.29. The
matching equality proves agreement, as required. For the
list beginning with eight and ending with three, index one
discards the first entry and reads three. Index two discards
both and returns the default. In the opening formula the
two widths are two and three. Their maximum is three and
the binder leaves it unchanged. Consequently the second
free parameter at index two really does reach the default
in this short representation. To match arbitrary parameters
use the length-three bound in the construction.
-/

omit [Preorder P] in
theorem represent_assignment (L : I → NameTree P) (d : I)
    (f : Formula) (h : OnDomain (Set.range L) v) :
    ∃ xs : List I, Agrees f v (L ∘ pad d xs) := by
  obtain ⟨xs, hx⟩ := cover_prefix L d (width f) v h
  exact ⟨xs, fun k hk => hx k (free_lt hk)⟩

theorem pad_example (d : Nat) :
    pad d [8, 3] 1 = 3 ∧ pad d [8, 3] 2 = d ∧
      width exampleFormula = 3 :=
  ⟨rfl, rfl, rfl⟩

/-!
### 9.32  A list of instructions for a formula

We now need an external indexing of the formulas themselves.
A *token* is a triple of natural numbers. The first number
selects an operation. Read a script from right to left,
maintaining a list of formulas with its top at the front.

Zero pushes a membership atom, one an equality atom, using
the remaining two numbers as indices. Two takes the top two
entries in order and replaces them by their conjunction.
Three negates the top entry. Four binds the index in the
second field of the token in the top entry. Ignore unknown
operations and instructions missing operands.

To write a script for a compound formula, place its operation
first, followed by the script for its body or by the two
scripts in left to right order. The right script of a
conjunction runs first. This order will leave the left
operand above the right when the operation is executed.
Unused fields in our own scripts are zero.
-/

abbrev Token := Nat × Nat × Nat

def assemble : Token → List Formula → List Formula
  | (0, i, j), s => .member i j :: s
  | (1, i, j), s => .equal i j :: s
  | (2, _, _), f :: g :: s => .both f g :: s
  | (3, _, _), f :: s => .neg f :: s
  | (4, i, _), f :: s => .someAt i f :: s
  | _, s => s

def script : Formula → List Token
  | .member i j => [(0, i, j)]
  | .equal i j => [(1, i, j)]
  | .both f g => (2, 0, 0) :: (script f ++ script g)
  | .neg f => (3, 0, 0) :: script f
  | .someAt i f => (4, i, 0) :: script f

/-!
### 9.33  Why the decoder works

**Theorem.** Running the script of f on any initial stack
leaves f on top of that very stack.

**Proof.** Induct on f. An atom pushes itself. For a
conjunction the right fold over a concatenation first
processes the second script and then the first. Induction
for the second script puts the right operand on the stack.
Use induction for the first script with this enlarged
stack. The conjunction instruction now consumes the two
new entries in order and pushes the required expression.
For negation and binding the body script leaves exactly
one new entry, which the first token transforms as required.

A decoder can therefore start on the empty stack and read
the first result, using equality of variable zero with
itself if the result list is empty. On a script we wrote,
the stack theorem gives a singleton with the original
formula on top. The default is never used in this case.
The stronger statement about arbitrary stacks was needed
even though the final decoder always starts with none.
-/

theorem script_stack (f : Formula) (s : List Formula) :
    (script f).foldr assemble s = f :: s := by
  induction f generalizing s with
  | member i j | equal i j => rfl
  | both f g ih ik =>
    rw [script, List.foldr_cons, List.foldr_append, ik, ih]
    rfl
  | neg f ih =>
    rw [script, List.foldr_cons, ih]
    rfl
  | someAt i f ih =>
    rw [script, List.foldr_cons, ih]
    rfl

def parseScript (ts : List Token) : Formula :=
  (ts.foldr assemble []).headD (.equal 0 0)

theorem parse_script (f : Formula) : parseScript (script f) = f := by
  rw [parseScript, script_stack]
  rfl

/-!
### 9.34  Exercise. Two ways to read the same result

**Problem.** Write out the script for the formula of
Section 9.1. Give distinct token lists with the same decoded
formula. Can two different formulas produce identical
scripts under our encoder?

**Difficulty.** ★★★

**Conceptual hint.** The decoder has a default for the empty
stack and an instruction may lack operands.

**Strategy.** Try a conjunction instruction by itself.
For the encoder question apply the decoder to an equality
of scripts.

**Solution.** Write the binder of zero, conjunction,
membership of zero in one, negation, and equality of zero
with two. The five triples are displayed below. On an empty
stack a lone conjunction instruction cannot consume any
operands and leaves the stack empty. It gives the same
default as the empty script, although a nonempty list differs
from the empty list. On the other hand, equal scripts give
equal decoded results. Section 9.33 reduces those results
to the original two formulas, proving that the encoder is
injective.
-/

theorem sample_script :
    script exampleFormula =
      [(4, 0, 0), (2, 0, 0), (0, 0, 1), (3, 0, 0), (1, 0, 2)] ∧
    parseScript [(2, 0, 0)] = parseScript [] ∧
    ([(2, 0, 0)] : List Token) ≠ [] :=
  ⟨rfl, rfl, List.cons_ne_nil _ _⟩

theorem script_injective : Function.Injective script := by
  intro f g h
  have e := congrArg parseScript h
  rw [parse_script, parse_script] at e
  exact e

/-!
### 9.35  Scheduling every finite question

Fix the family L, an index d and external encodings of the
index and condition types. One query now consists of a token
list, a list of indices and a natural number n. Decode the
first list to a formula. Use the second to construct a
padded assignment as in Section 9.30. Return entry n of the
schedule from Section 9.16 for this pair.

Suppose a filter visits these queries, meaning that it hits
every dense entry. Fix any formula f and list of indices.
For each n use the query with the script of f, the chosen
list and n. Section 9.33 reduces the decoded formula to f.
The resulting visit condition at n is precisely the one for
the desired schedule. Applying Section 9.18 gives preparation
at the padded assignment.

Repeated queries and scripts that use the default do not
interfere with this proof. Every intended entry has an
explicit index in the larger family.
-/

abbrev Query (I : Type) := List Token × List I × Nat

def allRequests [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I) (q : Query I) : Set P :=
  formulaRoster L (parseScript q.1) (L ∘ pad d q.2.1) q.2.2

theorem all_prepared [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I)
    (h : Visits A (allRequests L d)) (f : Formula) (xs : List I) :
    Prepared (Set.range L) A f (L ∘ pad d xs) := by
  apply visits_prepare
  intro n
  have hit := h (script f, xs, n)
  simp only [allRequests, parse_script] at hit
  exact hit

/-!
### 9.36  One filter, all assignments

Call the truth equivalence *uniform* for a filter if it
holds for every formula at every admissible assignment.
Assume closure of the range of L under children, atomic
genericity for the filter and visits to the requests of
Section 9.35. We keep the external encodings and default
index used there. Then truth is uniform for this filter.

Fix an arbitrary formula and admissible assignment. By
Section 9.31 choose a list whose padded assignment agrees
for the formula. Each of its entries is admissible, with
the padded index itself as witness. Section 9.35 gives
preparation for this particular representative. Together
with closure, atomic genericity and admissibility this
allows us to apply Section 9.14.

We have obtained the equivalence at the representative.
Section 9.27 transports it to the original assignment. The
representative may depend on the chosen formula. The filter
has stayed fixed throughout the argument.
-/

def UniformTruth (T : Set (NameTree P)) (B : P → Prop) : Prop :=
  ∀ (f : Formula) (v : Nat → NameTree P), OnDomain T v →
    FormulaTruth T B f v

theorem uniform_of_visits [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I)
    (closed : ClosedNames (Set.range L))
    (gen : RelativeGeneric A (AtomicTests (Set.range L)))
    (h : Visits A (allRequests L d)) :
    UniformTruth (Set.range L) A := by
  intro f v hv
  obtain ⟨xs, eq⟩ := represent_assignment L d f hv
  have adm : OnDomain (Set.range L) (L ∘ pad d xs) :=
    fun k => ⟨pad d xs k, rfl⟩
  apply truth_agrees eq
  exact formula_truth closed gen adm (all_prepared L d h f xs)

/-!
### 9.37  A simultaneous existence theorem

**Theorem.** Suppose L lists a collection closed under
children, with a specified default index. Assume external
encodings of its index type and the preorder of conditions.
Through every condition there is an atomic generic filter
for this collection with uniform truth.

**Proof.** Combine the atomic requests from Section 8.32
and the family of Section 9.35 using a disjoint sum of
indices. The second index type uses only finite lists,
triples and natural numbers. Mathlib supplies encodings of
lists and products from encodings of their entries. The
sum is therefore eligible for Section 4.7.

Start at the prescribed condition. Section 4.7 gives a
filter containing it and visiting the combined family.
Project the visits by Section 9.17. Each atomic test is
represented in the first list by Section 8.32, giving
atomic genericity. The second projection gives uniform
truth by Section 9.36. The quantifiers now put the choice
of filter before the formula and the assignment.
-/

def UniformSupply (T : Set (NameTree P)) : Prop :=
  ∀ p : P, ∃ B, RelativeGeneric B (AtomicTests T) ∧
    UniformTruth T B ∧ B p

theorem uniform_supply [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I)
    (closed : ClosedNames (Set.range L)) :
    UniformSupply (Set.range L) := by
  intro p
  let K := Sum.elim (atomicRoster L) (allRequests L d)
  obtain ⟨B, hb, hp, hits⟩ := generic_for_codes K p
  obtain ⟨atms, forms⟩ := visits_split (show Visits B K from hits)
  have gen : RelativeGeneric B (AtomicTests (Set.range L)) := by
    refine ⟨hb, ?_⟩
    intro U hu
    rw [← roster_tests] at hu
    obtain ⟨j, rfl⟩ := hu
    exact atms j
  exact ⟨B, gen, uniform_of_visits L d closed gen forms, hp⟩

/-!
### 9.38  Exercise. Keeping the class of filters fixed

**Problem.** This section asks for a criterion independent
of a changing list of formulas. Given uniform supply as
in Section 9.37 and an admissible assignment, prove that p
forces f exactly when f holds in every uniformly truthful
atomic generic filter through p.

**Difficulty.** ★★★★★

**Conceptual hint.** The filter chosen for a stronger
condition still contains p.

**Strategy.** Use density closure for the reverse direction
and combine two members of the same filter.

**Solution.** If p forces f, take p as the witness in the
uniform equivalence for any of the stated filters. Conversely
fix q below p. Choose such a filter through q. It contains
p by weakening, so evaluation gives truth there. Uniform
truth produces r in this filter forcing f. Directedness
gives a common strengthening u of q and r in the filter.
By Section 9.7 it inherits forcing from r. This supplies
density below p, and Section 9.21 finishes the proof.
-/

theorem uniform_semantics (supply : UniformSupply T)
    (hv : OnDomain T v) (f : Formula) (p : P) :
    forcesFormula T f v p ↔
      ∀ B, RelativeGeneric B (AtomicTests T) →
        UniformTruth T B → B p → TrueAt T B f v := by
  constructor
  · intro h B _ truth hp
    exact (truth f v hv).mp ⟨p, hp, h⟩
  · intro h
    apply formula_closure
    intro q hq
    obtain ⟨B, gen, truth, bq⟩ := supply q
    have result := h B gen truth (gen.1.2.1 p q bq hq)
    obtain ⟨r, br, fr⟩ := (truth f v hv).mpr result
    obtain ⟨u, _, uq, ur⟩ := gen.1.2.2 q r bq br
    exact ⟨u, formula_persistent T f v fr ur, uq⟩

/-!
### 9.39  Disjunction as an abbreviation

We often want to reason about alternatives, implications
and universal statements without adding primitive clauses
to every induction. Write the disjunction of f and g as
the negation of the conjunction of their negations. Express
implication by denying that f holds while g fails. Finally write a universal assertion
as the denial of an existential counterexample.

First check the reading of disjunction under evaluation.
Suppose the two negations cannot both hold. If f holds we
are done. Otherwise a denial of g would supply the forbidden
pair. By classical contradiction g holds. Conversely a
proof of either f or g contradicts its corresponding denial
in that pair.

This is a calculation with truth in a fixed structure.
Section 9.44 will ask the corresponding question about a
condition. Keep track of which step here used a case split
on truth at that structure.
-/

def eitherF (f g : Formula) : Formula :=
  .neg (.both (.neg f) (.neg g))

def arrowF (f g : Formula) : Formula :=
  .neg (.both f (.neg g))

def everyF (i : Nat) (f : Formula) : Formula :=
  .neg (.someAt i (.neg f))

theorem either_read (D : Set ZFSet.{0}) (a : Nat → ZFSet.{0}) :
    evaluateFormula D (eitherF f g) a ↔
      evaluateFormula D f a ∨ evaluateFormula D g a := by
  change (¬ (¬ evaluateFormula D f a ∧ ¬ evaluateFormula D g a)) ↔ _
  constructor
  · intro h
    by_cases u : evaluateFormula D f a
    · exact Or.inl u
    · exact Or.inr (Classical.byContradiction fun z => h ⟨u, z⟩)
  · rintro (u | z) h
    · exact h.1 u
    · exact h.2 z

/-!
### 9.40  Exercise. Reading implication and universality

**Problem.** Prove the intended evaluation clauses for
the last two abbreviations of Section 9.39, including the
domain restriction on universal quantification.

**Difficulty.** ★★★

**Conceptual hint.** Determine what would make a proposed
conclusion false.

**Strategy.** For implication fix a proof of the antecedent.
For universality fix a candidate and its membership in D.

**Solution.** Given the denial of a true antecedent paired
with a false consequent, suppose the antecedent holds.
Denying the consequent supplies the forbidden pair, so the
consequent follows classically. Conversely a function taking
the antecedent to the consequent contradicts the negative
component of any such pair.

For the universal assertion, fix x in D. Failure of the body
at the assignment updated with x would make x a witness to
the excluded existential statement. Classical contradiction
gives the body. Conversely an existential counterexample
comes with a member of D. Apply the universal hypothesis to
that very member to obtain a contradiction.
-/

theorem arrow_read (D : Set ZFSet.{0}) (a : Nat → ZFSet.{0}) :
    evaluateFormula D (arrowF f g) a ↔
      (evaluateFormula D f a → evaluateFormula D g a) := by
  change (¬ (evaluateFormula D f a ∧ ¬ evaluateFormula D g a)) ↔ _
  constructor
  · intro no y
    exact Classical.byContradiction fun n => no ⟨y, n⟩
  · exact fun h k => k.2 (h k.1)

theorem every_read (D : Set ZFSet.{0}) (a : Nat → ZFSet.{0})
    (i : Nat) :
    evaluateFormula D (everyF i f) a ↔
      ∀ x ∈ D, evaluateFormula D f (assign a i x) := by
  rw [everyF, evaluateFormula, evaluateFormula]
  constructor
  · intro no x hx
    exact Classical.byContradiction fun n => no ⟨x, hx, n⟩
  · rintro h ⟨x, hx, n⟩
    exact n (h x hx)

/-!
### 9.41  Double negation at a condition

**Lemma.** For every assignment and every collection of
names, forcing a double negation is equivalent to forcing
the original formula.

**Proof.** Suppose p forces the double negation. For each
q below p ask whether some r below q forces the formula.
If one does, use r. If none does, q forces the negation
of the formula. This contradicts the hypothesis at p
applied to q. We have established local density below p.
Section 9.21 converts it to forcing at p.

For the converse suppose p forces the formula. Take any q
below p. By persistence q forces the formula too. A forced
negation at q would forbid exactly this instance, since
q strengthens itself. Thus p forces the double negation.

The first direction passes through density closure. Merely
finding one refinement that forces the formula would not
justify a conclusion at p.
-/

theorem force_double_neg (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T (.neg (.neg f)) v p ↔
      forcesFormula T f v p := by
  constructor
  · intro h
    apply formula_closure
    intro q hq
    by_cases yes : ∃ r, r ≤ q ∧ forcesFormula T f v r
    · obtain ⟨r, hr, u⟩ := yes
      exact ⟨r, u, hr⟩
    · have refuse : Refutes q (forcesFormula T f v) :=
        fun r hr u => yes ⟨r, hr, u⟩
      exact False.elim (h q hq refuse)
  · intro h q hq no
    exact no q le_rfl (formula_persistent T f v h hq)

/-!
### 9.42  The scope of implication

At p the implication from f to g is forced exactly when
every q below p that forces f also forces g. We need the
universal quantifier over stronger conditions because the
antecedent may become available only later.

Suppose p forces the implication and q below p forces f.
To obtain g at q, use Section 9.41. Given r below q that
forces the negation of g, persistence carries f to r.
Together these two assertions violate the implication at
p since r also strengthens p. This proves the required
double negation at q.

Conversely, suppose the stated transfer holds below p.
A strengthening q violating the defining refusal would
force f and the negation of g. Apply the transfer to
obtain g at q. The forced negation excludes that proof
by reflexivity. Hence p forces the implication.
-/

theorem force_arrow (T : Set (NameTree P)) (f g : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T (arrowF f g) v p ↔
      ∀ q, q ≤ p → forcesFormula T f v q →
        forcesFormula T g v q := by
  constructor
  · intro h q hq y
    apply (force_double_neg T g v q).mp
    intro r hr n
    exact h r (le_trans hr hq)
      ⟨formula_persistent T f v y hr, n⟩
  · intro h q hq bad
    exact bad.2 q le_rfl (h q hq bad.1)

/-!
### 9.43  Universal forcing and individual names

Forcing a universal statement at p is equivalent to forcing
each instance at p, with the inserted name ranging over T.

Suppose p forces the universal statement. Fix x in T. To
force its instance, apply Section 9.41. If q below p forced
the negation of this instance, every r below q would inherit
the negation. Use r itself and x at each such step. This
gives local density of counterexample witnesses below q.
Consequently q forces an existential counterexample,
contrary to the universal assertion at p.

Conversely let p force every instance. If q below p forces
an existential counterexample, apply its density clause
to q itself. We obtain r below q and a name x in T whose
instance is negated at r. The instance forced at p for
this x persists to r, contradicting the negation there.
The argument does not require that T have a member before
the existential hypothesis supplies one.
-/

theorem force_every (T : Set (NameTree P)) (i : Nat) (f : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T (everyF i f) v p ↔
      ∀ x ∈ T, forcesFormula T f (assign v i x) p := by
  constructor
  · intro h x hx
    apply (force_double_neg _ _ _ _).mp
    intro q hq n
    apply h q hq
    intro r hr
    have no := formula_persistent T (.neg f) (assign v i x) n hr
    exact ⟨r, ⟨x, hx, no⟩, le_rfl⟩
  · intro all q hq bad
    obtain ⟨r, ⟨x, hx, no⟩, hr⟩ := bad q le_rfl
    have yes := formula_persistent T f (assign v i x)
      (all x hx) (le_trans hr hq)
    exact no r le_rfl yes

/-!
### 9.44  Exercise. What a forced alternative supplies

**Problem.** Characterize forcing the disjunction of f and
g at p by local density below p of conditions forcing at
least one of the two formulas.

**Difficulty.** ★★★★

**Conceptual hint.** A complete absence of either kind of
witness on a cone gives two refusals at its base.

**Strategy.** For the forward direction look below an
arbitrary q below p. For the reverse direction challenge
a proposed pair of refusals with a density witness.

**Solution.** Suppose the disjunction is forced. If some r
below q forces either part, take r. Otherwise any proof of
f at a refinement of q would supply the excluded alternative,
so q forces the negation of f. The same argument applies to
g. This contradicts the defining clause for the disjunction
at p. Conversely if q below p forces both negations, density
gives r below q forcing one part. The corresponding refusal
excludes this. No such q exists, as required.
-/

theorem force_either (T : Set (NameTree P)) (f g : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T (eitherF f g) v p ↔
      LocalDense p {q | forcesFormula T f v q ∨
        forcesFormula T g v q} := by
  constructor
  · intro h q hq
    by_cases e : ∃ r, r ≤ q ∧
        (forcesFormula T f v r ∨ forcesFormula T g v r)
    · obtain ⟨r, hr, side⟩ := e
      exact ⟨r, side, hr⟩
    · have nf : Refutes q (forcesFormula T f v) :=
        fun r hr y => e ⟨r, hr, Or.inl y⟩
      have ng : Refutes q (forcesFormula T g v) :=
        fun r hr y => e ⟨r, hr, Or.inr y⟩
      exact False.elim (h q hq ⟨nf, ng⟩)
  · intro d q hq no
    obtain ⟨r, side, hr⟩ := d q hq
    rcases side with y | z
    · exact no.1 r hr y
    · exact no.2 r hr z

/-!
### 9.45  A split below the base

Every condition forces the disjunction of f and its
negation. Indeed Section 9.8 gives, below every refinement,
a further condition forcing f or refuting it. That is exactly
the local density required by Section 9.44.

Now suppose a and b strengthen p but have no common
strengthening. Assign the leaf to zero and the gate with
label a over a leaf to every other index. Let f test
membership of variable zero in variable one. Neither f nor
its negation is forced at p.

If p forced f, Section 8.16 would make a reachable below p.
At the refinement b this would give a common strengthening
of b and a. If p forced the negation, its refusal would
apply at a. Yet at a the gate is active, so Section 8.14
reduces the membership test to forced equality of the leaf
with itself. Section 8.12 supplies that equality.
-/

theorem excluded_middle_forced (T : Set (NameTree P)) (f : Formula)
    (v : Nat → NameTree P) (p : P) :
    forcesFormula T (eitherF f (.neg f)) v p := by
  apply (force_either _ _ _ _ _).mpr
  intro q _
  exact decide_dense (forcesFormula T f v) q

def gateAssignment (a : P) (i : Nat) : NameTree P :=
  if i = 0 then leaf P else gate a (leaf P)

theorem split_gate (T : Set (NameTree P)) {a b : P}
    (ha : a ≤ p) (hb : b ≤ p) (apart : ¬ Joint b a) :
    ¬ forcesFormula T (.member 0 1) (gateAssignment a) p ∧
    ¬ forcesFormula T (.neg (.member 0 1)) (gateAssignment a) p := by
  constructor
  · intro yes
    exact apart ((gate_self_iff p a (leaf P)).mp yes b hb)
  · intro no
    apply no a ha
    exact (gate_mem_iff a a _ _ le_rfl).mpr (forced_refl _ a)

/-!
### 9.46  Exercise. Three conditions suffice

**Problem.** Exhibit a forced disjunction with neither side
forced, using an admissible assignment on a closed domain.

**Difficulty.** ★★★★★

**Conceptual hint.** Smaller sets leave fewer possible
answers. Exclude the empty set.

**Strategy.** Use nonempty Boolean subsets ordered by
inclusion and the names of Section 8.40.

**Solution.** Both singletons strengthen the full set.
A common refinement contains an answer. Inclusion would
make it both true and false. Use the true singleton for a
and the false one for b in Section 9.45. Its assignment
uses only the leaf and the gate, listed at false and true
in Section 8.40. That section gives closure. Section 9.45
forces the disjunction at the full set and the incompatible
singletons exclude forcing either side there.
-/

abbrev Cell := {s : Set Bool // s.Nonempty}

def whole : Cell := ⟨Set.univ, true, Set.mem_univ _⟩

def point (x : Bool) : Cell := ⟨{x}, x, rfl⟩

theorem point_apart : ¬ Joint (point false) (point true) := by
  rintro ⟨r, hr, kr⟩
  obtain ⟨b, hb⟩ := r.property
  have hn : b = false := hr hb
  have hy : b = true := kr hb
  exact Bool.false_ne_true (hn.symm.trans hy)

theorem undecided_either :
    let T := Set.range (twoNames (point true))
    let v := gateAssignment (point true)
    let f := Formula.member 0 1
    OnDomain T v ∧ ClosedNames T ∧
    forcesFormula T (eitherF f (.neg f)) v whole ∧
    ¬ forcesFormula T f v whole ∧
    ¬ forcesFormula T (.neg f) v whole := by
  refine ⟨?_, two_closed _, excluded_middle_forced _ _ _ _, ?_⟩
  · intro i
    unfold gateAssignment
    split
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · exact split_gate _ (a := point true) (b := point false) (p := whole)
      (Set.subset_univ _) (Set.subset_univ _)
      point_apart

/-!
## 10. Preservation of axioms

### 10.1  What a value domain inherits

A relation may look different when its quantifiers are
restricted to a collection. To test extensionality, for
example, we can ask only about members that belong to that
collection. In which circumstances will we see all the
members we need?

Use the transitivity condition of Section 5.25 for actual
set membership. A *transitive domain* M contains every
member y of each x in M. Here M is a collection of sets
in our external mathematics. We make no assertion that M
is itself an element of that collection.

**Proposition.** The value domain of a collection closed
under children is transitive for every selector.

**Proof.** Write x as the value of a name t in the
collection. Section 6.22 represents y in x as the value
of a child with a selected label. Closure puts this child
in the collection. Its value therefore belongs to the
domain. Once we have the child, we may discard the
selection proof. Neither directedness nor genericity
entered the argument.
-/

abbrev Domain := Set ZFSet.{0}

def TransitiveDomain (D : Domain) : Prop :=
  ∀ x ∈ D, ∀ y, y ∈ x → y ∈ D

omit [Preorder P] in
theorem domain_transitive (closed : ClosedNames T) (A : P → Prop) :
    TransitiveDomain (valueDomain A T) := by
  rintro _ ⟨t, ht, rfl⟩ y hy
  obtain ⟨i, _, e⟩ := (value_mem A t y).mp hy
  exact ⟨childAt t i, closed t ht i, e⟩

/-!
### 10.2  Extensionality with restricted tests

Say that x and y have *the same members in M* when for
every z in M, membership of z in x is equivalent to
membership of z in y. This is the comparison an observer
limited to M can perform.

**Theorem.** For x and y in a transitive domain M, this
restricted comparison is equivalent to equality.

**Proof.** Suppose the comparison succeeds. Apply ambient
extensionality, now considering an arbitrary z. If z
belongs to x then transitivity applied to x places z in M.
We can use the forward implication of the comparison at
z to deduce membership in y. Conversely, if z belongs to
y then transitivity applied to y gives the permission to
use the reverse implication. Thus every ambient membership
test agrees and extensionality gives equality.

Conversely, replace y by x. At each z in M the comparison
is an equivalence of a proposition with itself. This
argument explains why the two domain assumptions in the
forward proof are used at different points.
-/

variable {M : Domain} {x y : ZFSet.{0}}

def SameMembers (M : Domain) (x y : ZFSet.{0}) : Prop :=
  ∀ z ∈ M, z ∈ x ↔ z ∈ y

theorem internal_ext (tr : TransitiveDomain M) (hx : x ∈ M)
    (hy : y ∈ M) : SameMembers M x y ↔ x = y := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · exact fun hz => (h z (tr x hx z hz)).mp hz
    · exact fun hz => (h z (tr y hy z hz)).mpr hz
  · rintro rfl z _
    exact Iff.rfl

/-!
### 10.3  Exercise. A missing test object

**Problem.** Exhibit distinct objects of one domain which
have the same members inside it.

**Difficulty.** ★★★

**Conceptual hint.** Try to hide the only member of a
singleton from the range of the observer.

**Strategy.** Start with the empty set a. Put b, the
singleton of the singleton of a, next to a in the domain.

**Solution.** The empty set has no members. The only possible
member of b is the singleton of a. It cannot be a, since it
contains a and a is empty. It cannot equal b either, since
it would then belong to itself. Consequently both membership
tests fail on every object of the displayed domain. Yet a
differs from b, since the singleton of a belongs to b and
cannot belong to a. This is exactly the missing test.
-/

def hiddenDomain : Domain := {∅, {{∅}}}

theorem hidden_members :
    let a : ZFSet.{0} := ∅
    let b : ZFSet.{0} := {{∅}}
    a ∈ hiddenDomain ∧ b ∈ hiddenDomain ∧
      SameMembers hiddenDomain a b ∧ a ≠ b := by
  refine ⟨Or.inl rfl, Or.inr rfl, ?_, ?_⟩
  · intro z hz
    constructor
    · exact fun h => False.elim (ZFSet.notMem_empty z h)
    · intro h
      have e : z = ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mp h
      subst z
      rcases hz with h0 | h2
      · have u : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) :=
          ZFSet.mem_singleton.mpr rfl
        rw [show ({∅} : ZFSet.{0}) = ∅ from h0] at u
        exact False.elim (ZFSet.notMem_empty _ u)
      · exact False.elim (ZFSet.mem_irrefl ({{∅}} : ZFSet.{0})
          (ZFSet.mem_singleton.mpr (Eq.symm h2)))
  · intro e
    have u : ({∅} : ZFSet.{0}) ∈ ({{∅}} : ZFSet.{0}) :=
      ZFSet.mem_singleton.mpr rfl
    rw [← e] at u
    exact ZFSet.notMem_empty _ u

/-!
### 10.4  Writing the comparison in the object language

The restricted comparison in Section 10.2 was a predicate
in the surrounding mathematics. To use the forcing theorem
we need a formula of the syntax introduced in Section 9.1.

Express a biconditional as the conjunction of the forward
and reverse implications. Section 9.40 interprets these
as functions in the corresponding directions. A pair of
such functions yields an equivalence, and projecting the
two directions of an equivalence gives the pair back.

Use variables zero and one for the candidate sets. Bind
two universally, testing the biconditional between its
membership in zero and its membership in one. By the
universal evaluation rule this tests each z in M. At the
updated assignment, variable two returns z. The other
two variables keep their former values because their
indices differ from two. The resulting comparison is
precisely the one in Section 10.2.
-/

def iffF (f g : Formula) : Formula :=
  .both (arrowF f g) (arrowF g f)

def sameF : Formula :=
  everyF 2 (iffF (.member 2 0) (.member 2 1))

theorem iff_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M (iffF f g) a ↔
      (evaluateFormula M f a ↔ evaluateFormula M g a) := by
  rw [iffF, evaluateFormula, arrow_read, arrow_read]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem same_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M sameF a ↔ SameMembers M (a 0) (a 1) := by
  rw [sameF, every_read]
  simp [iff_read, evaluateFormula, assign, SameMembers]

/-!
### 10.5  The extensionality sentence

Bind zero and one universally around the implication from
the comparison of Section 10.4 to equality of zero and one.
The three distinct indices are important. The inner binder
must not overwrite either of the objects being compared.

To evaluate the sentence, first choose x in M and then y
in M. The second update leaves x at zero, and sets one to
y. Section 9.40 interprets the arrow as implication.
Section 10.4 interprets its antecedent at these two
entries. The equality atom reads exactly x and y.
Consequently evaluation asks whether all pairs with the
same members in M are equal.

For transitive M, fix such a pair and the comparison.
The forward implication in Section 10.2 gives equality.
This proves the sentence at any initial assignment. The
calculation has made no choice of values for unused
parameters.
-/

def extensionalityF : Formula :=
  everyF 0 (everyF 1 (arrowF sameF (.equal 0 1)))

theorem extensionality_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M extensionalityF a ↔
      ∀ x ∈ M, ∀ y ∈ M, SameMembers M x y → x = y := by
  rw [extensionalityF, every_read]
  simp only [every_read, arrow_read, same_read]
  simp [evaluateFormula, assign]

theorem extensionality_holds (tr : TransitiveDomain M)
    (a : Nat → ZFSet.{0}) :
    evaluateFormula M extensionalityF a :=
  (extensionality_read M a).mpr
    (fun _ hx _ hy => (internal_ext tr hx hy).mp)

/-!
### 10.6  From evaluation back to forcing

**Theorem.** Let T be closed under children and have
uniform supply as in Section 9.37. At every admissible
assignment every condition forces the extensionality
sentence.

**Proof.** Use the reverse implication of Section 9.38.
For any of the filters B in that criterion the value domain
is transitive by Section 10.1. Apply Section 10.5 to this
domain and the assignment obtained by evaluating the names.
This proves the required interpretation in B and completes
the argument.

Notice the two roles of hypotheses. Transitivity alone
settled the evaluation. The supply of filters is used to
pass from all these evaluations back to forcing at the
base. When T is the range of an indexed family with
encodable indices and conditions and a specified default
index, Section 9.37 constructs this supply from closure.
Substitution in the first result gives the second theorem
below without assuming an internal forcing relation.
-/

theorem forced_extensionality (closed : ClosedNames T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T extensionalityF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ _ _
  exact extensionality_holds (domain_transitive closed B) _

theorem forced_ext_encoded [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I)
    (closed : ClosedNames (Set.range L))
    (hv : OnDomain (Set.range L) v) (p : P) :
    forcesFormula (Set.range L) extensionalityF v p :=
  forced_extensionality closed (uniform_supply L d closed) hv p

/-!
### 10.7  Finding the empty set without naming it

**Lemma.** A transitive domain M containing an object x
contains the empty set.

**Proof.** Use membership induction on x, proving the
conditional assertion that membership of x in M entails
membership of the empty set in M. Suppose the assertion
is available for every member of an object u in M. If u
is empty, replace the desired empty set by u. Otherwise
choose w in u. Transitivity puts w in M, so the induction
hypothesis at w gives the result.

The proof finds an empty value without postulating that a
particular syntactic name has been included. It does use
a starting object. At the opposite extreme an empty family
of names gives the empty domain for every selector. A
value in such a domain would require a name in the empty
family. Conversely an object in the empty set supplies a
contradiction from which the reverse inclusion follows.
-/

theorem empty_in_transitive (tr : TransitiveDomain M) (hx : x ∈ M) :
    (∅ : ZFSet.{0}) ∈ M := by
  revert hx
  refine ZFSet.inductionOn
    (p := fun z => z ∈ M → (∅ : ZFSet.{0}) ∈ M) x ?_
  intro u ih hu
  rcases ZFSet.eq_empty_or_nonempty u with e | ⟨w, hw⟩
  · rw [← e]
    exact hu
  · exact ih w hw (tr u hu w hw)

theorem no_names (B : X → Prop) :
    valueDomain B ∅ = ∅ := by
  ext u
  constructor
  · rintro ⟨t, ht, _⟩
    exact False.elim ht
  · intro h
    exact False.elim h

/-!
### 10.8  An existential sentence

Express the empty set sentence by asking for an object at
index zero with no member at index one. The existential
binder chooses an x in M. The universal binder then
tests every y in M. The second update leaves x in place,
so the negated atom says exactly that y is absent from x.

**Proposition.** For a transitive domain this sentence is
true precisely when the domain is nonempty.

**Proof.** Any witness to the existential assertion is
already a member of the domain. For the converse take an
object in the domain. Section 10.7 puts the ambient empty
set there. Use it as witness. For each tested object the
ambient empty set has no such member, which proves the
negated atom.

Only the reverse implication used transitivity. In
particular the sentence asks for a witness and cannot be
settled by inspecting universal assertions alone.
-/

def emptyF : Formula :=
  .someAt 0 (everyF 1 (.neg (.member 1 0)))

theorem empty_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M emptyF a ↔ ∃ x ∈ M, ∀ y ∈ M, y ∉ x := by
  rw [emptyF, evaluateFormula]
  simp only [every_read]
  simp [evaluateFormula, assign]

theorem empty_iff (tr : TransitiveDomain M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M emptyF a ↔ M.Nonempty := by
  rw [empty_read]
  constructor
  · rintro ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨∅, empty_in_transitive tr hx,
      fun y _ => ZFSet.notMem_empty y⟩

/-!
### 10.9  Exercise. Where is the starting object?

**Problem.** Under the hypotheses of Section 10.6 prove
that each condition forces the empty set sentence. Check its
evaluation on an empty domain.

**Difficulty.** ★★★★

**Conceptual hint.** A total assignment admissible for T
already selects names in T.

**Strategy.** At each filter of the semantic criterion use
the value of entry zero. Apply Section 10.8 only after
establishing transitivity.

**Solution.** Invoke Section 9.38. For any filter B under
consideration, Section 10.1 supplies transitivity. The
value of the zeroth name belongs to the value domain, with
that name and its admissibility as witnesses. Section 10.8
therefore gives evaluation. This works at every required
filter. On the other hand, evaluation in the empty domain
would produce an object in the empty collection by the
existential clause. There is no such object. An arbitrary
initial assignment of external sets cannot fix the absence
of a quantified witness.
-/

theorem forced_empty_set (closed : ClosedNames T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T emptyF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ _ _
  apply (empty_iff (domain_transitive closed B) _).mpr
  exact ⟨value B (v 0), v 0, hv 0, rfl⟩

theorem empty_not_valid (a : Nat → ZFSet.{0}) :
    ¬ evaluateFormula ∅ emptyF a := by
  intro h
  obtain ⟨_, hx, _⟩ := (empty_read ∅ a).mp h
  exact hx

/-!
### 10.10  A minimal member

For x in M call y an *internal minimal member* of x if y
lies in M and in x, and no z in M belonging to x also
belongs to y. This is the conclusion required by the
foundation sentence for a nonempty object.

**Proposition.** Let M be transitive and let x in M differ
from the empty set. Then x has an internal minimal member.

**Proof.** Apply ambient regularity to x. It provides y
in x whose intersection with x is empty. Transitivity
places y in M. Now suppose a candidate z in M belongs
to both x and y. By the membership rule for intersection
it belongs to their intersection. Replace that intersection
by the empty set, obtaining a contradiction.

We used ambient regularity to find an object. We used
transitivity only to place the object inside the domain.
The hypothesis here is expressed as ambient inequality
with the empty set. To apply this result inside a sentence
we will need to translate the premise of that sentence
as carefully as its conclusion.
-/

def MinimalIn (M : Domain) (x y : ZFSet.{0}) : Prop :=
  y ∈ M ∧ y ∈ x ∧ ∀ z ∈ M, z ∈ x → z ∉ y

theorem internal_foundation (tr : TransitiveDomain M)
    (hx : x ∈ M) (h : x ≠ ∅) : ∃ y, MinimalIn M x y := by
  obtain ⟨y, hy, dis⟩ := ZFSet.regularity x h
  refine ⟨y, tr x hx y hy, hy, ?_⟩
  intro z _ hzx hzy
  have hz : z ∈ x ∩ y := ZFSet.mem_inter.mpr ⟨hzx, hzy⟩
  rw [dis] at hz
  exact ZFSet.notMem_empty _ hz

/-!
### 10.11  The premise and witness of foundation

Use a formula saying that variable zero has a member.
Bind one existentially and test membership of one in
zero. At initial assignment a this asks for an object z
in M belonging to a at zero. Inserting the witness at
one leaves zero untouched.

The conclusion uses the same witness position but has its
own binder. Ask for a member y of the object at zero and
require that every object at two belonging to the object
at zero be absent from y. The universal binder at two
ranges over M. It leaves the object and its candidate
member at zero and one intact.

After applying the implication clause to each candidate at
two, we obtain exactly the three requirements of
Section 10.10. The existential domain restriction supplies
the first requirement. Membership in the original set
supplies the second. The universal assertion supplies the
third. Notice that the existential in the premise does
not choose the minimal member in the conclusion.
-/

def hasEntryF : Formula := .someAt 1 (.member 1 0)

def minimalF : Formula :=
  .someAt 1 (.both (.member 1 0)
    (everyF 2 (arrowF (.member 2 0) (.neg (.member 2 1)))))

theorem has_entry_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M hasEntryF a ↔ ∃ z ∈ M, z ∈ a 0 := by
  simp [hasEntryF, evaluateFormula, assign]

theorem minimal_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M minimalF a ↔
      ∃ y, MinimalIn M (a 0) y := by
  rw [minimalF, evaluateFormula]
  simp only [evaluateFormula, every_read, arrow_read]
  simp [MinimalIn, assign]

/-!
### 10.12  Exercise. Force the foundation sentence

**Problem.** Assemble the foundation sentence from
Section 10.11. Prove it in every transitive domain and
transfer it to forcing as in Section 10.6.

**Difficulty.** ★★★★

**Conceptual hint.** You need only one direction from
having a visible member to ambient nonemptiness.

**Strategy.** Bind zero universally around an implication.
Use the witness of its premise to rule out equality with
the empty set.

**Solution.** The universal clause now tests each x in M.
By Section 10.11 the implication takes a member z of x in
M to the existence of an internal minimal member of x.
If x were empty then z would belong to the empty set.
Section 10.10 applies to x and supplies the conclusion.
Finally Section 9.38 reduces the forcing assertion to these
evaluations, and Section 10.1 gives transitivity at every
filter used in that criterion.
-/

def foundationF : Formula :=
  everyF 0 (arrowF hasEntryF minimalF)

theorem foundation_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M foundationF a ↔
      ∀ x ∈ M, (∃ z ∈ M, z ∈ x) → ∃ y, MinimalIn M x y := by
  simp only [foundationF, every_read, arrow_read,
    has_entry_read, minimal_read, assigned]

theorem foundation_holds (tr : TransitiveDomain M)
    (a : Nat → ZFSet.{0}) : evaluateFormula M foundationF a := by
  apply (foundation_read M a).mpr
  rintro x hx ⟨z, _, hz⟩
  apply internal_foundation tr hx
  intro e
  rw [e] at hz
  exact ZFSet.notMem_empty z hz

theorem forced_foundation (closed : ClosedNames T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T foundationF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ _ _
  exact foundation_holds (domain_transitive closed B) _

/-!
### 10.13  Why transitivity does not give pairs

The *internal pairing property* asks that any x and y in M
have a representative z in M whose members in M are exactly
x and y. Allow x and y to coincide.

Take M containing just the empty set. Transitivity holds
because an alleged member of its only object would belong
to the empty set. But pairing the empty set with itself
would require a z in M containing the empty set. This
contradicts the fact that z itself is empty.

This example occurs among our value domains. Take only the
leaf. Closure under children holds since an index for a
child would have the empty type. Every value is empty by
Section 6.24, and conversely the leaf represents that empty
set for any selector. Thus even a closed collection can
lack a name for a required pair.
-/

def PairsInside (M : Domain) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M,
    ∀ w ∈ M, w ∈ z ↔ w = x ∨ w = y

theorem singleton_domain :
    TransitiveDomain ({∅} : Domain) ∧ ¬ PairsInside {∅} := by
  constructor
  · intro b hb a ha
    have e : b = ∅ := hb
    rw [e] at ha
    exact False.elim (ZFSet.notMem_empty a ha)
  · intro pairs
    obtain ⟨z, hz, h⟩ := pairs ∅ rfl ∅ rfl
    have mem := (h ∅ rfl).mpr (Or.inl rfl)
    rw [show z = ∅ from hz] at mem
    exact ZFSet.notMem_empty ∅ mem

omit [Preorder P] in
theorem only_leaf (A : P → Prop) :
    ClosedNames {leaf P} ∧ valueDomain A {leaf P} = {∅} := by
  constructor
  · rintro t (e : t = leaf P)
    subst t
    intro i
    exact Empty.elim i
  · ext z
    constructor
    · rintro ⟨t, (e : t = leaf P), rfl⟩
      subst t
      exact blank_value A
    · intro hz
      exact ⟨leaf P, rfl, (blank_value A).trans (Eq.symm hz)⟩

/-!
### 10.14  Building a pair under a guard

Let p be selected. To construct an unordered pair of values,
place the two names under the same label p. Use Boolean
slots, with true leading to s and false to t. The two
slots have distinct indices even when the child names
coincide.

**Lemma.** The value of this new tree is the unordered
pair of the two child values.

**Proof.** By extensionality, test an arbitrary z.
Section 6.22 says that membership in the new value is
witnessed by a selected slot with child value z. At false
we get equality with the value of t. At true we get equality
with the value of s. Either equality places z in the pair.
Conversely, if z equals the value of s use the true slot.
If it equals the value of t use false. In both cases the
selection hypothesis activates the slot. Reverse the given
equality to match the child-value convention.
-/

def pairTree (p : X) (s t : NameTree X) : NameTree X :=
  guarded (fun _ : Bool => p) (fun b => if b then s else t)

theorem pair_value {A : X → Prop} {p : X} (hp : A p)
    (s t : NameTree X) :
    value A (pairTree p s t) = {value A s, value A t} := by
  apply ZFSet.ext
  intro z
  rw [value_mem, ZFSet.mem_pair]
  constructor
  · rintro ⟨i, _, e⟩
    change Bool at i
    cases i with
    | false => exact Or.inr e.symm
    | true => exact Or.inl e.symm
  · rintro (e | e)
    · exact ⟨true, hp, e.symm⟩
    · exact ⟨false, hp, e.symm⟩

/-!
### 10.15  Exercise. How much selection is needed?

**Problem.** Assume T contains the pair tree of any two of
its names at every guard. Find a sufficient selection
hypothesis for internal pairing and compare the value of a
diagonal pair with a single gate.

**Difficulty.** ★★★

**Conceptual hint.** Both slots can use the same label.

**Strategy.** Pick one selected p before the values to be
paired. For the diagonal compare both trees with a singleton.

**Solution.** A nonempty selector suffices. Choose p in
it and let s and t represent the proposed values. Closure
places their pair tree at p in T. Its value lies in the
domain and by Section 10.14 is the ambient pair. The
ambient membership rule holds for every tested member of
the domain, as required. If both children are s, the
ambient pair reduces to the singleton of the value of s.
Section 6.25 identifies this singleton with the value of
the single gate at p. The two constructions have different
slot presentations but give the same set.
-/

def PairClosed (T : Set (NameTree P)) : Prop :=
  ∀ p : P, ∀ s ∈ T, ∀ t ∈ T, pairTree p s t ∈ T

omit [Preorder P] in
theorem domain_pairs (build : PairClosed T) (active : ∃ p, A p) :
    PairsInside (valueDomain A T) := by
  obtain ⟨p, hp⟩ := active
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  refine ⟨value A (pairTree p s t),
    ⟨pairTree p s t, build p s hs t ht, rfl⟩, ?_⟩
  intro w _
  rw [pair_value hp, ZFSet.mem_pair]

theorem diagonal_pair {A : X → Prop} {p : X} (hp : A p)
    (s : NameTree X) :
    value A (pairTree p s s) = value A (gate p s) := by
  rw [pair_value hp, ZFSet.pair_eq_singleton, gate_on hp]

/-!
### 10.16  Quantifier order for pairing

Use zero and one for the inputs. The pair witness belongs
at two. Variable three will test membership in it.
Express the test by a biconditional. Membership of three
in two must agree with equality of three to zero or one.

By Section 10.4 and Section 9.39, evaluation of this test
under the universal binder at three is exactly the required
membership equivalence for all objects of M. None of the
indices of the inputs or the witness is overwritten by
that binder.

Place the existential binder at two outside the universal
test. Finally bind zero and one universally on the outside.
The first two choices fix x and y in M, the next chooses
one z in M and the last checks that same z against every
w in M. The update rules leave the earlier choices in
place. The resulting assertion is the internal pairing
property of Section 10.13.
-/

def pairSpecF : Formula :=
  everyF 3 (iffF (.member 3 2) (eitherF (.equal 3 0) (.equal 3 1)))

def pairingF : Formula :=
  everyF 0 (everyF 1 (.someAt 2 pairSpecF))

theorem pair_spec_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M pairSpecF a ↔
      ∀ w ∈ M, w ∈ a 2 ↔ w = a 0 ∨ w = a 1 := by
  simp only [pairSpecF, every_read, iff_read, either_read]
  simp [evaluateFormula, assign]

theorem pairing_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M pairingF a ↔ PairsInside M := by
  simp only [pairingF, every_read]
  simp [evaluateFormula, pair_spec_read, assign, PairsInside]

/-!
### 10.17  Transfer of pairing

Suppose T admits uniform supply and is closed under the
pair construction. Take any admissible assignment. By
Section 9.38 it suffices to evaluate the pairing sentence
in each required filter. Such a filter is nonempty.
Section 10.15 gives the pairing property in its value
domain and Section 10.16 interprets that property as
truth of the sentence.

No appeal to transitivity was needed for this transfer.
One may still need closure under children to establish
uniform supply in an application.

As a test of the other hypothesis, take the collection
containing just the leaf. Section 10.13 gives closure under
children, identifies the value domain with the singleton
of the empty set and proves failure of pairing there.
Section 10.16 therefore gives failure of the sentence,
for every selector and every starting assignment of sets.
-/

theorem forced_pairing (build : PairClosed T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T pairingF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen _ _
  exact (pairing_read _ _).mpr (domain_pairs build gen.1.1)

omit [Preorder P] in
theorem leaf_fails_pairing (A : P → Prop) (a : Nat → ZFSet.{0}) :
    ClosedNames {leaf P} ∧
    ¬ evaluateFormula (valueDomain A {leaf P}) pairingF a := by
  obtain ⟨closed, domain⟩ := only_leaf A
  refine ⟨closed, ?_⟩
  rw [domain, pairing_read]
  exact singleton_domain.2

/-!
### 10.18  Flattening two edges

The union of a value consists of members of its members.
A route to one such object goes through two guards. Which
single guard should a flattened edge carry if the order has
no specified greatest lower bounds?

For each outer slot i and inner slot j take a separate slot
for every q strengthening both labels. Use q as the new
label and keep the grandchild reached along i and j. A
path with incompatible labels produces no new slot.

**Forward inclusion.** Suppose a filter selects a new
slot with grandchild value z. By weakening from q the
filter contains both original labels. The outer slot puts
the child value in the value of the original tree. The
inner slot puts z in that child value. This supplies the
intermediate set required by membership in the union.
This direction uses weakening at each of the two edges.
-/

abbrev PathSlot (t : NameTree P) :=
  Σ i : slots t, Σ j : slots (childAt t i),
    {q : P // q ≤ labelAt t i ∧ q ≤ labelAt (childAt t i) j}

def unionTree (t : NameTree P) : NameTree P :=
  guarded (fun u : PathSlot t => u.2.2.val)
    (fun u => childAt (childAt t u.1) u.2.1)

theorem union_forward (ha : ForcingFilter A) (t : NameTree P)
    {z : ZFSet.{0}} (hz : z ∈ value A (unionTree t)) :
    z ∈ ⋃₀ value A t := by
  obtain ⟨u, hu, e⟩ := (value_mem A _ _).mp hz
  change PathSlot t at u
  obtain ⟨i, j, q, hq, kq⟩ := u
  have outer := ha.2.1 _ q hu hq
  have inner := ha.2.1 _ q hu kq
  exact ZFSet.mem_sUnion.mpr ⟨value A (childAt t i),
    (value_mem A _ _).mpr ⟨i, outer, rfl⟩,
    (value_mem A _ _).mpr ⟨j, inner, e⟩⟩

/-!
### 10.19  Recovering a flattened slot

**Reverse inclusion.** Let z belong to the union of the
original value. Choose y in that value with z in y.
By Section 6.22 choose an outer slot i with selected
label whose child has value y. Rewrite the membership
of z using this equality. A second application of
Section 6.22 gives an inner slot j with selected label
whose child has value z.

The labels now lie in the same filter. Directedness gives
a selected q strengthening both. The slots i and j,
together with q and its two bounds, form an index in
Section 10.18. The new label is selected and the original
grandchild equality still witnesses the desired membership.

The two inclusions prove equality by ambient extensionality.
Taking all common strengthenings in the construction let
us choose one in the given filter only after the filter
was known.
-/

theorem union_reverse (ha : ForcingFilter A) (t : NameTree P)
    {z : ZFSet.{0}} (hz : z ∈ ⋃₀ value A t) :
    z ∈ value A (unionTree t) := by
  obtain ⟨y, hy, hzy⟩ := ZFSet.mem_sUnion.mp hz
  obtain ⟨i, hi, e⟩ := (value_mem A t y).mp hy
  rw [← e] at hzy
  obtain ⟨j, hj, k⟩ := (value_mem A _ z).mp hzy
  obtain ⟨q, hq, qi, qj⟩ := ha.2.2 _ _ hi hj
  apply (value_mem A _ z).mpr
  exact ⟨⟨i, j, q, qi, qj⟩, hq, k⟩

theorem union_value (ha : ForcingFilter A) (t : NameTree P) :
    value A (unionTree t) = ⋃₀ value A t :=
  ZFSet.ext fun _ => ⟨union_forward ha t, union_reverse ha t⟩

/-!
### 10.20  Restricting the union witness

The *internal union property* asks for each x in M for a
single u in M such that, for every z in M, membership in u
is equivalent to membership in some y in M belonging to x.

Let the family of names be closed under children and under
the union construction. For a filter, choose t representing
x and use the value of its union tree as u. Closure under
construction places that value in the domain. Section 10.19
identifies it with the ambient union.

Given z in this union, the ambient membership rule gives
an intermediate y in x with z in y. Transitivity from
Section 10.1 puts y in the value domain. Conversely an
internal witness already supplies both memberships needed
for the ambient union, so discard the extra domain proof.
Closure under children and closure under construction have
done separate jobs.
-/

def UnionsInside (M : Domain) : Prop :=
  ∀ x ∈ M, ∃ u ∈ M, ∀ z ∈ M,
    z ∈ u ↔ ∃ y ∈ M, y ∈ x ∧ z ∈ y

theorem domain_unions (closed : ClosedNames T)
    (build : ∀ t ∈ T, unionTree t ∈ T) (ha : ForcingFilter A) :
    UnionsInside (valueDomain A T) := by
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨value A (unionTree t),
    ⟨unionTree t, build t ht, rfl⟩, ?_⟩
  intro z _
  rw [union_value ha, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    have tr := domain_transitive closed A
    exact ⟨y, tr _ ⟨t, ht, rfl⟩ y hy, hy, hz⟩
  · rintro ⟨y, _, hy, hz⟩
    exact ⟨y, hy, hz⟩

/-!
### 10.21  Exercise. Keep the two witnesses separate

**Problem.** Write and interpret the inner test for the
union sentence. The proposed union must work for all z,
but the intermediate y may depend on z.

**Difficulty.** ★★★★

**Conceptual hint.** Reserve different indices for x, u,
z and y, in that order.

**Strategy.** First express the existence of y inside the
membership comparison. Bind z only after constructing
the biconditional.

**Solution.** Put y at three and ask for membership of
three in zero and of two in three. The existential binder
at three ranges over M and leaves zero and two unchanged.
It therefore gives exactly the desired intermediate
witness. Equate that assertion with membership of two in
one by the biconditional of Section 10.4. Bind two
universally to test each z in M while retaining x and u.
The existential quantifier for y remains inside this test.
-/

def inUnionF : Formula :=
  .someAt 3 (.both (.member 3 0) (.member 2 3))

def unionSpecF : Formula :=
  everyF 2 (iffF (.member 2 1) inUnionF)

def unionF : Formula := everyF 0 (.someAt 1 unionSpecF)

theorem in_union_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M inUnionF a ↔
      ∃ y ∈ M, y ∈ a 0 ∧ a 2 ∈ y := by
  simp [inUnionF, evaluateFormula, assign]

theorem union_spec_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M unionSpecF a ↔
      ∀ z ∈ M, z ∈ a 1 ↔ ∃ y ∈ M, y ∈ a 0 ∧ z ∈ y := by
  simp only [unionSpecF, every_read, iff_read, in_union_read]
  simp [evaluateFormula, assign]

/-!
### 10.22  Forcing the union sentence

Put an existential binder at one around the test of
Section 10.21 and bind zero universally outside it. Each
x in M is first assigned to zero. A single u chosen in M
at one leaves zero intact and must pass all the tests
at two. Substituting these assignments in Section 10.21
gives exactly the property of Section 10.20.

Now let T have uniform supply and be closed under children
and the union construction. At any admissible assignment,
every condition forces the union sentence. To prove this
apply Section 9.38. Each filter considered by the criterion
has weakening and directedness. Consequently Section 10.20
applies to give the internal union property, and the reading
just established turns that property into evaluation.

The construction used a witness for each name in the
collection. We have yet to justify such closure in a
specific internal hierarchy.
-/

theorem union_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M unionF a ↔ UnionsInside M := by
  rw [unionF, every_read]
  simp [evaluateFormula, union_spec_read, assign, UnionsInside]

theorem forced_union (closed : ClosedNames T)
    (build : ∀ t ∈ T, unionTree t ∈ T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T unionF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen _ _
  exact (union_read _ _).mpr (domain_unions closed build gen.1)

/-!
### 10.23  Exercise. When the inner gate closes

**Problem.** Place a name under a gate labelled b and then
under a gate labelled a. Suppose a lies in a filter.
Evaluate the flattened union tree according as b is in
the filter or outside it.

**Difficulty.** ★★

**Conceptual hint.** A selected outer gate makes the outer
value a singleton, even if its sole member is empty.

**Strategy.** Use the union identity and compute the union
of a singleton before opening the inner gate.

**Solution.** Section 10.19 gives the union of the value of
the two gates. Section 6.25 turns the outer value into the
singleton of the inner value. The union of that singleton
is the inner value. If b is selected, Section 6.25 gives
the singleton of the original value. If b is absent the
inner value is empty, giving the empty set instead. The
outer membership alone cannot activate the second edge.
-/

theorem two_gates_union (ha : ForcingFilter A) {a b : P}
    (h : A a) (k : A b) (t : NameTree P) :
    value A (unionTree (gate a (gate b t))) = {value A t} := by
  rw [union_value ha, gate_on h, ZFSet.sUnion_singleton, gate_on k]

theorem missing_inner (ha : ForcingFilter A) {a b : P}
    (h : A a) (k : ¬ A b) (t : NameTree P) :
    value A (unionTree (gate a (gate b t))) = ∅ := by
  rw [union_value ha, gate_on h, ZFSet.sUnion_singleton, gate_off k]

/-!
### 10.24  Keeping the members satisfying a formula

Separation asks for a subset of a given set. A formula
tests each candidate member, keeping its other parameters
fixed. The first challenge is to construct a name using
only forcing information, before a filter has been chosen.

Fix T, a source name t, a variable i, a formula f and an
assignment v of parameter names. A slot in the new tree
consists of an old slot j and a condition q. Require q to
strengthen the old label and to force f with entry i
replaced by the child at j. Use q as the new guard and
retain the old child.

Unlike the construction for union, we descend only one
edge. The second requirement on q is a formula test. The
name built here is defined externally for the specified T.
Showing that a particular internal collection contains
that name is a further obligation.
-/

abbrev CutSlot (T : Set (NameTree P)) (t : NameTree P)
    (i : Nat) (f : Formula) (v : Nat → NameTree P) :=
  Σ j : slots t, {q : P // q ≤ labelAt t j ∧
    forcesFormula T f (assign v i (childAt t j)) q}

def cutTree (T : Set (NameTree P)) (t : NameTree P)
    (i : Nat) (f : Formula) (v : Nat → NameTree P) : NameTree P :=
  guarded (fun u : CutSlot T t i f v => u.2.val)
    (fun u => childAt t u.1)

/-!
### 10.25  Why every retained member passes

Assume T is closed under children, contains t and admits
the parameter assignment v. Let A be a filter with uniform
truth. Suppose x belongs to the value of the new tree of
Section 10.24. Choose its selected slot, consisting of j
and q. The retained child has value x.

Weakening from q puts the old label in A, so the same j
places x in the original value. Closure under children
puts the retained child in T. Updating the assignment with
this child therefore leaves it admissible by Section 9.4.

The condition q in A forces the updated formula by the
definition of the slot. Uniform truth gives evaluation.
Use the commutation of assignment with valuation from
Section 9.4. The value inserted at i is the value of the
retained child, hence x. We have obtained both the old
membership and the formula test at x.
-/

theorem cut_forward (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) {i : Nat}
    (hx : x ∈ value A (cutTree T t i f v)) :
    x ∈ value A t ∧ evaluateFormula (valueDomain A T) f
      (assign (value A ∘ v) i x) := by
  obtain ⟨u, hu, e⟩ := (value_mem A _ x).mp hx
  change CutSlot T t i f v at u
  obtain ⟨j, q, hq, yes⟩ := u
  have hj := ha.2.1 _ q hu hq
  have on := assign_domain hv i (closed t ht j)
  have read := (good f _ on).mp ⟨q, hu, yes⟩
  unfold TrueAt at read
  rw [value_assign] at read
  change value A (childAt t j) = x at e
  rw [e] at read
  exact ⟨(value_mem A _ _).mpr ⟨j, hj, e⟩, read⟩

/-!
### 10.26  Why every passing member is retained

Keep the hypotheses of Section 10.25 and suppose x belongs
to the old value and satisfies the formula with x inserted
at i. Choose an old selected slot j with child value x.
Again the updated assignment of names is admissible.

Replace x by the child value and use Section 9.4 in the
reverse direction. The test is now evaluation at the
updated assignment of names. Uniform truth supplies a
condition q in A forcing that instance. It may fail to
strengthen the label at j.

Apply directedness to the selected old label and q. We
obtain r in A below both. By Section 9.7 the instance
forced at q persists at r. Thus j together with r,
its bound by the label and this forcing proof forms a slot
of Section 10.24. Its guard is selected and its child still
has value x. This witnesses the required membership.
-/

theorem cut_reverse (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) {i : Nat}
    (hx : x ∈ value A t)
    (read : evaluateFormula (valueDomain A T) f
      (assign (value A ∘ v) i x)) :
    x ∈ value A (cutTree T t i f v) := by
  obtain ⟨j, hj, e⟩ := (value_mem A t x).mp hx
  have on := assign_domain hv i (closed t ht j)
  rw [← e, ← value_assign] at read
  obtain ⟨q, hq, yes⟩ := (good f _ on).mpr read
  obtain ⟨r, hr, rj, rq⟩ := ha.2.2 _ _ hj hq
  have yr := formula_persistent T f _ yes rq
  apply (value_mem A _ _).mpr
  exact ⟨⟨j, r, rj, yr⟩, hr, e⟩

/-!
### 10.27  The exact value of a cut

**Theorem.** Under the hypotheses of Section 10.25 the
value of the new tree is the subset of the original value
selected by the interpreted formula.

**Proof.** Test an arbitrary ambient set z. The membership
rule for separation in the surrounding universe asks for
two facts. First z belongs to the old value. Second the
formula holds in the value domain, with z inserted into
the evaluated assignment. Section 10.25 extracts these
facts from membership in the new value. Section 10.26
uses them to recover membership there. Extensionality
proves equality.

The right side uses ambient separation with a predicate
that refers to the value domain. We have not taken
separation in that domain as a premise. The remaining
question is whether the displayed subset is itself an
object of the domain.
-/

theorem cut_value (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (i : Nat) (f : Formula) :
    value A (cutTree T t i f v) =
      (value A t).sep (fun x =>
        evaluateFormula (valueDomain A T) f
          (assign (value A ∘ v) i x)) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sep]
  exact ⟨cut_forward ha good closed ht hv,
    fun h => cut_reverse ha good closed ht hv h.1 h.2⟩

/-!
### 10.28  Exercise. An instance of separation

**Problem.** For a fixed formula, variable and parameter
assignment, state the internal separation property and
give a sufficient closure hypothesis for it.

**Difficulty.** ★★★★★

**Conceptual hint.** Distinguish equality with the desired
subset from membership of that subset in the domain.

**Strategy.** Require the tree from Section 10.24 to be
available for each source name. Keep the parameters fixed.

**Solution.** For every x in the domain ask for a y there
whose members z in the domain are exactly the members of x
passing the formula with z inserted. Represent x by t.
Under the assumptions of Section 10.25 and closure under
this particular construction the new tree belongs to T.
Its value is therefore available as y. Section 10.27
and the ambient membership rule for separation give the
desired equivalence for every tested z. This proves one
instance at the stated parameters. An application to the
entire scheme must account for all formulas and admissible
parameters.
-/

def Separates (M : Domain) (f : Formula) (i : Nat)
    (a : Nat → ZFSet.{0}) : Prop :=
  ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ M, z ∈ y ↔
    z ∈ x ∧ evaluateFormula M f (assign a i z)

theorem domain_separation (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (hv : OnDomain T v) (i : Nat) (f : Formula)
    (build : ∀ t ∈ T, cutTree T t i f v ∈ T) :
    Separates (valueDomain A T) f i (value A ∘ v) := by
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨value A (cutTree T t i f v),
    ⟨cutTree T t i f v, build t ht, rfl⟩, ?_⟩
  intro z _
  rw [cut_value ha good closed ht hv, ZFSet.mem_sep]

/-!
### 10.29  Representing a sequence of parameters

The result of Section 10.28 starts from names. An observer
working inside the value domain starts from sets. Given an
assignment of sets with each entry in the value domain,
can we choose one assignment of names that evaluates to it?

Unfold membership at an arbitrary index k. It gives a name
in T whose value is the required entry at k. Apply external
choice to these existence proofs, indexed by k, to obtain
a function v. The two parts of the witness specification
give admissibility of v and equality of its value at each
index with the prescribed entry. Function extensionality
yields equality of assignments.

The choices are made in the surrounding mathematics. This
proof supplies neither a choice function inside the value
domain nor an enumeration of all parameters. The latter
would be a very different requirement from representing
one given sequence.
-/

def ParametersIn (M : Domain) (a : Nat → ZFSet.{0}) : Prop :=
  ∀ k, a k ∈ M

omit [Preorder P] in
theorem lift_parameters {a : Nat → ZFSet.{0}}
    (ha : ParametersIn (valueDomain A T) a) :
    ∃ v, OnDomain T v ∧ value A ∘ v = a := by
  have witnesses : ∀ k, ∃ t ∈ T, value A t = a k := ha
  let v := fun k => Classical.choose (witnesses k)
  have spec : ∀ k, v k ∈ T ∧ value A (v k) = a k :=
    fun k => Classical.choose_spec (witnesses k)
  exact ⟨v, fun k => (spec k).1, funext fun k => (spec k).2⟩

/-!
### 10.30  Separation with parameters

Call T *closed under cuts* when for every formula, index
and admissible assignment the tree of Section 10.24 belongs
to T for every source name in T. This is an external
assumption about the availability of the indicated names.

For a domain M, the *separation scheme* here asks for
Section 10.28 at every formula, variable and assignment of
parameters in M. The quantifiers over formulas and
assignments are in our surrounding mathematics.

**Theorem.** Assume closure under children and cuts. Every
filter with uniform truth gives a value domain satisfying
this scheme.

**Proof.** Fix the formula, index and assignment of sets.
Section 10.29 lifts those parameters to an admissible
assignment v of names. Replace the given assignment by the
evaluation of v. The cut closure assumption specializes
to the formula, index and v, precisely the last hypothesis
required in Section 10.28. Apply that result to obtain
the requested separation property.
-/

def CutClosed (T : Set (NameTree P)) : Prop :=
  ∀ (f : Formula) (i : Nat) (v : Nat → NameTree P), OnDomain T v →
    ∀ t ∈ T, cutTree T t i f v ∈ T

def SeparationScheme (M : Domain) : Prop :=
  ∀ (f : Formula) (i : Nat) (a : Nat → ZFSet.{0}),
    ParametersIn M a → Separates M f i a

theorem separation_scheme (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (build : CutClosed T) : SeparationScheme (valueDomain A T) := by
  intro f i a adm
  obtain ⟨v, hv, e⟩ := lift_parameters adm
  rw [← e]
  exact domain_separation ha good closed hv i f (build f i v hv)

/-!
### 10.31  Exercise. Reserve two indices

**Problem.** The formula f tests a candidate by inserting
it at i. Find two further indices j and k, all three
pairwise distinct, such that neither j nor k is free in f.

**Difficulty.** ★★★

**Conceptual hint.** The chosen i need not occur in f.
A bound on free variables alone could therefore select i.

**Strategy.** Take the larger of the width and the successor
of i. Use this maximum and its successor.

**Solution.** Call the maximum j. Because it is at least
the successor of i, it strictly exceeds i. Its successor k
exceeds both previous indices. Also j and k are at least
the width. Either of them occurring freely would contradict
the strict bound of Section 9.29. The construction reserves
an index for the input set and a separate index for the
resulting subset.
-/

def FreshPair (f : Formula) (i j k : Nat) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ¬ Free j f ∧ ¬ Free k f

def firstFresh (f : Formula) (i : Nat) : Nat :=
  max (width f) (i + 1)

theorem fresh_pair (f : Formula) (i : Nat) :
    FreshPair f i (firstFresh f i) (firstFresh f i + 1) := by
  have b : width f ≤ firstFresh f i := le_max_left _ _
  have u : i < firstFresh f i := le_max_right _ _
  refine ⟨ne_of_lt u, ne_of_lt (Nat.lt_succ_of_lt u),
    Nat.ne_of_lt (Nat.lt_succ_self _), ?_, ?_⟩
  · intro h
    exact Nat.not_lt_of_le b (free_lt h)
  · intro h
    exact Nat.not_lt_of_le (Nat.le_succ_of_le b) (free_lt h)

/-!
### 10.32  Which updates can the test see?

Fix indices as in Section 10.31. Compare two assignments.
The first starts at a, inserts x at j and y at k and then
inserts the candidate z at i. The second inserts just z at i.
These assignments agree for f.

Indeed take a free index r of f. If r equals i, both
assignments return z by their final update. Otherwise r
differs from j because j is not free. It likewise differs
from k. Remove the update at i on both sides, then remove
the updates at k and j from the first side. The two
expressions both read the original entry at r.

The argument is independent of the kind of objects assigned.
For use with sets, Section 9.25 now turns this agreement
into equivalence of the two evaluations. The next calculation
will use it under the three binders.
-/

theorem fresh_updates {i j k : Nat} (h : FreshPair f i j k)
    (a : Nat → Y) (x y z : Y) :
    Agrees f (assign (assign (assign a j x) k y) i z)
      (assign a i z) := by
  obtain ⟨_, _, _, nj, nk⟩ := h
  intro r hr
  by_cases e : r = i
  · subst r
    rw [assigned, assigned]
  · have dj : r ≠ j := by
      intro dr
      subst r
      exact nj hr
    have dk : r ≠ k := by
      intro dr
      subst r
      exact nk hr
    rw [unassigned _ _ e, unassigned _ _ e, unassigned _ _ dk,
      unassigned _ _ dj]

/-!
### 10.33  The membership comparison for a cut

The source set occupies j and the proposed subset occupies
k. Bind i universally around a biconditional. Membership
of i in k is to be equivalent to membership of i in j
together with f. Place the two outer binders in source,
then subset, order in the full expression.

To read the comparison after assigning x at j and y at k,
choose a candidate z in M. Section 10.4 turns the two
sides into an equivalence. The left atom tests z in y.
Indeed the last update leaves k unchanged. On the right
the first atom tests z in x because j differs from both
later indices.

The remaining conjunct is evaluated under all three
updates. By Section 10.32 and Section 9.25 this is
equivalent to evaluation at the original parameters with
only z inserted at i. Substitution gives exactly the
desired membership characterization for every z in M.
-/

def cutSpecF (i j k : Nat) (f : Formula) : Formula :=
  everyF i (iffF (.member i k) (.both (.member i j) f))

def separationF (i j k : Nat) (f : Formula) : Formula :=
  everyF j (.someAt k (cutSpecF i j k f))

theorem cut_spec_read (M : Domain) (a : Nat → ZFSet.{0})
    {i j k : Nat} (h : FreshPair f i j k) (x y : ZFSet.{0}) :
    evaluateFormula M (cutSpecF i j k f) (assign (assign a j x) k y) ↔
      ∀ z ∈ M, z ∈ y ↔
        z ∈ x ∧ evaluateFormula M f (assign a i z) := by
  rw [cutSpecF, every_read]
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro _
  have sub := evaluation_agrees M (fresh_updates h a x y z)
  obtain ⟨ij, ik, jk, _, _⟩ := h
  rw [iff_read, evaluateFormula, evaluateFormula, evaluateFormula,
    sub]
  simp [assign, Ne.symm ij, Ne.symm ik, jk]

/-!
### 10.34  Exercise. Read the full instance

**Problem.** Show that the formula obtained by binding j
universally and k existentially in Section 10.33 evaluates
to separation for the stated formula and assignment.

**Difficulty.** ★★★★

**Conceptual hint.** The assignment may contain parameters
at indices other than i, j and k. Keep them fixed.

**Strategy.** Choose x in the outer universal clause. Compare
the two existential assertions using the very same y.

**Solution.** For each x in M, Section 9.40 interprets the
outer binder by insertion at j. The existential clause then
asks for y in M and updates the resulting assignment at k.
For each fixed y, the assertion left to check is precisely
the comparison of Section 10.33. Use its equivalence in
both directions while retaining y and its domain proof.
Quantifying over x proves the equivalence with the property
of Section 10.28. In particular the subset witness may
depend on x but is fixed before we test its members.
-/

theorem separation_read (M : Domain) (a : Nat → ZFSet.{0})
    {i j k : Nat} (h : FreshPair f i j k) :
    evaluateFormula M (separationF i j k f) a ↔ Separates M f i a := by
  rw [separationF, every_read]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  rw [evaluateFormula]
  exact exists_congr fun y => and_congr_right fun _ =>
    cut_spec_read M a h x y

/-!
### 10.35  Forcing every separation instance

**Theorem.** Suppose T is closed under children and cuts
and admits uniform supply. Fix an admissible assignment v.
For every formula f and variable i, each condition forces
the corresponding instance with the two fresh indices of
Section 10.31.

**Proof.** Use the semantic criterion of Section 9.38. Take
a filter B from that criterion. The two indices are fresh,
so Section 10.34 reduces the required evaluation to
separation in its value domain with parameters obtained by
evaluating v. For each k the name v at k represents the
corresponding parameter. Its membership in T follows from
admissibility. Apply Section 10.30 using these parameters,
the filter laws, uniform truth and the two closures.

This is one external theorem with f as an argument. It does
not add a quantifier over codes of formulas to the language.
The construction of a family satisfying the hypotheses
remains a separate issue.
-/

theorem forced_separation (closed : ClosedNames T)
    (build : CutClosed T) (supply : UniformSupply T)
    (hv : OnDomain T v) (p : P) (i : Nat) (f : Formula) :
    forcesFormula T
      (separationF i (firstFresh f i) (firstFresh f i + 1) f) v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen good _
  apply (separation_read _ _ (fresh_pair f i)).mpr
  have adm : ParametersIn (valueDomain B T) (value B ∘ v) :=
    fun k => ⟨v k, hv k, rfl⟩
  exact separation_scheme gen.1 good closed build f i _ adm

/-!
### 10.36  Exercise. Capture changes the answer

**Problem.** Show why the new source index must be fresh.
Choose a formula and a candidate so that also updating a
free parameter changes the candidate test itself.

**Difficulty.** ★★★

**Conceptual hint.** Use an equality atom with one entry
for the candidate and the other for the parameter.

**Strategy.** Assign the empty set everywhere and then
change just the parameter to its singleton.

**Solution.** Let the test compare zero and one for
equality. With the empty candidate inserted at zero and the
original assignment, both entries are empty. If one first
assigns the singleton of the empty set to index one and
then inserts the same candidate, the test compares the
empty set with its singleton. They differ because the
singleton contains the empty set while the empty set has
no members. The calculation works over any domain since
the atom has no search binder. It isolates the failed step
in Section 10.32 when one of the proposed fresh indices is
in fact free.
-/

theorem capture_changes_test (M : Domain) :
    let a : Nat → ZFSet.{0} := fun _ => ∅
    let f := Formula.equal 0 1
    evaluateFormula M f (assign a 0 ∅) ∧
      ¬ evaluateFormula M f (assign (assign a 1 {∅}) 0 ∅) := by
  refine ⟨rfl, ?_⟩
  change ¬ (∅ : ZFSet.{0}) = {∅}
  intro h
  have u : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) :=
    ZFSet.mem_singleton.mpr rfl
  rw [← h] at u
  exact ZFSet.notMem_empty _ u

/-!
### 10.37  Testing inclusion inside the domain

An internal power set must account for the subsets present
in the domain. First isolate the subset test. Say that x
is *contained in y inside M* if each z in M belonging to
x also belongs to y.

**Lemma.** For transitive M and x in M, internal containment
is equivalent to ambient inclusion of x in y. There is no
need to assume y in M for this particular comparison.

**Proof.** Suppose internal containment holds and take any
ambient z in x. Apply transitivity to x to place z in M.
Now the internal test at z supplies membership in y.
Conversely ambient inclusion gives membership in y for any
z in x, so in particular for the ones in M.

When this lemma is used with the quantifiers for power
sets, the tested subset must first be chosen in the domain.
Replacing its membership comparison by ambient inclusion
does not remove that restriction on the choice of subset.
-/

def containedIn (M : Domain) (x y : ZFSet.{0}) : Prop :=
  ∀ z ∈ M, z ∈ x → z ∈ y

theorem contained_iff (tr : TransitiveDomain M) (hx : x ∈ M) :
    containedIn M x y ↔ x ⊆ y := by
  rw [ZFSet.subset_def]
  constructor
  · intro test z hz
    exact test z (tr x hx z hz) hz
  · intro sub z _ hz
    exact sub hz

/-!
### 10.38  Exercise. Trim a candidate

**Problem.** Given two names t and s in T, construct from
the cut operation a name for the intersection of their
values. Prove that the value of s is recovered when it
is a subset of the value of t.

**Difficulty.** ★★★★

**Conceptual hint.** Use membership in the second set as
the test on members of the first.

**Strategy.** Use zero for the candidate, one for the
parameter, and the constant assignment of s. Assume child
closure and a filter with uniform truth.

**Solution.** The assignment is admissible since s lies
in T. By Section 10.27 membership of z in this cut asks
for membership in the value of t together with the test
at z. The variable at zero reads z and the one at one
still reads the value of s. This is the membership rule
for intersection, so extensionality gives equality. Under
the subset hypothesis intersection with the larger set
returns the smaller set. Applying this identity gives the
second assertion.
-/

def trimTree (T : Set (NameTree P)) (t s : NameTree P) :=
  cutTree T t 0 (.member 0 1) (fun _ => s)

theorem trim_value (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hs : s ∈ T) :
    value A (trimTree T t s) = value A t ∩ value A s := by
  have adm : OnDomain T (fun _ => s) := fun _ => hs
  rw [trimTree, cut_value ha good closed ht adm]
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sep, ZFSet.mem_inter]
  rfl

theorem trim_subset (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hs : s ∈ T) (h : value A s ⊆ value A t) :
    value A (trimTree T t s) = value A s := by
  rw [trim_value ha good closed ht hs]
  exact ZFSet.inter_eq_right_of_subset h

/-!
### 10.39  Collecting the trimmed names

Suppose L indexes T. For a fixed name t in T and condition p,
construct a tree with one slot for each index j, all labelled
p. In slot j place the cut from Section 10.38 formed with t
and the name at j. In particular the indexing type here
must be small enough to be the slot type of a name.

**Forward inclusion.** For a filter with uniform truth and
T closed under children, each member x of this tree's value
is a subset of the value of t. Indeed, a selected slot
identifies x with the value of its cut. The name placed
at index j lies in the range by that very index. Thus the
calculation of Section 10.38 applies, identifying x with
the intersection of the two values. Membership in this
intersection supplies membership in the first factor.

No separate assumption that p is selected was needed for
this inclusion. The initial membership witness already
came from a selected slot.
-/

def powerTree (L : I → NameTree P) (p : P) (t : NameTree P) :=
  guarded (fun _ : I => p)
    (fun j => trimTree (Set.range L) t (L j))

theorem power_forward (L : I → NameTree P) (ha : ForcingFilter A)
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (hx : x ∈ value A (powerTree L p t)) :
    x ⊆ value A t := by
  obtain ⟨j, _, e⟩ := (value_mem A _ x).mp hx
  change I at j
  change value A (trimTree (Set.range L) t (L j)) = x at e
  rw [← e, trim_value ha good closed ht (show L j ∈ Set.range L
    from ⟨j, rfl⟩), ZFSet.subset_def]
  intro z hz
  exact (ZFSet.mem_inter.mp hz).1

/-!
### 10.40  Which subsets are recovered?

Fix the setting of Section 10.39 and now assume the outer
label p belongs to the filter. Let x be an object of the
value domain and a subset of the value of t. Its domain
membership supplies a name s and an index j representing
s in the family. Replace s by that indexed name and x by
its value.

The cut in slot j has exactly this value by the second
calculation in Section 10.38. The index, the selection of p
and the equality of values witness membership in the new
tree's value. We did not need any enumeration of all
ambient subsets.

The *internal power set property* asks that each object x
of M have a witness u in M such that for every z in M,
membership of z in u is equivalent to internal containment
of z in x. Membership of the witness itself in M remains
to be checked.
-/

theorem power_reverse (L : I → NameTree P) (ha : ForcingFilter A)
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (hp : A p) (hx : x ∈ valueDomain A (Set.range L))
    (sub : x ⊆ value A t) : x ∈ value A (powerTree L p t) := by
  obtain ⟨s, ⟨j, rfl⟩, rfl⟩ := hx
  apply (value_mem A _ _).mpr
  have hj : L j ∈ Set.range L := ⟨j, rfl⟩
  exact ⟨j, hp, trim_subset ha good closed ht hj sub⟩

def PowersInside (M : Domain) : Prop :=
  ∀ x ∈ M, ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ containedIn M z x

/-!
### 10.41  Exercise. Put the witness in the domain

**Problem.** Complete the internal power set argument under
closure of the indexed range under children and under the
construction of Section 10.39. Assume a filter with uniform
truth for this range.

**Difficulty.** ★★★★★

**Conceptual hint.** A single outer label works simultaneously
for all the trimmed names.

**Strategy.** Choose any member p of the filter. Use the
internal containment lemma only after the subset candidate
is known to belong to the value domain.

**Solution.** Represent the input set by t. Construction
closure gives the new tree at p in the range, hence its
value is available as u. For z in the domain, transitivity
from Section 10.1 gives the comparison of Section 10.37.
The forward implication now follows from Section 10.39.
The converse uses p in the filter and the hypothesis that
z is in the domain, exactly as required in Section 10.40.
-/

def PowerClosed (L : I → NameTree P) : Prop :=
  ∀ p : P, ∀ t ∈ Set.range L, powerTree L p t ∈ Set.range L

theorem domain_powers (L : I → NameTree P) (ha : ForcingFilter A)
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (build : PowerClosed L) :
    PowersInside (valueDomain A (Set.range L)) := by
  obtain ⟨p, hp⟩ := ha.1
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨value A (powerTree L p t),
    ⟨powerTree L p t, build p t ht, rfl⟩, ?_⟩
  intro z hz
  rw [contained_iff (domain_transitive closed A) hz]
  exact ⟨power_forward L ha good closed ht,
    power_reverse L ha good closed ht hp hz⟩

/-!
### 10.42  The inner power set test

Place the input at zero, its proposed power set at one and
the candidate subset at two. To test inclusion bind three
universally around the implication from membership in two
to membership in zero. Section 9.40 interprets both the
universal binder and the implication. Updating three leaves
the two compared objects unchanged. The resulting property
is internal containment of the candidate in the input.

Next equate that test with membership of two in one using
the biconditional of Section 10.4. Bind two universally.
In each instance the chosen object now occupies two and
the input and proposed power set stay in place. The
assertion is exactly the required agreement on all
candidate subsets of the domain. A candidate that fails
the subset test must also fail the membership test.
-/

def subsetF : Formula := everyF 3 (arrowF (.member 3 2) (.member 3 0))

def powerSpecF : Formula := everyF 2 (iffF (.member 2 1) subsetF)

def powerF : Formula := everyF 0 (.someAt 1 powerSpecF)

theorem subset_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M subsetF a ↔ containedIn M (a 2) (a 0) := by
  simp only [subsetF, every_read, arrow_read]
  simp [evaluateFormula, assign, containedIn]

theorem power_spec_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M powerSpecF a ↔
      ∀ z ∈ M, z ∈ a 1 ↔ containedIn M z (a 0) := by
  simp only [powerSpecF, every_read, iff_read, subset_read]
  simp [evaluateFormula, assign]

/-!
### 10.43  From the witness to forcing

The full sentence quantifies universally over the input and
then existentially over its proposed power set. Substitute
the inner comparison of Section 10.42. For each x in M a
single u in M must pass that comparison for all candidates.
This gives the internal power set property of Section 10.40
in both directions.

Assume uniform supply for the indexed range, child closure
and closure under the construction of Section 10.39. The
semantic criterion of Section 9.38 reduces forcing of this
sentence at an admissible assignment to truth in the
specified filters. Each has the required filter laws and
uniform truth. Section 10.41 therefore supplies the property,
and our reading of the sentence gives evaluation.

This argument neither identifies u with the entire ambient
power set nor proves construction closure for a ground
model. In particular the external list L used to define
the tree would require justification in such an application.
-/

theorem power_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M powerF a ↔ PowersInside M := by
  rw [powerF, every_read]
  simp [evaluateFormula, power_spec_read, assign, PowersInside]

theorem forced_power (L : I → NameTree P)
    (closed : ClosedNames (Set.range L)) (build : PowerClosed L)
    (supply : UniformSupply (Set.range L))
    (hv : OnDomain (Set.range L) v) (p : P) :
    forcesFormula (Set.range L) powerF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen good _
  exact (power_read _ _).mpr (domain_powers L gen.1 good closed build)

/-!
### 10.44  A name for each number

Suppose we can name zero. Whenever we have named x, suppose
we can also name its successor, the set obtained by adding x
itself to its members. Starting with the empty set and
performing this operation any prescribed finite number of
times gives the *finite ordinals*. Write F(n) for the result
after n steps. Does this already give an object satisfying
infinity in the value domain?

The question distinguishes two uses of a natural number.
The index n belongs to our language of construction. The
object F(n) is a set. Our first goal is to determine every
member of that set without using any theory of infinite
ordinals.

By the definition of insertion, F(n) is a member of its
successor. This also distinguishes the two sets. If they
were equal, replacing the successor by F(n) in this
membership statement would contradict irreflexivity of
membership. This proves growth between neighbors. Comparing
distant stages will require more information.
-/

def finiteOrd : Nat → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (finiteOrd n) (finiteOrd n)

theorem finiteOrd_step (n : Nat) :
    finiteOrd n ∈ finiteOrd (n + 1) ∧
      finiteOrd n ≠ finiteOrd (n + 1) := by
  have h : finiteOrd n ∈ finiteOrd (n + 1) :=
    ZFSet.mem_insert _ _
  refine ⟨h, fun e => ?_⟩
  rw [← e] at h
  exact ZFSet.mem_irrefl _ h

/-!
### 10.45  The contents of a finite stage

**Proposition.** A set x belongs to F(n) precisely when x is
F(k) for some k strictly below n.

**Proof.** Induct on the stage. At zero, membership in the
empty set and the existence of an earlier natural number
are both impossible. For the successor, insertion allows two
cases. Equality to F(n) supplies index n. Membership in F(n)
supplies an earlier index by induction, still below the new
bound.

Conversely, an index strictly below the successor of n is
at most n. In case of strict inequality the induction
hypothesis gives membership in the old set, which persists
under insertion. Equality gives exactly the added point.
The orientation of equality in the witness is from F(k)
to x. The test for insertion reads it in reverse.
-/

theorem finiteOrd_mem (x : ZFSet.{0}) (n : Nat) :
    x ∈ finiteOrd n ↔ ∃ k < n, finiteOrd k = x := by
  induction n with
  | zero =>
    exact ⟨fun h => False.elim (ZFSet.notMem_empty _ h),
      fun ⟨k, hk, _⟩ => False.elim (Nat.not_lt_zero k hk)⟩
  | succ n ih =>
    rw [finiteOrd, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (e | ⟨k, hk, e⟩)
      · exact ⟨n, Nat.lt_succ_self _, e.symm⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, e⟩
    · rintro ⟨k, hk, e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
      · exact Or.inr ⟨k, h, e⟩
      · exact Or.inl e.symm

/-!
### 10.46  Exercise. Recover the order

**Problem.** Prove that F is injective and that membership
of F(i) in F(j) is equivalent to strict inequality of indices.

**Difficulty.** ★★★

**Conceptual hint.** Use irreflexivity before trying to
identify the witness in Section 10.45.

**Strategy.** Split a proposed equality by trichotomy of
the indices. Then return to the membership test.

**Solution.** If i is smaller, F(i) belongs to F(j) by
Section 10.45. Equality gives self-membership of F(j).
If j is smaller the reversed membership gives the same
contradiction. Thus the indices coincide. Now membership
supplies a k below j with F(k) equal to F(i), so injectivity
gives k equal to i. Conversely i itself is a witness when
i is smaller than j.
-/

theorem finiteOrd_injective : Function.Injective finiteOrd := by
  intro i j e
  rcases Nat.lt_trichotomy i j with h | h | h
  · have u := (finiteOrd_mem (finiteOrd i) j).mpr ⟨i, h, rfl⟩
    rw [e] at u
    exact False.elim (ZFSet.mem_irrefl _ u)
  · exact h
  · have u := (finiteOrd_mem (finiteOrd j) i).mpr ⟨j, h, rfl⟩
    rw [e] at u
    exact False.elim (ZFSet.mem_irrefl _ u)

theorem finiteOrd_order (i j : Nat) :
    finiteOrd i ∈ finiteOrd j ↔ i < j := by
  rw [finiteOrd_mem]
  constructor
  · rintro ⟨k, h, e⟩
    rwa [← finiteOrd_injective e]
  · exact fun h => ⟨i, h, rfl⟩

/-!
### 10.47  A transitive domain made of numbers

Take as domain just the range of F. It is transitive.
Indeed, write an object in the range as F(n). Each member
is F(k) for an earlier k by Section 10.45 and so is in the
range again. This supplies every finite stage without
adding anything beyond them.

Is this example relevant to names? Fix an active label b
and consider the range of the function sending n to the
check name of F(n) at b. Every object in its value domain
comes from one of those names. Section 7.3 evaluates the
name to F(n), which proves one inclusion. For the other,
a witness n for membership in the range of F gives the
required name at that same index.

These are two different transitivity questions. We have
proved transitivity for the sets obtained by evaluation.
This calculation makes no closure claim about the chosen
presentations of the check names.
-/

def finitePart : Domain := Set.range finiteOrd

theorem finitePart_transitive : TransitiveDomain finitePart := by
  rintro _ ⟨n, rfl⟩ y hy
  obtain ⟨k, _, e⟩ := (finiteOrd_mem y n).mp hy
  exact ⟨k, e⟩

theorem finitePart_values {B : X → Prop} {b : X} (hb : B b) :
    valueDomain B (Set.range fun n => checkName b (finiteOrd n)) =
      finitePart := by
  ext z
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, (check_eval hb _).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, check_eval hb _⟩

/-!
### 10.48  Exercise. Every stage and no witness

**Problem.** Call a set *inductive* if it contains the empty
set and, with each member z, also contains the result of
inserting z into itself. Show that every inductive set
contains every finite ordinal. Deduce that the domain of
Section 10.47 has no inductive object.

**Difficulty.** ★★★★

**Conceptual hint.** Distinguish being in the domain from
being a member of an object in that domain.

**Strategy.** Induct on an external index. If a candidate
is F(n), specialize the resulting statement at n itself.

**Solution.** Stage zero belongs to the candidate by its
first property. Given membership of a stage, the second
property gives membership of its successor. Thus F(n)
belongs to any inductive set, for each n. If the set itself
were F(n), it would belong to itself, which is impossible.
The domain contains every stage individually, yet none of
its objects can serve as the required collection.
-/

def InductiveObject (x : ZFSet.{0}) : Prop :=
  ∅ ∈ x ∧ ∀ z ∈ x, insert z z ∈ x

theorem contains_ordinals (h : InductiveObject x) (n : Nat) :
    finiteOrd n ∈ x := by
  induction n with
  | zero => exact h.1
  | succ n ih => exact h.2 _ ih

theorem finitePart_fails : ¬ ∃ x ∈ finitePart, InductiveObject x := by
  rintro ⟨_, ⟨n, rfl⟩, h⟩
  exact ZFSet.mem_irrefl _ (contains_ordinals h n)

/-!
### 10.49  One root for all stages

The previous construction supplied a family from outside
the domain. To turn the family into one object, add a new
root with one slot for each natural number. Its child at n
is the check name of F(n), and each edge has the same
label b as the child presentation. Call the resulting name
the collector at b.

**Membership test.** If b is selected, the members of the
collector's value are exactly the objects of the finite
domain. To see the forward inclusion, a membership witness
chooses an index n and identifies the observed object with
the value of the child. Check evaluation at b identifies
that value with F(n).

For the converse, begin with a witness n for the given
finite ordinal. Use n as the slot, selection of b as the
edge test and check evaluation followed by the witnessing
equality as the value test. At this stage we need only
one selected label. We have not assumed that the ambient
family of names contains this new tree.
-/

noncomputable def collectOrd (b : X) : NameTree X :=
  guarded (fun _ : Nat => b) (fun n => checkName b (finiteOrd n))

theorem collectOrd_mem {B : X → Prop} {b : X} (hb : B b)
    (z : ZFSet.{0}) : z ∈ value B (collectOrd b) ↔ z ∈ finitePart := by
  rw [value_mem]
  constructor
  · rintro ⟨n, _, e⟩
    change Nat at n
    change value B (checkName b (finiteOrd n)) = z at e
    rw [check_eval hb] at e
    exact ⟨n, e⟩
  · rintro ⟨n, e⟩
    exact ⟨n, hb, (check_eval hb (finiteOrd n)).trans e⟩

/-!
### 10.50  The least inductive object

**Theorem.** Under an active label the collector evaluates
to an inductive set contained in every inductive set.

**Proof.** The empty set occurs at slot zero by
Section 10.49. For a member z, that same test writes z
as F(n). The successor of z occurs at slot n plus one.
These two observations give the two clauses of
inductiveness. Only the existence of a slot matters.
Its uniqueness is unnecessary for this argument.

Now let x be an arbitrary inductive set. A member of
the value has a finite index n. By the induction of
Section 10.48, F(n) lies in x. This proves containment
for every choice of x.

Notice how the two inductions have been separated.
Selection of the next slot proves closure of one
particular set. Induction on an index proves that any
competitor must include the element at that slot.
-/

theorem collectOrd_inductive {B : X → Prop} {b : X} (hb : B b) :
    InductiveObject (value B (collectOrd b)) := by
  refine ⟨(collectOrd_mem hb _).mpr ⟨0, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨n, rfl⟩ := (collectOrd_mem hb z).mp hz
  exact (collectOrd_mem hb _).mpr ⟨n + 1, rfl⟩

theorem collectOrd_least {B : X → Prop} {b : X} (hb : B b)
    (h : InductiveObject x) : value B (collectOrd b) ⊆ x := by
  rw [ZFSet.subset_def]
  intro z hz
  obtain ⟨n, rfl⟩ := (collectOrd_mem hb z).mp hz
  exact contains_ordinals h n

/-!
### 10.51  Exercise. The common label fails

**Problem.** Evaluate the collector when its common label
is rejected. Determine precisely when its value
is inductive for an arbitrary selector.

**Difficulty.** ★★★

**Conceptual hint.** Look at the first edge, before
attempting to evaluate any check name.

**Strategy.** Prove emptiness by extensionality. For the
reverse implication about selection, use only the zero
clause of inductiveness.

**Solution.** Any purported member of the value supplies
a selected slot. Its label must be b, contradicting
rejection. Conversely, membership in the empty set is
impossible. The two sets therefore have the same members.
If the value is inductive, the empty set belongs to it,
so the corresponding slot exhibits selection of b.
When b is selected, Section 10.50 already proves
inductiveness. No assumption about directedness enters
either implication.
-/

theorem collectOrd_off {B : X → Prop} {b : X} (hb : ¬ B b) :
    value B (collectOrd b) = ∅ := by
  apply ZFSet.ext
  intro z
  rw [value_mem]
  exact ⟨fun ⟨_, h, _⟩ => False.elim (hb h),
    fun h => False.elim (ZFSet.notMem_empty _ h)⟩

theorem collectOrd_iff {B : X → Prop} {b : X} :
    InductiveObject (value B (collectOrd b)) ↔ B b := by
  refine ⟨?_, fun hb => collectOrd_inductive hb⟩
  intro h
  obtain ⟨_, hb, _⟩ := (value_mem B _ _).mp h.1
  exact hb

/-!
### 10.52  Recognizing a successor from inside

To express infinity in the language of Chapter 9, we
must replace insertion by membership and equality. For
x and y in M, test every z in M. Ask whether membership
in y is equivalent to equality with x or membership in x.
Call this relation the internal successor test.

**Lemma.** In a transitive domain this test is equivalent
to equality of y with the successor of x. For a member of
y, transitivity places the member in M, where the test
applies. Conversely, the newly inserted element x is
already in M and every old member of x lies in M by
transitivity. The test puts either kind of object into y.
Extensionality proves the equality.

For the other implication, substitute the successor
for y. The membership rule for insertion is precisely
the desired test at each point. That direction needs
no appeal to transitivity.
-/

def IsNext (M : Domain) (x y : ZFSet.{0}) : Prop :=
  ∀ z ∈ M, z ∈ y ↔ z = x ∨ z ∈ x

theorem next_iff (tr : TransitiveDomain M) (hx : x ∈ M)
    (hy : y ∈ M) : IsNext M x y ↔ y = insert x x := by
  constructor
  · intro test
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff]
    constructor
    · exact fun hz => (test z (tr y hy z hz)).mp hz
    · rintro (rfl | hz)
      · exact (test x hx).mpr (Or.inl rfl)
      · exact (test z (tr x hx z hz)).mpr (Or.inr hz)
  · rintro rfl z _
    exact ZFSet.mem_insert_iff

/-!
### 10.53  Recognizing the starting point

For a proposed inductive set w in M, split the internal
test into two parts. The zero clause asks for a member
of w in M with no members visible in M. The step clause
asks, for each member in M, for a successor in M that
is again in w. Use Section 10.52 to specify a successor.

**Zero clause.** In a transitive domain this first test
means exactly that the empty set belongs to w. Indeed,
a witness y has no visible members. Every actual member
of y would be visible by transitivity, so y has none.
Extensionality gives equality with the empty set and
we can substitute into the witnessed membership.

Conversely, if w contains the empty set, transitivity
puts the empty set in M. Choose it. There are no members
to test, even in the ambient universe.
-/

def HasZero (M : Domain) (w : ZFSet.{0}) : Prop :=
  ∃ x ∈ M, x ∈ w ∧ ∀ z ∈ M, z ∉ x

def HasSteps (M : Domain) (w : ZFSet.{0}) : Prop :=
  ∀ x ∈ M, x ∈ w → ∃ y ∈ M, y ∈ w ∧ IsNext M x y

theorem zero_iff (tr : TransitiveDomain M) (hx : x ∈ M) :
    HasZero M x ↔ ∅ ∈ x := by
  constructor
  · rintro ⟨y, hy, h, test⟩
    have e : y = ∅ := by
      apply ZFSet.ext
      intro z
      exact ⟨fun hz => False.elim (test z (tr y hy z hz) hz),
        fun hz => False.elim (ZFSet.notMem_empty _ hz)⟩
    rwa [← e]
  · exact fun h => ⟨∅, tr x hx _ h, h,
      fun z _ => ZFSet.notMem_empty z⟩

/-!
### 10.54  Exercise. Where is the successor?

**Problem.** Show that in a transitive domain the internal
step test for an object w is equivalent to actual closure
of w under successors. Combine this with the zero clause.

**Difficulty.** ★★★★

**Conceptual hint.** The successor supplied by the test
has a specification. It must still be identified.

**Strategy.** Use transitivity on w twice, first on the
input and then, in the converse, on its successor.

**Solution.** Each member z of w is in the domain.
Apply the test to obtain y in the domain and in w.
By Section 10.52 this y is the actual successor of z,
so that successor belongs to w. Conversely, actual closure
puts the successor in w and hence in the domain. Choose it
and use the reverse direction of the same lemma. Taking
the conjunction with Section 10.53 gives exactly
inductiveness.
-/

theorem steps_iff (tr : TransitiveDomain M) (hx : x ∈ M) :
    HasSteps M x ↔ ∀ z ∈ x, insert z z ∈ x := by
  constructor
  · intro test z hz
    have h := tr x hx z hz
    obtain ⟨y, hy, member, spec⟩ := test z h hz
    rwa [← (next_iff tr h hy).mp spec]
  · intro step z h hz
    have m := step z hz
    exact ⟨_, tr x hx _ m, m, (next_iff tr h (tr x hx _ m)).mpr rfl⟩

theorem internal_inductive (tr : TransitiveDomain M) (hx : x ∈ M) :
    HasZero M x ∧ HasSteps M x ↔ InductiveObject x :=
  and_congr (zero_iff tr hx) (steps_iff tr hx)

/-!
### 10.55  A register for each role

Use position zero for the proposed inductive set, one for
a member, two for its proposed successor and three for a
test object. The first subformula chooses an object in
position one and tests its membership in position zero.
It then quantifies over three, denying membership of the
test object in one.

**Calculation.** The first binder ranges over M and leaves
position zero intact. The inner binder changes neither
zero nor one. Evaluation therefore gives exactly the
internal zero clause of Section 10.53.

For the successor comparison bind only three. The two
sides of the biconditional read as membership in position
two and the disjunction of equality with position one
and membership in position one. Evaluation of the
biconditional and disjunction gives the internal successor
test with the specified arguments. There is no insertion
symbol in either formula.
-/

def zeroInF : Formula :=
  .someAt 1 (.both (.member 1 0) (everyF 3 (.neg (.member 3 1))))

def nextF : Formula :=
  everyF 3 (iffF (.member 3 2) (eitherF (.equal 3 1) (.member 3 1)))

theorem zero_in_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M zeroInF a ↔ HasZero M (a 0) := by
  rw [zeroInF, evaluateFormula]
  simp only [evaluateFormula, every_read]
  simp [assign, HasZero]

theorem next_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M nextF a ↔ IsNext M (a 1) (a 2) := by
  simp only [nextF, every_read, iff_read, either_read]
  simp [evaluateFormula, assign, IsNext]

/-!
### 10.56  Binding the collection

Quantify universally over position one. Only when this
object belongs to the proposed collection do we demand
a witness at position two. The witness must belong to
that same collection and pass the comparison in
Section 10.55. The choice at position two is inside the
universal quantifier. It may depend on the input.

**Calculation.** The implication is evaluated at the
updated input. The existential update preserves both
the input and the collection. By the successor
calculation the consequent says precisely that some
successor in the domain belongs to the collection.
This yields the step clause, in both directions.

Finally choose the collection at position zero and
require both tests there. Reassignment in the zero test
has scope only in that conjunct. Both tests read the
same collection, giving one witness in the domain
satisfying both clauses. This calculation holds even
when the domain is empty.
-/

def stepsF : Formula :=
  everyF 1 (arrowF (.member 1 0) (.someAt 2 (.both (.member 2 0) nextF)))

def infinityF : Formula := .someAt 0 (.both zeroInF stepsF)

theorem steps_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M stepsF a ↔ HasSteps M (a 0) := by
  simp only [stepsF, every_read, arrow_read]
  simp [evaluateFormula, next_read, assign, HasSteps]

theorem infinity_read (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M infinityF a ↔ ∃ w ∈ M, HasZero M w ∧ HasSteps M w := by
  rw [infinityF, evaluateFormula]
  simp [evaluateFormula, zero_in_read, steps_read, assign]

/-!
### 10.57  Exercise. Refute the sentence itself

**Problem.** Translate the calculation of Section 10.56
to the ambient notion of inductiveness for transitive
domains. Show that the domain consisting of the finite
ordinals refutes the infinity sentence at every assignment.

**Difficulty.** ★★★★

**Conceptual hint.** The two clauses must be transferred
for the very same object.

**Strategy.** Keep the outer witness fixed and use
Section 10.54 in both directions. Then apply the earlier
counterexample.

**Solution.** From truth choose w in the domain satisfying
both tests. Their conjunction gives inductiveness by
transitivity. In reverse, keep the given inductive object
as witness. The same equivalence supplies the tests.
The finite domain is transitive by Section 10.47 but has
no inductive object by Section 10.48. Hence evaluation
fails there regardless of the initial assignment.
This last conclusion concerns the sentence with its
actual binders.
-/

theorem infinity_iff (tr : TransitiveDomain M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M infinityF a ↔ ∃ w ∈ M, InductiveObject w := by
  rw [infinity_read]
  constructor
  · rintro ⟨w, hw, hw'⟩
    exact ⟨w, hw, (internal_inductive tr hw).mp hw'⟩
  · rintro ⟨w, hw, hw'⟩
    exact ⟨w, hw, (internal_inductive tr hw).mpr hw'⟩

theorem finitePart_refutes (a : Nat → ZFSet.{0}) :
    ¬ evaluateFormula finitePart infinityF a :=
  fun h => finitePart_fails ((infinity_iff finitePart_transitive a).mp h)

/-!
### 10.58  Two ways to force infinity

Assume closure under children, uniform supply and an
admissible assignment. If the family contains the
collector at every label, every condition forces infinity.
Indeed, test any filter required by Section 9.38. Select
one of its labels. The collector at that label belongs
to the family and has inductive value by Section 10.50.
The value domain is transitive by Section 10.1, so
Section 10.57 proves truth there.

**Alternative with a greatest condition.** It suffices to
include just the collector at a greatest condition p. In
each test filter pick any q. Since q extends p, weakening
puts p in the filter. Now the one admitted collector has inductive
value in every such filter, and the same truth
criterion applies at any starting condition r.

The second argument uses an order hypothesis to reduce
the number of names required. Neither argument derives
admission of the collector from admission of its children.
-/

theorem forces_infinity (closed : ClosedNames T)
    (build : ∀ b : P, collectOrd b ∈ T)
    (supply : UniformSupply T) (hv : OnDomain T v) (p : P) :
    forcesFormula T infinityF v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen _ _
  obtain ⟨b, hb⟩ := gen.1.1
  apply (infinity_iff (domain_transitive closed B) _).mpr
  exact ⟨_, ⟨collectOrd b, build b, rfl⟩, collectOrd_inductive hb⟩

theorem infinity_from_top (closed : ClosedNames T)
    (build : collectOrd p ∈ T) (top : ∀ q, q ≤ p)
    (supply : UniformSupply T) (hv : OnDomain T v) (r : P) :
    forcesFormula T infinityF v r := by
  apply (uniform_semantics supply hv _ r).mpr
  intro B gen _ _
  obtain ⟨q, hq⟩ := gen.1.1
  have hp := gen.1.2.1 p q hq (top q)
  apply (infinity_iff (domain_transitive closed B) _).mpr
  exact ⟨_, ⟨collectOrd p, build, rfl⟩, collectOrd_inductive hp⟩

end MathBooks.Forcing
