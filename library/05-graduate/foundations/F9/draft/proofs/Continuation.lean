import MathBooks.Forcing

set_option doc.verso.suggestions false
set_option warningAsError true

namespace MathBooks.Forcing

variable {P : Type} [Preorder P] {I X : Type}
variable {T : Set (NameTree P)} {A : P → Prop}
variable {t : NameTree P} {v : Nat → NameTree P}
variable {f : Formula} {M : Domain} {x y : ZFSet.{0}}
universe uG
variable {Y : Type uG}

/-!
# Forcing
## 10. Preservation of axioms
-/

/-!
### 10.70  How much can one witness tell us?

In Section 10.66 the last step used single-valuedness.
Erase that hypothesis. Does the position constructed in
Section 10.65 still tell us anything about the proposed
output? The right question is whether the position keeps
a witness for the *input* that led us there.

Say u *collects* outputs on x if it meets two requirements.
Whenever a member z of x has some related output in the
domain, u contains a domain output related to z. Also,
every member of u is in the domain and comes from some
input in x. This second clause discards spurious elements.
Both clauses allow inputs without any related output.

An exact image collects. Indeed, given a witness y at z,
the forward test for building membership in the image
puts that very y into it. Conversely the membership
specification provides a related input for each member.
Neither step uses uniqueness.
-/

def Collects (M : Domain) (f : Formula) (a : Nat → ZFSet.{0})
    (x u : ZFSet.{0}) : Prop :=
  (∀ z ∈ x, (∃ y ∈ M, Relates M f a z y) →
    ∃ b ∈ u, b ∈ M ∧ Relates M f a z b) ∧
  ∀ b ∈ u, b ∈ M ∧ ∃ z ∈ x, Relates M f a z b

theorem image_collects {a : Nat → ZFSet.{0}} {u : ZFSet.{0}}
    (h : IsImage M f a x u) : Collects M f a x u := by
  constructor
  · rintro z hz ⟨y, hy, r⟩
    exact ⟨y, (h y).mpr ⟨hy, z, hz, r⟩, hy, r⟩
  · exact fun b => (h b).mp

/-!
### 10.71  Reading the output tree again

**Proposition.** Retain uniform truth, the filter laws,
child closure and admissibility of the source and
parameters. For any relation its output tree evaluates
to a collection in the sense of Section 10.70.

**Proof.** Take an input z in the source value with some
related output y in the domain. Section 10.65 finds a
selected position with input value z. Take the output
chosen there. Its name is in the family by Section 10.62,
so its value belongs to the domain. Selection makes this
value a member of the output. Section 10.63 shows that it
is related to the input value, which is z.

The second requirement is precisely Section 10.64.
No step had to identify the chosen value with y. When
several outputs work, membership of the particular y
we started with is still undecided by this proof.
-/

theorem output_collects (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (f : Formula) :
    Collects (valueDomain A T) f (value A ∘ v) (value A t)
      (value A (outputTree T t f v)) := by
  constructor
  · rintro z hz ⟨y, hy, r⟩
    obtain ⟨d, hd, e⟩ := output_slot ha good closed ht hv hy hz r
    have test := selected_output good closed ht hv d hd
    rw [e] at test
    exact ⟨value A (pickOutput d), (value_mem A _ _).mpr ⟨d, hd, rfl⟩,
      ⟨_, (picked d).1, rfl⟩, test⟩
  · exact fun _ => output_forward ha good closed ht hv

/-!
### 10.72  Exercise. An alternative proof of exactness

**Problem.** Prove that any collection for a single-valued
relation is an exact image. Use this abstract implication
to recover Section 10.67 by a second route.

**Difficulty.** ★★★

**Conceptual hint.** One direction of the image test is
already a clause of the collection property.

**Strategy.** For the reverse inclusion use the given
output as evidence that the input has an output at all.

**Solution.** Membership implies legitimacy by the second
clause. In reverse, take y in the domain related to a
member z of the source. The first clause gives b in the
collection and domain related to z. Single-valuedness
gives b equal to y. Substitution proves the required
membership. Apply this argument to the collection of
Section 10.71. The proof splits the earlier calculation
into one statement about guards and a separate statement
about relations on sets.
-/

theorem collected_image {a : Nat → ZFSet.{0}} {u : ZFSet.{0}}
    (h : Collects M f a x u) (uniq : SingleOn M f a x) :
    IsImage M f a x u := by
  intro y
  refine ⟨h.2 y, ?_⟩
  rintro ⟨hy, z, hz, rel⟩
  obtain ⟨b, hb, inM, seen⟩ := h.1 z hz ⟨y, hy, rel⟩
  rwa [← uniq z hz b inM y hy seen rel]

theorem output_via_collection (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v)
    (uniq : SingleOn (valueDomain A T) f (value A ∘ v) (value A t)) :
    IsImage (valueDomain A T) f (value A ∘ v) (value A t)
      (value A (outputTree T t f v)) :=
  collected_image (output_collects ha good closed ht hv f) uniq

/-!
### 10.73  One input with many outputs

Take the domain of finite ordinals from Section 10.47
and take F(1) as the source. Use as the relation the
formula saying that the input equals itself. This is a
binary relation even though its formula ignores the
second register. At every pair of arguments the test
reduces to equality of one value with itself.

**Counterexample.** The relation is not single valued on
this source. Indeed, F(0) belongs to F(1) by the successor
calculation in Section 10.44. The two outputs F(0) and
F(1) belong to the domain by their respective indices.
Both pass the test at that same input. Single-valuedness
would equate these outputs, contradicting the second
part of Section 10.44.

The example isolates a question of size. An adequate
collection is allowed to be very small, even if the
entire range of the relation would exhaust the domain.
-/

def allOutputs : Formula := .equal 0 0

theorem all_relations (M : Domain) (a : Nat → ZFSet.{0}) (z b : ZFSet.{0}) :
    Relates M allOutputs a z b := by
  unfold Relates allOutputs
  rw [evaluateFormula]

theorem all_not_single (a : Nat → ZFSet.{0}) :
    ¬ SingleOn finitePart allOutputs a (finiteOrd 1) := by
  intro h
  have zero := (finiteOrd_step 0).1
  have e := h _ zero _ ⟨0, rfl⟩ _ ⟨1, rfl⟩
    (all_relations _ _ _ _) (all_relations _ _ _ _)
  exact (finiteOrd_step 0).2 e

/-!
### 10.74  Exercise. A collection without an image

**Problem.** For Section 10.73 find a collecting object
in the domain. Prove that no object of that domain is
an exact image.

**Difficulty.** ★★★★

**Conceptual hint.** A constant choice can work at every
input. An exact image would have to contain itself.

**Strategy.** Try F(1) as the collection, then test the
image specification on its own proposed witness.

**Solution.** F(1) is in the domain by index one. Use
F(0) as output at every input. It belongs to both F(1)
and the domain and passes the relation. Every member
of F(1) lies in the domain by transitivity and is related
to the input F(0). Thus F(1) collects. Suppose now that
u in this domain is an exact image. Since F(0) is an
input and u itself is an allowed output, the image test
gives membership of u in u. This contradicts irreflexivity.
-/

theorem small_collection (a : Nat → ZFSet.{0}) :
    finiteOrd 1 ∈ finitePart ∧
      Collects finitePart allOutputs a (finiteOrd 1) (finiteOrd 1) := by
  refine ⟨⟨1, rfl⟩, ?_⟩
  have zero := (finiteOrd_step 0).1
  constructor
  · intro z _ _
    exact ⟨_, zero, ⟨0, rfl⟩, all_relations _ _ _ _⟩
  · intro b hb
    exact ⟨finitePart_transitive _ ⟨1, rfl⟩ b hb,
      _, zero, all_relations _ _ _ _⟩

theorem no_all_image (a : Nat → ZFSet.{0}) :
    ¬ ∃ u ∈ finitePart, IsImage finitePart allOutputs a (finiteOrd 1) u := by
  rintro ⟨u, hu, h⟩
  exact ZFSet.mem_irrefl u ((h u).mpr
    ⟨hu, _, (finiteOrd_step 0).1, all_relations _ _ _ _⟩)

/-!
### 10.75  Transferring collection

**Theorem.** Assume child closure, closure under the output
construction, a filter and uniform truth. Each formula
with parameters in the value domain has a collecting
object there on each source object of the domain.

**Proof.** Represent the parameter assignment by an
admissible sequence of names using Section 10.29. The
given source has some representing name t. At these
parameters and at t the output construction produces a
tree belonging to the family by the closure hypothesis.
Its value is therefore available as an object of the
domain. It has the required two properties by
Section 10.71.

This proof works for arbitrary relations. Applying
Section 10.72 to a single-valued one gives the route
back to Replacement. For the next step we need to see
what single-valuedness itself looks like as a formula.
One output register will have to serve twice.
-/

theorem collection_in_domain (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (build : OutputClosed T) (f : Formula) {a : Nat → ZFSet.{0}}
    (adm : ParametersIn (valueDomain A T) a)
    (hx : x ∈ valueDomain A T) :
    ∃ w ∈ valueDomain A T, Collects (valueDomain A T) f a x w := by
  obtain ⟨v, hv, rfl⟩ := lift_parameters adm
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨_, ⟨_, build t ht f v hv, rfl⟩,
    output_collects ha good closed ht hv f⟩

/-!
### 10.76  Two rules for moving assignments

We will store an output in a temporary position while
reusing the output register. Two elementary rules
control this operation.

**Commutation.** Updates at different positions commute.
Compare the assignments at k. At the first position the
second update misses, and both readings give the first
entry. Away from the first position, the second position
gives the second entry in either order. Off both positions
both updates miss and we recover the old assignment.
Function extensionality now gives the identity.

**Irrelevance.** Changing a position that is not free in a
formula preserves its truth. Indeed each free index differs
from the updated position. At every such index the old
entry is preserved, and Section 9.25 applies. The first
rule compares entire assignments. This second rule can
apply even when they disagree somewhere.
-/

theorem swap_assign (a : Nat → Y) {i j : Nat} (h : i ≠ j) (b c : Y) :
    assign (assign a i b) j c = assign (assign a j c) i b := by
  funext k
  by_cases e : k = i
  · subst k
    rw [unassigned _ _ h, assigned, assigned]
  · rw [unassigned _ _ e]
    by_cases u : k = j
    · subst k
      rw [assigned, assigned]
    · rw [unassigned _ _ u, unassigned _ _ u, unassigned _ _ e]

theorem ignore_fresh {k : Nat} (hk : ¬ Free k f)
    (M : Domain) (a : Nat → ZFSet.{0}) (b : ZFSet.{0}) :
    evaluateFormula M f (assign a k b) ↔ evaluateFormula M f a := by
  apply evaluation_agrees M
  intro i hi
  exact unassigned _ _ fun e => hk (e ▸ hi)

/-!
### 10.77  Exercise. Reserve two registers

**Problem.** Find distinct positions j and k different
from zero and one and absent from the free indices of f.
Prove that a change at a nonfree position preserves the
relation defined by f on given arguments.

**Difficulty.** ★★★

**Conceptual hint.** Use the fresh pair of Section 10.31
with the output index as the distinguished index.

**Strategy.** Check the lower bound two. For invariance
compare the two assignments after installing both arguments.

**Solution.** The first proposed index is the maximum of
the width and two. The next is one larger. They therefore
miss zero, and Section 10.31 gives every other condition.
For invariance, a free index cannot be the changed position.
The two assignments agree there before the updates. After
the updates either both read the same new argument or
both still agree there. Apply Section 9.25.
-/

def Spare (f : Formula) (j k : Nat) : Prop :=
  FreshPair f 1 j k ∧ 0 ≠ j ∧ 0 ≠ k

theorem spare_indices (f : Formula) :
    Spare f (firstFresh f 1) (firstFresh f 1 + 1) := by
  have b : 2 ≤ firstFresh f 1 := le_max_right (width f) 2
  have h : 0 < firstFresh f 1 := lt_of_lt_of_le (by decide : 0 < 2) b
  exact ⟨fresh_pair f 1, ne_of_lt h, ne_of_lt (Nat.lt_succ_of_lt h)⟩

theorem relates_fresh {j : Nat} (h : ¬ Free j f)
    (M : Domain) (a : Nat → ZFSet.{0}) (u z b : ZFSet.{0}) :
    Relates M f (assign a j u) z b ↔ Relates M f a z b := by
  unfold Relates
  apply evaluation_agrees M
  intro i hi
  have ne : i ≠ j := fun e => h (e ▸ hi)
  simp [assign, ne]

/-!
### 10.78  Compare a second output

Write b in position one and copy it to a fresh position k.
The comparison formula quantifies a new candidate c in
position one and requires that, if f holds, the saved
entry equals the new candidate. Here and below a fresh
position for this comparison differs from one and is
not free in f.

**Reading.** The universal quantifier ranges over c in
the domain. Updating one leaves k equal to b and puts
c at one. Thus the equality test reads b equal to c.
For the antecedent, move the update at k past the last
update at one by Section 10.76. The two consecutive
updates at one collapse to the last by Section 9.2.
Finally the update at k disappears from evaluation
by irrelevance. What remains is f evaluated with only
the new output c installed.

This comparison describes a property of b. The next
formula must arrange the copy without using any extra
operation in the language.
-/

def compareF (k : Nat) (f : Formula) : Formula :=
  everyF 1 (arrowF f (.equal k 1))

theorem compare_read {k : Nat} (hk : 1 ≠ k) (fresh : ¬ Free k f)
    (M : Domain) (a : Nat → ZFSet.{0}) (b : ZFSet.{0}) :
    evaluateFormula M (compareF k f) (assign (assign a 1 b) k b) ↔
      ∀ c ∈ M, evaluateFormula M f (assign a 1 c) → b = c := by
  rw [compareF, every_read]
  apply forall_congr'
  intro c
  apply imp_congr_right
  intro _
  rw [arrow_read, evaluateFormula, assigned, unassigned _ _ (Ne.symm hk),
    assigned, swap_assign _ (Ne.symm hk), shadow, ignore_fresh fresh]

/-!
### 10.79  Exercise. Save by quantifying

**Problem.** Suppose b belongs to M and is installed at
one. Express the copy to k by quantifying universally at
k and requiring the comparison only when k equals one.
Prove that this yields Section 10.78.

**Difficulty.** ★★★★

**Conceptual hint.** The equality guard makes only one
choice of the universally quantified object relevant.

**Strategy.** Specialize the universal test at b. In the
converse direction extract equality before substitution.

**Solution.** Because b is in M we may specialize at b.
The updated register k reads b and register one is
unchanged, so the guard holds and gives the desired
comparison. Conversely take any z in M satisfying the
guard. The two reads give z equal to b. Substitute and
apply the reverse direction of Section 10.78. No copy
operation was added to the syntax.
-/

def saveF (k : Nat) (f : Formula) : Formula :=
  everyF k (arrowF (.equal k 1) (compareF k f))

theorem save_read {k : Nat} (hk : 1 ≠ k) (fresh : ¬ Free k f)
    (M : Domain) (a : Nat → ZFSet.{0}) (b : ZFSet.{0}) (hb : b ∈ M) :
    evaluateFormula M (saveF k f) (assign a 1 b) ↔
      ∀ c ∈ M, evaluateFormula M f (assign a 1 c) → b = c := by
  rw [saveF, every_read]
  constructor
  · intro h
    apply (compare_read hk fresh M a b).mp
    apply (arrow_read M _).mp (h b hb)
    rw [evaluateFormula, assigned, unassigned _ _ hk, assigned]
  · intro h z _
    apply (arrow_read M _).mpr
    intro e
    rw [evaluateFormula, assigned, unassigned _ _ hk, assigned] at e
    subst z
    exact (compare_read hk fresh M a b).mpr h

/-!
### 10.80  At most one successful candidate

Install a first candidate b in position one by universal
quantification. When f holds at this update, demand the
saved comparison of Section 10.79. Call the resulting
test the uniqueness test at the current input.

**Proposition.** Evaluation is equivalent to saying that
any two successful candidates in M are equal.

**Proof.** Given two successful candidates b and c,
specialize the outer universal test at b. Success at b
gives the saved comparison, which applies at c because
c too succeeds. Thus b equals c. Conversely, after a
successful b is installed, any successful c equals b
by the assumed uniqueness in the required order. The
reverse implication of Section 10.79 gives the saved
comparison. This works for every b in M.

No existential quantifier has required an output.
The comparison applies to a partial relation exactly as
in Section 10.59.
-/

def atMostF (k : Nat) (f : Formula) : Formula :=
  everyF 1 (arrowF f (saveF k f))

def AtMost (M : Domain) (f : Formula) (a : Nat → ZFSet.{0}) : Prop :=
  ∀ b ∈ M, ∀ c ∈ M, evaluateFormula M f (assign a 1 b) →
    evaluateFormula M f (assign a 1 c) → b = c

theorem at_most_read {k : Nat} (hk : 1 ≠ k) (fresh : ¬ Free k f)
    (M : Domain) (a : Nat → ZFSet.{0}) :
    evaluateFormula M (atMostF k f) a ↔ AtMost M f a := by
  rw [atMostF, every_read]
  constructor
  · intro h b hb c hc first second
    have u := (arrow_read M _).mp (h b hb) first
    exact (save_read hk fresh M a b hb).mp u c hc second
  · intro h b hb
    apply (arrow_read M _).mpr
    intro test
    exact (save_read hk fresh M a b hb).mpr
      (fun c hc => h b hb c hc test)

/-!
### 10.81  Restrict the input to the source

Store the proposed source x at j and quantify a candidate
input z at zero. The antecedent asks whether position
zero belongs to the set at j. In the consequent run
the uniqueness test at that input. Use the spare pair
of Section 10.77, so that k is available to save an
output.

**Calculation.** The new input does not overwrite the
source. The guard therefore says z belongs to x. By
Section 10.80 the consequent compares any two successful
outputs with the source update still present. Neither
evaluation of f can see that extra update. Apply the
relation invariance of Section 10.77 once to each
candidate. The result is the uniqueness test with just
the input z installed.

This is why the construction reserves the source
position outside the free indices of f, even though
the guard must be able to read it.
-/

def singleF (j k : Nat) (f : Formula) : Formula :=
  everyF 0 (arrowF (.member 0 j) (atMostF k f))

theorem single_at_read {j k : Nat} (h : Spare f j k)
    (M : Domain) (a : Nat → ZFSet.{0}) (x z : ZFSet.{0}) :
    evaluateFormula M (arrowF (.member 0 j) (atMostF k f))
      (assign (assign a j x) 0 z) ↔
      (z ∈ x → AtMost M f (assign a 0 z)) := by
  obtain ⟨⟨_, hk, _, nj, nk⟩, hj, _⟩ := h
  rw [arrow_read, evaluateFormula, assigned, unassigned _ _ (Ne.symm hj),
    assigned, at_most_read hk nk]
  unfold AtMost
  have drop (b : ZFSet.{0}) := relates_fresh nj M a x z b
  unfold Relates at drop
  simp only [drop]

/-!
### 10.82  From visible inputs to all inputs

**Lemma.** Let x belong to a transitive domain M. Put
x at the fresh source position. The universally
quantified input test of Section 10.81 holds precisely
when the interpreted relation is single valued on x.

**Proof.** Take a member z of x. By transitivity it
belongs to M, so the input test can be specialized at
z. The guard is true. Section 10.81 gives uniqueness
for the output register at this input, which is the
comparison in Section 10.59.

In reverse, take any z in M. When z belongs to x,
the uniqueness hypothesis already compares outputs at
that input. Use the reverse reading of Section 10.81
to supply the implication. If the guard fails there is
nothing further to prove.

Transitivity was used for one purpose alone. The
external quantifier over members of x must not include
an input invisible to the formula.
-/

theorem single_read {j k : Nat} (h : Spare f j k)
    (tr : TransitiveDomain M) (hx : x ∈ M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M (singleF j k f) (assign a j x) ↔
      SingleOn M f a x := by
  rw [singleF, every_read]
  constructor
  · intro test z hz
    exact (single_at_read h M a x z).mp (test z (tr x hx z hz)) hz
  · intro uniq z _
    exact (single_at_read h M a x z).mpr (fun hz => uniq z hz)

/-!
### 10.83  Reverse the order of the arguments

For a proposed image u in position k, the comparison
will start from an output b in position one and look
for an input z at zero. This writes the arguments in
the reverse of the order used to define the relation.

**Calculation.** The input must pass the source guard
and make f true. After assigning x at j, u at k, b at
one and z at zero, the guard compares z to x. Indeed,
zero, one and k all miss j. Commute the two last
assignments by Section 10.76. The formula now sees
the arguments in their defining order.

The update at k and then the update at j can be removed
from the underlying parameter assignment by
Section 10.77. We obtain precisely membership of z in
x together with the relation from z to b. No choice
of a canonical representative of either argument occurs.
-/

def reachesF (j : Nat) (f : Formula) : Formula :=
  .someAt 0 (.both (.member 0 j) f)

theorem reaches_test {j k : Nat} (h : Spare f j k) (M : Domain)
    (a : Nat → ZFSet.{0}) (x u b z : ZFSet.{0}) :
    evaluateFormula M (.both (.member 0 j) f)
      (assign (assign (assign (assign a j x) k u) 1 b) 0 z) ↔
      z ∈ x ∧ Relates M f a z b := by
  obtain ⟨⟨oj, _, jk, nj, nk⟩, hj, _⟩ := h
  rw [evaluateFormula, evaluateFormula, assigned,
    unassigned _ _ (Ne.symm hj), unassigned _ _ (Ne.symm oj),
    unassigned _ _ jk, assigned, swap_assign _ (by decide : 1 ≠ 0)]
  exact and_congr Iff.rfl ((relates_fresh nk M (assign a j x) u z b).trans
    (relates_fresh nj M a x z b))

/-!
### 10.84  Exercise. Recover a preimage

**Problem.** With x in a transitive domain and the same
two spare positions, show that the existential search
of Section 10.83 is equivalent to having some related
input in x.

**Difficulty.** ★★★

**Conceptual hint.** Compare an existential quantifier
over M with an existential quantifier over members of x.

**Strategy.** Retain the same witness in both directions
and check where its domain membership is needed.

**Solution.** An internal witness z passes the source
guard and the relation test. Section 10.83 gives both
membership in x and the relation. Keep z and discard
the extra domain proof. Conversely, any witnessing
member z of x belongs to M by transitivity. Use it as
the internal witness and combine the two given facts
by the reverse direction of Section 10.83.

The proof needs no uniqueness and makes no demand on
whether the proposed output is itself in M.
-/

theorem reaches_read {j k : Nat} (h : Spare f j k)
    (tr : TransitiveDomain M) (hx : x ∈ M)
    (a : Nat → ZFSet.{0}) (u b : ZFSet.{0}) :
    evaluateFormula M (reachesF j f)
      (assign (assign (assign a j x) k u) 1 b) ↔
      ∃ z ∈ x, Relates M f a z b := by
  rw [reachesF, evaluateFormula]
  constructor
  · rintro ⟨z, _, test⟩
    exact ⟨z, (reaches_test h M a x u b z).mp test⟩
  · rintro ⟨z, hz, r⟩
    exact ⟨z, tr x hx z hz, (reaches_test h M a x u b z).mpr ⟨hz, r⟩⟩

/-!
### 10.85  Read the image comparison

The stored object u should contain exactly the outputs
reachable from the source. Bind an output b universally
at one. Equate membership in the set at k with the
existential search at zero. In this part of the formula
k holds the proposed image. Its previous use to save
an output was confined to the uniqueness test.

**Lemma.** Evaluation gives, for each b in M, equivalence
of membership in u and existence of a related source
member. Indeed, b is the new entry at one. Since k
differs from one, it still holds u. The left side of
the biconditional therefore reads membership of b in u.
The right side has exactly the assignment required by
Section 10.84, giving the desired existential. Applying
the biconditional reading under the universal binder
proves both implications.

The test has only compared points visible in M. The
definition of an exact image quantifies over all
ambient points.
-/

def imageF (j k : Nat) (f : Formula) : Formula :=
  everyF 1 (iffF (.member 1 k) (reachesF j f))

theorem image_test_read {j k : Nat} (h : Spare f j k)
    (tr : TransitiveDomain M) (hx : x ∈ M)
    (a : Nat → ZFSet.{0}) (u : ZFSet.{0}) :
    evaluateFormula M (imageF j k f) (assign (assign a j x) k u) ↔
      ∀ b ∈ M, b ∈ u ↔ ∃ z ∈ x, Relates M f a z b := by
  rw [imageF, every_read]
  apply forall_congr'
  intro b
  apply imp_congr_right
  intro _
  have ok := h.1.2.1
  rw [iff_read, evaluateFormula, assigned, unassigned _ _ (Ne.symm ok),
    assigned, reaches_read h tr hx]

/-!
### 10.86  Exercise. Rule out invisible members

**Problem.** Assume that both x and u lie in a transitive
domain. Show that the test in Section 10.85 is equivalent
to the full image specification of Section 10.59.

**Difficulty.** ★★★★

**Conceptual hint.** Membership in the proposed image
must itself imply visibility.

**Strategy.** Use transitivity on u for one implication
and the explicit domain clause of the specification
for the other.

**Solution.** If b belongs to u, transitivity puts b in
M. The internal test now supplies a related input.
Conversely a visible b with such an input belongs to
u by that test. This gives the full specification.
Starting instead with the specification, fix b in M.
In the forward direction discard the redundant proof
of visibility. In the reverse direction attach the
given proof to the witnessing input and use the exact
image test. This yields the internal comparison.
-/

theorem image_read {j k : Nat} (h : Spare f j k)
    (tr : TransitiveDomain M) (hx : x ∈ M)
    {u : ZFSet.{0}} (hu : u ∈ M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M (imageF j k f) (assign (assign a j x) k u) ↔
      IsImage M f a x u := by
  rw [image_test_read h tr hx]
  constructor
  · intro test b
    constructor
    · intro hb
      have inside := tr u hu b hb
      exact ⟨inside, (test b inside).mp hb⟩
    · exact fun hb => (test b hb.1).mpr hb.2
  · intro test b hb
    exact ⟨fun m => ((test b).mp m).2, fun r => (test b).mpr ⟨hb, r⟩⟩

/-!
### 10.87  A single instance of Replacement

For every source at j, require that the single-valuedness
test imply the existence of an image at k passing the
membership comparison. The saving binder in the
antecedent and the image binder in the consequent have
disjoint scopes. Both may use k.

**Reading theorem.** In a transitive domain this formula
means that every source in the domain on which the
relation is single valued has an exact image there.

**Proof.** Fix the source x chosen by the universal
quantifier. By Section 10.82 the antecedent becomes
single-valuedness on x. In the consequent the new binder
ranges over objects w in the domain. Apply Section 10.86
using membership of x and w in the domain. Exactly the
same w works in both readings of the existential.
The equivalence is preserved by the implication and
the outer universal quantifier.
-/

def replaceF (j k : Nat) (f : Formula) : Formula :=
  everyF j (arrowF (singleF j k f) (.someAt k (imageF j k f)))

theorem replace_read {j k : Nat} (h : Spare f j k)
    (tr : TransitiveDomain M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M (replaceF j k f) a ↔
      ∀ x ∈ M, SingleOn M f a x → ∃ w ∈ M, IsImage M f a x w := by
  rw [replaceF, every_read]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  rw [arrow_read, single_read h tr hx, evaluateFormula]
  apply imp_congr_right
  intro _
  exact exists_congr fun w => and_congr_right fun hw =>
    image_read h tr hx hw a

/-!
### 10.88  Forcing the instance

**Theorem.** Assume child closure, output closure and
uniform supply. At any admissible assignment and any
condition the instance of Section 10.87 is forced,
using the two indices computed in Section 10.77.

**Proof.** Apply Section 9.38. Take a filter from the
semantic test. It has the filter laws and uniform
truth. The value domain is transitive by child closure.
Use the reading theorem with the spare indices. Each
interpreted parameter belongs to the value domain,
witnessed by the corresponding assigned name.

Section 10.68 applies to these parameters and gives
precisely the implication for every possible source.
Thus the formula holds at the test filter. The
criterion now gives forcing at the original condition.

The closure hypothesis still refers to a particular
external selection of outputs. The proof does not
move that selection into a ground model.
-/

theorem forced_replacement (closed : ClosedNames T)
    (build : OutputClosed T) (supply : UniformSupply T)
    (hv : OnDomain T v) (p : P) (f : Formula) :
    forcesFormula T (replaceF (firstFresh f 1) (firstFresh f 1 + 1) f)
      v p := by
  apply (uniform_semantics supply hv _ p).mpr
  intro B gen good _
  apply (replace_read (spare_indices f) (domain_transitive closed B) _).mpr
  have adm : ParametersIn (valueDomain B T) (value B ∘ v) :=
    fun i => ⟨v i, hv i, rfl⟩
  exact replacement_scheme gen.1 good closed build f _ adm

/-!
### 10.89  Exercise. Remove the supply hypothesis

**Problem.** Suppose the names are given as the range of
a map from an encodable type with a specified default
index. Assume that the conditions are encodable, the
range is closed under children and output trees, and
the assignment is admissible. Derive the forcing result
without taking uniform supply as a separate premise.

**Difficulty.** ★★★★

**Conceptual hint.** Uniform supply concerns how many
requirements are needed to test formulas. Output closure
concerns which names are present.

**Strategy.** Instantiate the scheduling theorem of
Section 9.37 with the same range and default index as
in the problem.

**Solution.** The two encodings, the default index and
child closure meet all hypotheses of Section 9.37.
Its conclusion supplies the missing premise of
Section 10.88 for exactly this range. Apply
that theorem with the given output closure, assignment,
condition and formula. The conclusion concerns every
formula separately with fresh indices computed from it.
We have retained the output closure assumption.
-/

theorem forced_replacement_encoded [Encodable I] [Encodable P]
    (L : I → NameTree P) (d : I)
    (closed : ClosedNames (Set.range L))
    (build : OutputClosed (Set.range L)) (hv : OnDomain (Set.range L) v)
    (p : P) (f : Formula) :
    forcesFormula (Set.range L)
      (replaceF (firstFresh f 1) (firstFresh f 1 + 1) f) v p :=
  forced_replacement closed build (uniform_supply L d closed) hv p f

/-!
### 10.90  A choice set for a disjoint family

Imagine laying the members of x on a table as separate
boxes. A mark on one object then registers in just one
box. Can a single set of marked objects record one
decision in every box, even when there are infinitely
many boxes?

Call a member b of x a *block*. The family is *inhabited
in each block* when every b contains some object. It has
*separate blocks* when a common element forces two blocks
to be equal. We allow x itself to be empty.

A *transversal* u meets every block in exactly one element.
For each block we require a witness z in both sets and a
proof that every w in both equals z. This formulation
leaves the behaviour of u outside the union unrestricted.

The disjoint-family form of *Choice* in a domain M asks
for a transversal in M for each such x in M. We use this
form throughout the argument. Equivalence with other
formulations in weak domains is a separate question.

Our route will be to order a supply of possible answers
externally, then use forcing to specify a name before
the filter is known. The crucial question is whether
the domain admits this name.
-/

def InhabitedBlocks (x : ZFSet.{0}) : Prop :=
  ∀ b ∈ x, ∃ z, z ∈ b

def SeparateBlocks (x : ZFSet.{0}) : Prop :=
  ∀ b ∈ x, ∀ c ∈ x, ∀ z, z ∈ b → z ∈ c → b = c

def Transversal (x u : ZFSet.{0}) : Prop :=
  ∀ b ∈ x, ∃ z, z ∈ b ∧ z ∈ u ∧ ∀ w, w ∈ b → w ∈ u → w = z

def BlockChoice (M : Domain) : Prop :=
  ∀ x ∈ M, InhabitedBlocks x → SeparateBlocks x →
    ∃ u ∈ M, Transversal x u

/-!
### 10.91  Exercise. Two ways to see an empty set

**Problem.** Determine which sets meet the transversal
test when the family is empty and when it consists of
one empty block. Does the domain with the empty set as
its only object satisfy the property of Section 10.90?

**Difficulty.** ★★

**Conceptual hint.** Distinguish the universal
quantifier over blocks from the existential quantifier
over their elements.

**Strategy.** In the second case, specialize the test at
the unique block. In the domain question first identify
all possible families.

**Solution.** Every u works for the empty family. Any
attempt to challenge it begins with membership in the
empty set. For the family containing one empty block,
the block belongs to the family by the singleton test.
A transversal would produce a member of this block,
which is impossible. The domain with just the empty
set has only the first family available. Take its one
object for the required transversal. □

This test gives a useful warning about inferring other
axioms from Choice. Compare the same domain in
Section 10.13.
-/

theorem empty_blocks (u : ZFSet.{0}) :
    Transversal ∅ u ∧ ¬ Transversal {∅} u := by
  constructor
  · intro b hb
    exact False.elim (ZFSet.notMem_empty b hb)
  · intro h
    obtain ⟨z, hz, _⟩ := h ∅ (ZFSet.mem_singleton.mpr rfl)
    exact ZFSet.notMem_empty z hz

theorem singleton_choice : BlockChoice {∅} := by
  intro x hx _ _
  have e : x = ∅ := hx
  subst x
  exact ⟨∅, rfl, (empty_blocks ∅).1⟩

/-!
### 10.92  A family of three blocks

Choose two sets x and y. Form a family consisting of
the singleton of x, the singleton of y and their
unordered pair. We will first isolate two facts which
hold even if x and y coincide.

**Lemma 10.92.** Every block is inhabited. Whenever
a family contains a singleton, every transversal of
that family contains the unique element of the
singleton.

**Proof.** Unpack the insertion used to build the
three-block family and then the remaining pair test.
In the first singleton use x, in the second use y,
and in the pair use x by the left alternative of the
membership rule. Coincidences can give more than one
way of finding a block, but each case supplies a witness.

For the second assertion, let the singleton of y be a
block. A transversal provides a witness z in that
singleton and in the transversal. The singleton test
says z equals y. Substitute this equality into the
second membership. This argument uses only existence
in the transversal test. □
-/

def overlapFamily (x y : ZFSet.{0}) : ZFSet.{0} :=
  insert ({x} : ZFSet.{0}) ({{y}, {x,y}} : ZFSet.{0})

theorem overlap_blocks (x y : ZFSet.{0}) :
    InhabitedBlocks (overlapFamily x y) := by
  intro b hb
  rw [overlapFamily, ZFSet.mem_insert_iff, ZFSet.mem_pair] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨x, ZFSet.mem_singleton.mpr rfl⟩
  · exact ⟨y, ZFSet.mem_singleton.mpr rfl⟩
  · exact ⟨x, ZFSet.mem_pair.mpr (Or.inl rfl)⟩

theorem singleton_forced_in {u : ZFSet.{0}}
    (h : Transversal x u) (hy : ({y} : ZFSet.{0}) ∈ x) : y ∈ u := by
  obtain ⟨z, hz, hu, _⟩ := h _ hy
  rwa [← ZFSet.mem_singleton.mp hz]

/-!
### 10.93  Exercise. Why disjointness matters

**Problem.** For distinct x and y, show that the
family of Section 10.92 fails the separation condition
and has no transversal, even in the ambient universe.

**Difficulty.** ★★★

**Conceptual hint.** A marked element can count twice
when blocks overlap.

**Strategy.** First compare the pair with a singleton.
Then apply the singleton lemma twice and uniqueness once.

**Solution.** Both singletons and the pair are blocks
by insertion and pair membership. The pair shares x
with its singleton. Equality of those blocks would put
y in the singleton of x, contradicting distinctness.
Now a transversal must include both x and y. In the
pair block both must equal its unique marked element.
Transitivity of equality would give x equal to y. □
-/

theorem overlap_obstruction (ne : x ≠ y) :
    ¬ SeparateBlocks (overlapFamily x y) ∧
    ¬ ∃ u, Transversal (overlapFamily x y) u := by
  have a : ({x} : ZFSet.{0}) ∈ overlapFamily x y := ZFSet.mem_insert _ _
  have b : ({y} : ZFSet.{0}) ∈ overlapFamily x y :=
    ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_pair.mpr (Or.inl rfl)))
  have c : ({x,y} : ZFSet.{0}) ∈ overlapFamily x y :=
    ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_pair.mpr (Or.inr rfl)))
  have hx : x ∈ ({x,y} : ZFSet.{0}) := ZFSet.mem_pair.mpr (Or.inl rfl)
  have hy : y ∈ ({x,y} : ZFSet.{0}) := ZFSet.mem_pair.mpr (Or.inr rfl)
  constructor
  · intro h
    have e := h _ c _ a x hx (ZFSet.mem_singleton.mpr rfl)
    rw [e] at hy
    exact ne (ZFSet.mem_singleton.mp hy).symm
  · rintro ⟨u, h⟩
    obtain ⟨z, _, _, uniq⟩ := h _ c
    exact ne ((uniq x hx (singleton_forced_in h a)).trans
      (uniq y hy (singleton_forced_in h b)).symm)

/-!
### 10.94  A least successful index

Let r be a sequence of sets. The statement *first in b
at n* means that entry n belongs to b and every earlier
entry misses b. A number is being minimized here. No
order on the entries themselves is needed.

**Lemma 10.94.** Once some entry hits a block, there is
exactly one first index for that block.

**Proof.** Use strong induction on an index n known to
hit. If an earlier index j hits, the induction hypothesis
at j gives a first index, with all earlier failures
already certified. If there is no such j, use n itself.
The same reasoning covers n equal to zero.

For uniqueness, compare two proposed first indices m
and n. If m is smaller, the success at m contradicts
the earlier failures recorded at n. The opposite strict
comparison is excluded by the symmetric argument.
Trichotomy leaves equality. □

The induction only assumes the existence of a hit.
It imposes no computability requirement on the entry
test, which may involve an arbitrary set.
-/

def FirstIn (r : Nat → ZFSet.{0}) (b : ZFSet.{0}) (n : Nat) : Prop :=
  r n ∈ b ∧ ∀ j < n, r j ∉ b

theorem first_in_exists {r : Nat → ZFSet.{0}} {n : Nat} (h : r n ∈ x) :
    ∃ i, FirstIn r x i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j < n, r j ∈ x
    · obtain ⟨j, hj, hjx⟩ := earlier
      exact ih j hj hjx
    · exact ⟨n, h, fun j hj hjx => earlier ⟨j, hj, hjx⟩⟩

theorem first_in_unique {r : Nat → ZFSet.{0}} {m n : Nat}
    (hm : FirstIn r x m) (hn : FirstIn r x n) : m = n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · exact False.elim (hn.2 _ h hm.1)
  · exact h
  · exact False.elim (hm.2 _ h hn.1)

/-!
### 10.95  From first indices to a transversal

Call u the *range of first hits* for x when its elements
are precisely the entries at the first successful
indices for blocks of x.

**Proposition 10.95.** Suppose r hits every block, the
blocks are separate, and u is the range of first hits.
Then u is a transversal.

**Proof.** Fix a block b. Take a hit and use Section 10.94
to find the first one, at i. The entry there is in b and
belongs to u by the defining test with b itself.

For uniqueness consider z in b and in u. Its membership
in u supplies a possibly different block c and a first
index j for c with entry z. Thus z belongs to c too.
Separation of the blocks gives c equal to b. We can
now compare the indices by Section 10.94. They coincide,
so z equals the entry at i. □

This is where it matters that a membership claim about
u gives the block of origin. Knowing only that each
block has some marked element would lose that information.
-/

def FirstRange (r : Nat → ZFSet.{0}) (x u : ZFSet.{0}) : Prop :=
  ∀ z, z ∈ u ↔ ∃ b ∈ x, ∃ n, FirstIn r b n ∧ r n = z

theorem first_range_transversal {r : Nat → ZFSet.{0}} {u : ZFSet.{0}}
    (cover : ∀ b ∈ x, ∃ n, r n ∈ b) (sep : SeparateBlocks x)
    (hu : FirstRange r x u) : Transversal x u := by
  intro b hb
  obtain ⟨k, hk⟩ := cover b hb
  obtain ⟨i, hi⟩ := first_in_exists hk
  refine ⟨r i, hi.1, (hu _).mpr ⟨b, hb, i, hi, rfl⟩, ?_⟩
  intro z hz hzu
  obtain ⟨c, hc, j, hj, e⟩ := (hu z).mp hzu
  have mem : z ∈ c := e ▸ hj.1
  have eq := sep c hc b hb z mem hz
  subst c
  exact e.symm.trans (congrArg r (first_in_unique hj hi))

/-!
### 10.96  Exercise. Every entry is the same

**Problem.** Let r constantly return z. Determine every
first index for the singleton of z. Compute a range of
first hits for the family whose sole block is this
singleton.

**Difficulty.** ★★

**Conceptual hint.** Repeated entries do not give
repeated first indices.

**Strategy.** Verify the defining conjunction at zero,
then invoke uniqueness. Prove the proposed range by
testing membership in both directions.

**Solution.** Zero succeeds by singleton membership.
There is no natural number below zero. Uniqueness forces
every first index to be zero. Conversely an index equal
to zero passes the test by substitution. The singleton
of z is the required range. Each member equals z, so
the unique block and index zero witness its origin.
In reverse, any proposed witness at any index has
entry z, which puts the object in the singleton. □
-/

theorem repeat_first (z : ZFSet.{0}) (n : Nat) :
    FirstIn (fun _ => z) {z} n ↔ n = 0 := by
  have h : FirstIn (fun _ => z) {z} 0 :=
    ⟨ZFSet.mem_singleton.mpr rfl, fun j hj =>
      False.elim (Nat.not_lt_zero j hj)⟩
  exact ⟨fun g => first_in_unique g h, fun e => e.symm ▸ h⟩

theorem constant_range (z : ZFSet.{0}) :
    FirstRange (fun _ => z) {{z}} {z} := by
  intro w
  constructor
  · intro hw
    exact ⟨{z}, ZFSet.mem_singleton.mpr rfl, 0,
      (repeat_first z 0).mpr rfl, (ZFSet.mem_singleton.mp hw).symm⟩
  · rintro ⟨_, _, _, _, e⟩
    exact ZFSet.mem_singleton.mpr e.symm

/-!
### 10.97  Encoding the earlier failures

We now need a name that will work for different filters.
Reserve register zero for the family and one for the
block. Store the candidate at position j in register
j plus two. These conventions let us ask about a finite
initial segment using a finite formula.

Let the formula for zero earlier failures be reflexive
equality at register one. For the next stage conjoin
the old formula with the negation of the new membership
test.

**Lemma 10.97.** The formula at n holds precisely when
every entry with index below n misses the block.

**Proof.** At zero both sides hold, by reflexivity and
the absence of smaller naturals. At the successor of n,
evaluate the conjunction and use the induction hypothesis.
Given an index below the successor, it is either below n
or equal to n. Apply the previous failures or the last
failure accordingly. Conversely restrict the universal
claim to indices below n, then apply it once more at n.
This recovers both conjuncts. □
-/

def missBefore : Nat → Formula
  | 0 => .equal 1 1
  | n + 1 => .both (missBefore n) (.neg (.member (n+2) 1))

theorem miss_read (M : Domain) (a : Nat → ZFSet.{0}) (n : Nat) :
    evaluateFormula M (missBefore n) a ↔
      ∀ j < n, a (j+2) ∉ a 1 := by
  induction n with
  | zero =>
    rw [missBefore, evaluateFormula]
    exact ⟨fun _ j hj => False.elim (Nat.not_lt_zero j hj), fun _ => rfl⟩
  | succ n ih =>
    rw [missBefore, evaluateFormula, ih, evaluateFormula, evaluateFormula]
    constructor
    · rintro ⟨prev, last⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact prev j h
      · exact last
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj),
        h _ (Nat.lt_succ_self n)⟩

/-!
### 10.98  Exercise. Reading a search query

**Problem.** For a list L indexed by all natural numbers,
a family name t in its range and a proposed block L m,
give an admissible assignment and a formula testing that
the block belongs to the family and the first hit is
at n. Prove the interpretation.

**Difficulty.** ★★★

**Conceptual hint.** Block and candidate may be given
by different occurrences of the same name.

**Strategy.** Use registers zero and one as in
Section 10.97. Keep the two positive tests outside the
recursive test.

**Solution.** Install t, then L m, then all entries of L
in order. The first is admitted by hypothesis, the next
by index m and the others by their respective indices.
Evaluate the two conjunctions. The membership atoms say
that the block value belongs to the family value and that
the candidate value belongs to the block value. By
Section 10.97 the remaining conjunct excludes all earlier
hits. This is precisely the definition in Section 10.94.
The interpretation itself needs no closure hypothesis. □
-/

def firstTest (n : Nat) : Formula :=
  .both (.member 1 0) (.both (.member (n+2) 1) (missBefore n))

def searchEnv (L : Nat → NameTree X) (t : NameTree X) (m : Nat) :
    Nat → NameTree X
  | 0 => t
  | 1 => L m
  | n + 2 => L n

theorem search_on {L : Nat → NameTree X} {t : NameTree X}
    (ht : t ∈ Set.range L) (m : Nat) :
    OnDomain (Set.range L) (searchEnv L t m)
  | 0 => ht
  | 1 => ⟨m, rfl⟩
  | n + 2 => ⟨n, rfl⟩

theorem first_test_read (L : Nat → NameTree X) (t : NameTree X)
    (B : X → Prop) (n m : Nat) :
    TrueAt (Set.range L) B (firstTest n) (searchEnv L t m) ↔
      value B (L m) ∈ value B t ∧
        FirstIn (value B ∘ L) (value B (L m)) n := by
  unfold TrueAt firstTest
  rw [evaluateFormula, evaluateFormula, evaluateFormula,
    evaluateFormula, miss_read]
  rfl

/-!
### 10.99  A name for the selected entries

Make a slot from indices m and n and a condition p
forcing the query of Section 10.98. Attach label p and
child L n. The definition uses the forcing relation
and the list of names. The future filter plays no part
in the slot specification.

**Lemma 10.99.** Assume uniform truth for the range of L
and let t lie in that range. Every member of the value
of the constructed tree comes from a first hit for a
block in the value of t.

**Proof.** Unpack a membership witness into a slot, its
accepted label and the equality identifying the member.
The slot contains the forcing proof. The assignment is
admissible by Section 10.98, so the accepted label
witnesses the forcing side of uniform truth. Its other
side evaluates the query. Reading that evaluation gives
the required block and first index. The equality supplied
by the original slot identifies the candidate value with
the given member. □
-/

abbrev SearchSlot (L : Nat → NameTree P) (t : NameTree P) :=
  Σ m : Nat, Σ n : Nat, {p : P //
    forcesFormula (Set.range L) (firstTest n) (searchEnv L t m) p}

def selectTree (L : Nat → NameTree P) (t : NameTree P) : NameTree P :=
  guarded (fun d : SearchSlot L t => d.2.2.val)
    (fun d => L d.2.1)

theorem select_forward {L : Nat → NameTree P}
    (good : UniformTruth (Set.range L) A) (ht : t ∈ Set.range L)
    (hz : x ∈ value A (selectTree L t)) :
    ∃ b ∈ value A t, ∃ n, FirstIn (value A ∘ L) b n ∧
      (value A ∘ L) n = x := by
  obtain ⟨d, hd, e⟩ := (value_mem A _ x).mp hz
  change SearchSlot L t at d
  obtain ⟨m, n, p, test⟩ := d
  have read := (good (firstTest n) _ (search_on ht m)).mp ⟨p, hd, test⟩
  obtain ⟨mem, first⟩ := (first_test_read L t A n m).mp read
  exact ⟨_, mem, n, first, e⟩

/-!
### 10.100  Recovering every first hit

**Theorem 10.100.** If the range of L is closed under
children, the hypotheses of Section 10.99 give the
exact range of first hits for the sequence of values.

**Proof.** First observe that every object in the value
domain has an index. A witness is a name in the range,
together with its value equation. Unpacking membership
in the range gives the required index.

One direction is Section 10.99. For the other, suppose
a block b of the family has first hit at n with value z.
Transitivity from Section 10.1 places b in the value
domain. Choose an index m for b by the observation above.
The two tests of Section 10.98 now hold. The reverse
direction of uniform truth supplies an accepted condition
p forcing the query. The triple of indices m, n and
label p, together with this proof, is an actual slot.
Its child has value z, as required. □

No canonical presentation of b was selected. Any index
for its value gives a usable assignment.
-/

theorem value_index {B : X → Prop} {L : Nat → NameTree X}
    (hx : x ∈ valueDomain B (Set.range L)) :
    ∃ i, value B (L i) = x := by
  obtain ⟨_, ⟨i, rfl⟩, e⟩ := hx
  exact ⟨i, e⟩

theorem select_value {L : Nat → NameTree P}
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L) :
    FirstRange (value A ∘ L) (value A t) (value A (selectTree L t)) := by
  intro z
  refine ⟨select_forward good ht, ?_⟩
  rintro ⟨b, hb, n, first, e⟩
  have dom := domain_transitive closed A _ ⟨t, ht, rfl⟩ b hb
  obtain ⟨m, rfl⟩ := value_index dom
  have read := (first_test_read L t A n m).mpr ⟨hb, first⟩
  obtain ⟨p, hp, test⟩ := (good _ _ (search_on ht m)).mpr read
  exact (value_mem A _ z).mpr ⟨⟨m, n, p, test⟩, hp, e⟩

/-!
### 10.101  Exercise. Two uses of transitivity

**Problem.** Suppose x is in the value domain of a list
closed under children. If each block is inhabited, prove
that the list of values hits every block. Deduce a
transversal for a disjoint family under uniform truth.

**Difficulty.** ★★★★

**Conceptual hint.** The object to be indexed lies two
membership steps below the given family.

**Strategy.** Descend one step to the block and another
to its witness. Apply the index observation of
Section 10.100. Then use Section 10.95.

**Solution.** Let b belong to x. Take z in b. By
transitivity b is in the domain since x is, and z is
in the domain since b is. An index for z gives the
required hit. For the value of an admitted name t, use
this very name to place the family in the domain. The
first-hit range is the value of the search tree by
Section 10.100. With separate blocks, Section 10.95
identifies this value as a transversal. □
-/

theorem blocks_covered {B : X → Prop} {L : Nat → NameTree X}
    (closed : ClosedNames (Set.range L))
    (hx : x ∈ valueDomain B (Set.range L)) (h : InhabitedBlocks x) :
    ∀ b ∈ x, ∃ n, (value B ∘ L) n ∈ b := by
  intro b hb
  obtain ⟨z, hz⟩ := h b hb
  have tr := domain_transitive closed B
  obtain ⟨n, rfl⟩ := value_index (tr b (tr x hx b hb) z hz)
  exact ⟨n, hz⟩

theorem select_transversal {L : Nat → NameTree P}
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (h : InhabitedBlocks (value A t)) (sep : SeparateBlocks (value A t)) :
    Transversal (value A t) (value A (selectTree L t)) :=
  first_range_transversal (blocks_covered closed ⟨t, ht, rfl⟩ h)
    sep (select_value good closed ht)

/-!
### 10.102  Where closure enters Choice

**Theorem 10.102.** Let L enumerate names. Suppose its
range is closed under children and also contains the
search tree of every name in the range, using this
same L to form each tree. If a filter admits uniform
truth for the range, its value domain satisfies the
disjoint-family form of Choice.

**Proof.** An input family in the value domain is
presented by some admitted t. For inhabited and separate
blocks, Section 10.101 provides a transversal, the value
of the search tree for t. To witness the remaining
domain-membership requirement use that tree, its admission
by the new closure hypothesis and reflexivity of its
value equation. □

The search test at each n is finite. The new name
assembles slots for arbitrarily large n. An external
enumeration alone supplies no certificate that this
assembly is available inside a proposed ground model.
Even the enumeration used to describe the assembly
may be external. This conditional theorem keeps that
issue visible in its hypotheses.
-/

def SearchClosed (L : Nat → NameTree P) : Prop :=
  ∀ t ∈ Set.range L, selectTree L t ∈ Set.range L

theorem domain_choice {L : Nat → NameTree P}
    (good : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (build : SearchClosed L) :
    BlockChoice (valueDomain A (Set.range L)) := by
  rintro _ ⟨t, ht, rfl⟩ h sep
  exact ⟨_, ⟨_, build t ht, rfl⟩, select_transversal good closed ht h sep⟩

/-!
### 10.103  Exercise. Search over a leaf

**Problem.** Assume uniform truth for the range of L
and suppose the leaf occurs in L. Compute the value of
the search tree on the leaf. Do you need either of the
closure hypotheses of Section 10.102?

**Difficulty.** ★★

**Conceptual hint.** Seek an inclusion in the empty
set. The forward calculation may suffice.

**Strategy.** Look at the block that a successful slot
would have to supply. Finish by extensionality.

**Solution.** A member of the value would, by
Section 10.99, give a block in the value of the leaf.
That value is empty. This rules out every proposed
member. The opposite inclusion holds because the empty
set has no members. Extensionality gives equality with
the empty set. Neither closure hypothesis is used.
The computation asks for the value of a specified tree,
so admission of that tree is unnecessary. □
-/

theorem blank_select (L : Nat → NameTree P)
    (good : UniformTruth (Set.range L) A)
    (ht : leaf P ∈ Set.range L) :
    value A (selectTree L (leaf P)) = ∅ := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨b, hb, _⟩ := select_forward good ht hz
    rw [blank_value] at hb
    exact False.elim (ZFSet.notMem_empty b hb)
  · exact fun hz => False.elim (ZFSet.notMem_empty z hz)

/-!
### 10.104  Expressing inhabitedness

The search construction used indices for names. Its
conclusion can be written entirely in the language of
membership and equality. To prepare that sentence put
the family in register zero. Its blocks will be tested
using register one.

**Lemma 10.104.** In a transitive domain containing the
family, the formula below states exactly that each
block is inhabited.

**Proof.** Expand the universal quantifier over blocks,
the implication and the existential quantifier at two.
The updates leave the family in place. The result says
that each domain object belonging to the family contains
a domain object.

Starting with this test, take an arbitrary block. It
lies in the domain by transitivity, so the test supplies
a member. In reverse start with an admitted block in the
family and take a member by inhabitedness. Transitivity
at the block admits this member as an existential
witness. The two directions use transitivity at
different levels. □
-/

def inhabitedF : Formula :=
  everyF 1 (arrowF (.member 1 0) (.someAt 2 (.member 2 1)))

theorem inhabited_read (tr : TransitiveDomain M) (a : Nat → ZFSet.{0})
    (hx : a 0 ∈ M) :
    evaluateFormula M inhabitedF a ↔ InhabitedBlocks (a 0) := by
  have raw : evaluateFormula M inhabitedF a ↔
      ∀ b ∈ M, b ∈ a 0 → ∃ z ∈ M, z ∈ b := by
    simp only [inhabitedF, every_read, arrow_read]
    simp [evaluateFormula, assign]
  rw [raw]
  constructor
  · intro test b hb
    obtain ⟨z, _, hz⟩ := test b (tr _ hx b hb) hb
    exact ⟨z, hz⟩
  · intro h b inside hb
    obtain ⟨z, hz⟩ := h b hb
    exact ⟨z, tr _ inside z hz, hz⟩

/-!
### 10.105  Translating disjointness

Reserve registers one and two for blocks, and three
for a proposed common member. After guarding the first
two quantifiers by membership in the family, guard
equality of the two blocks by the two memberships of
the proposed element.

**Lemma 10.105.** For a family in a transitive domain
this formula is equivalent to separation of the blocks.

**Proof.** Expand the three universal quantifiers and
their implications. All register indices are distinct,
so the updates give the displayed test on domain objects.
For the ambient assertion take two blocks b and c and
a common member z. Both blocks are admitted by
transitivity at the family. Membership in b already
admits z. The test applied to these three objects and
their membership proofs gives equality. Conversely the
ambient assertion can be applied directly to any three
admitted objects passing the guards. □

The variable at three will be available again when this
formula is used as a premise of an implication. Its
binding ends within the premise.
-/

def disjointF : Formula :=
  everyF 1 (arrowF (.member 1 0)
    (everyF 2 (arrowF (.member 2 0)
      (everyF 3 (arrowF (.member 3 1)
        (arrowF (.member 3 2) (.equal 1 2)))))))

theorem disjoint_read (tr : TransitiveDomain M) (a : Nat → ZFSet.{0})
    (hx : a 0 ∈ M) :
    evaluateFormula M disjointF a ↔ SeparateBlocks (a 0) := by
  have raw : evaluateFormula M disjointF a ↔
      ∀ b ∈ M, b ∈ a 0 → ∀ c ∈ M, c ∈ a 0 →
        ∀ z ∈ M, z ∈ b → z ∈ c → b = c := by
    simp only [disjointF, every_read, arrow_read]
    simp [evaluateFormula, assign]
  rw [raw]
  constructor
  · intro test b hb c hc z hz
    have bm := tr _ hx b hb
    exact test b bm hb c (tr _ hx c hc) hc z (tr _ bm z hz) hz
  · intro sep b _ hb c _ hc z _
    exact sep b hb c hc z

/-!
### 10.106  Exercise. One witness and all competitors

**Problem.** Place a block at register one and the
proposed transversal at three. Write the test for their
intersection to have exactly one member and justify it
when only the block is known to lie in a transitive
domain.

**Difficulty.** ★★★

**Conceptual hint.** Every candidate for the
intersection already belongs to the block.

**Strategy.** Choose a witness at two. Use four for
a competitor and require equality to the witness under
the two membership guards.

**Solution.** Expand the existential quantifier before
the universal one. Their distinct indices preserve the
two given sets. If the internal test succeeds, retain
its witness. Every ambient competitor in the block
lies in the domain by transitivity, so the internal
uniqueness clause applies. Conversely an ambient witness
in the block is admitted for the existential test by
transitivity. Its uniqueness applies in particular to
competitors in the domain. No membership of the
proposed transversal in the domain was used. □
-/

def oneHitF : Formula :=
  .someAt 2 (.both (.member 2 1) (.both (.member 2 3)
    (everyF 4 (arrowF (.member 4 1) (arrowF (.member 4 3) (.equal 4 2))))))

theorem one_hit_read (tr : TransitiveDomain M) (a : Nat → ZFSet.{0})
    (hb : a 1 ∈ M) :
    evaluateFormula M oneHitF a ↔ ∃ z, z ∈ a 1 ∧ z ∈ a 3 ∧
      ∀ w, w ∈ a 1 → w ∈ a 3 → w = z := by
  have raw : evaluateFormula M oneHitF a ↔
      ∃ z ∈ M, z ∈ a 1 ∧ z ∈ a 3 ∧
        ∀ w ∈ M, w ∈ a 1 → w ∈ a 3 → w = z := by
    simp [oneHitF, every_read, arrow_read, evaluateFormula, assign]
  rw [raw]
  constructor
  · rintro ⟨z, _, hz, hu, uniq⟩
    exact ⟨z, hz, hu, fun w hw => uniq w (tr _ hb w hw) hw⟩
  · rintro ⟨z, hz, hu, uniq⟩
    exact ⟨z, tr _ hb z hz, hz, hu, fun w _ => uniq w⟩

/-!
### 10.107  One transversal for all the blocks

Put the family at zero and the proposed transversal
at three. For every object at one, ask for the test of
Section 10.106 whenever that object is in the family.

**Lemma 10.107.** If the domain is transitive and
contains the family, evaluation of this formula agrees
with the transversal test of Section 10.90.

**Proof.** Expand the universal binder at one. Fix an
admitted b. After the update, register one contains b,
so Section 10.106 applies to the consequent of the
implication. The family and proposed transversal are
unchanged. Thus the implication is exactly the required
test for b under the guard that b is a block.

To apply the universal formula to an arbitrary block,
first infer its admission from transitivity at the
family. In the other direction the ambient transversal
test already applies to each admitted block once the
guard is supplied. □

In particular the proposed transversal has survived
the whole argument unchanged. We can now bind it
outside the universal quantifier on blocks.
-/

def transversalF : Formula := everyF 1 (arrowF (.member 1 0) oneHitF)

theorem transversal_read (tr : TransitiveDomain M) (a : Nat → ZFSet.{0})
    (hx : a 0 ∈ M) :
    evaluateFormula M transversalF a ↔ Transversal (a 0) (a 3) := by
  rw [transversalF, every_read]
  have step (b : ZFSet.{0}) (hb : b ∈ M) :
      evaluateFormula M (arrowF (.member 1 0) oneHitF) (assign a 1 b) ↔
        (b ∈ a 0 → ∃ z, z ∈ b ∧ z ∈ a 3 ∧
          ∀ w, w ∈ b → w ∈ a 3 → w = z) := by
    have ok : assign a 1 b 1 ∈ M := by rwa [assigned]
    rw [arrow_read, one_hit_read tr _ ok]
    simp [evaluateFormula, assign]
  constructor
  · intro test b hb
    have bm := tr _ hx b hb
    exact (step b bm).mp (test b bm) hb
  · intro h b bm
    exact (step b bm).mpr (h b)

/-!
### 10.108  The Choice sentence

Bind zero universally. Under the two premises of
Section 10.104 and Section 10.105 choose a set at three
and apply Section 10.107. In the disjointness premise
three denoted a common element. Its local binder does
not extend into the conclusion.

**Theorem 10.108.** In a transitive domain the resulting
sentence expresses exactly the property of Section 10.90
for every initial assignment.

**Proof.** For an admitted family x the assignment
updated at zero satisfies the membership assumption of
both premise lemmas. They identify the two antecedents
with inhabitedness and separation. Assume both and
expand the existential binder. Compare possible
witnesses u one at a time, retaining the requirement
that u be admitted. Assigning u at three leaves x at
zero. Thus Section 10.107 gives exactly the transversal
test for x and u. All replacements were equivalences,
so this proves both directions. □
-/

def choiceF : Formula :=
  everyF 0 (arrowF inhabitedF
    (arrowF disjointF (.someAt 3 transversalF)))

theorem choice_read (tr : TransitiveDomain M) (a : Nat → ZFSet.{0}) :
    evaluateFormula M choiceF a ↔ BlockChoice M := by
  rw [choiceF, every_read]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  have ok : assign a 0 x 0 ∈ M := by rwa [assigned]
  rw [arrow_read, inhabited_read tr _ ok, arrow_read, disjoint_read tr _ ok,
    evaluateFormula, assigned]
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  have mem : assign (assign a 0 x) 3 u 0 ∈ M := by
    simp [assign, hx]
  rw [transversal_read tr _ mem]
  simp [assign]

/-!
### 10.109  Forcing the Choice sentence

**Theorem 10.109.** Suppose the conditions are encodable
and the list L of names indexed by the natural numbers
is closed under children and the search construction.
Every condition forces the Choice sentence of
Section 10.108 for every admissible assignment over
the range of L.

**Proof.** Take zero as the default list index. The
encoding hypotheses and child closure give the uniform
supply of Section 9.37. Use the fixed-condition
criterion of Section 9.38. In each relevant filter,
child closure makes the value domain transitive.
Uniform truth in this filter and the two closures give
Choice by Section 10.102. Apply Section 10.108 to obtain
the required evaluation. The criterion now gives forcing
at the original condition. □

The hypotheses serve different purposes. Encodability
and child closure supply filters. The search construction
identifies a value and its admission gives a set in the
domain. The theorem does not show that an arbitrary
ground model can carry out the external search.
-/

theorem forced_choice [Encodable P] {L : Nat → NameTree P}
    (closed : ClosedNames (Set.range L)) (build : SearchClosed L)
    (hv : OnDomain (Set.range L) v) (p : P) :
    forcesFormula (Set.range L) choiceF v p := by
  have supply := uniform_supply L 0 closed
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ good _
  exact (choice_read (domain_transitive closed B) _).mpr
    (domain_choice good closed build)

/-!
### 10.110  Exercise. A domain too small for pairs

**Problem.** Let the conditions be encodable and use
just the leaf as the domain of names. Prove directly
that every condition forces the Choice sentence at the
constant assignment. Compare Section 10.17.

**Difficulty.** ★★★★

**Conceptual hint.** A small domain can have very few
families to test.

**Strategy.** Use a constant list for uniform supply.
Compute the value domain before invoking Section 10.91.

**Solution.** The constant list of leaves has range
the singleton of the leaf. Every occurrence gives the
leaf and zero supplies an occurrence. Child closure
holds because the leaf has no slots. Section 9.37 gives
uniform supply. The constant assignment is admitted.
Apply Section 9.38 and use transitivity to translate
the sentence by Section 10.108. For every filter the
value domain consists solely of the empty set. It
satisfies the property by Section 10.91, completing
the forcing proof. Section 10.17 showed the failure
of the pairing sentence in this very value domain. □
-/

theorem leaf_forces_choice [Encodable P] (p : P) :
    forcesFormula {leaf P} choiceF (fun _ => leaf P) p := by
  let L : Nat → NameTree P := fun _ => leaf P
  have e : Set.range L = {leaf P} := by
    ext s
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, Eq.symm h⟩⟩
  have closed := (only_leaf (fun _ : P => False)).1
  have supply : UniformSupply {leaf P} := by
    rw [← e]
    apply uniform_supply L 0
    rwa [e]
  have hv : OnDomain {leaf P} (fun _ => leaf P) := fun _ => rfl
  apply (uniform_semantics supply hv _ p).mpr
  intro B _ _ _
  apply (choice_read (domain_transitive closed B) _).mpr
  rw [(only_leaf B).2]
  exact singleton_choice

/-!
## 11. Cohen forcing

### 11.1  Conditions with gaps

A record saying that the second switch is on need not
say anything about the first. Chapter 1 used initial
segments. We now allow any finite collection of recorded
bits. This is the finite partial function presentation
of Cohen forcing for one binary sequence.

Represent a partial record by a function on natural
numbers returning either no entry or one Boolean bit.
Require a bound n at and beyond which all entries are
absent. This is our convention for finite support on
the natural numbers. The bound is evidence, so two
different bounds do not give different records.

A refinement retains each recorded answer. A branch
reads the record if it has all those answers. In the
order convention of Chapter 5 the refining condition
is stronger.

**Lemma 11.1.** Refinements compose and readings pass
to weaker records. Indeed, take any answer in the
original record. Pass it through the first refinement,
then through the second. For the reading statement,
pass it through the refinement and read it there. □

We state order and reading laws without the bound
whenever the argument ignores it.
-/

abbrev PartialBits := Nat → Option Bool

def BoundedBits (f : PartialBits) : Prop :=
  ∃ n, ∀ i, n ≤ i → f i = none

def RefinesBits (g f : PartialBits) : Prop :=
  ∀ i b, f i = some b → g i = some b

def ReadsBits (x : Branch) (f : PartialBits) : Prop :=
  ∀ i b, f i = some b → x i = b

theorem refines_trans {f g h : PartialBits}
    (a : RefinesBits h g) (b : RefinesBits g f) : RefinesBits h f :=
  fun i v hv => a i v (b i v hv)

theorem read_weaker {f g : PartialBits} {x : Branch}
    (a : ReadsBits x g) (h : RefinesBits g f) : ReadsBits x f :=
  fun i b e => a i b (h i b e)

/-!
### 11.2  Exercise. Order and completion

**Problem.** Prove the remaining partial order laws for
refinement. Give a reading of every partial record even
when a bound is unavailable.

**Difficulty.** ★★

**Conceptual hint.** At a blank coordinate, mutual
refinement only gives information if the other record
contains a bit.

**Strategy.** Use function extensionality, splitting on
the two possible forms of an optional answer. For the
completion, fix one default.

**Solution.** Reflexivity returns the answer it is given.
For antisymmetry, suppose the records refine one another.
At a recorded coordinate of the first, the second has
the same answer. At a blank coordinate a blank in the
second gives immediate equality, and a recorded answer
would propagate back to the first, contradicting the
blank. Thus the two functions agree everywhere.

For a completion replace each blank by the default
Boolean and leave every recorded bit unchanged. At
a coordinate known to have an answer the default
operation simply returns the answer. □
-/

theorem refines_order (f : PartialBits) :
    RefinesBits f f ∧ ∀ g, RefinesBits f g → RefinesBits g f → f = g := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro g a b
  funext i
  cases h : f i with
  | some v => exact (b i v h).symm
  | none =>
    cases k : g i with
    | none => rfl
    | some v => exact h.symm.trans (a i v k)

def resolveBits (f : PartialBits) (b : Bool) : Branch :=
  fun i => (f i).getD b

theorem resolve_reads (f : PartialBits) (b : Bool) :
    ReadsBits (resolveBits f b) f := by
  intro i v h
  simp [resolveBits, h]

/-!
### 11.3  Recovering the order from cylinders

Call the collection of branches reading f its *cylinder*.
A bit is fixed throughout this cylinder exactly when
f explicitly records it.

**Proof.** If the coordinate is blank, use the opposite
of the proposed answer as the default in Section 11.2.
The resulting reading is a counterexample. Otherwise
complete with false and compare the value there with
the proposed answer. They must agree because both
describe the same reading. The reverse implication is
the definition of reading. □

**Corollary 11.3.** The record g refines f exactly
when every branch reading g also reads f.

**Proof.** One direction is Section 11.1. Conversely
fix any answer of f. By the cylinder inclusion each
reading of g must give this answer. Apply the result
above to recover it in g. □

The reverse implication explains why the cylinder
remembers more than mere compatibility.
-/

theorem bits_test (f : PartialBits) (i : Nat) (b : Bool) :
    (∀ x, ReadsBits x f → x i = b) ↔ f i = some b := by
  constructor
  · intro test
    cases h : f i with
    | none =>
      have wrong := test _ (resolve_reads f (!b))
      simp [resolveBits, h] at wrong
    | some v =>
      have r := resolve_reads f false
      exact congrArg some ((r i v h).symm.trans (test _ r))
  · exact fun h x hx => hx i b h

theorem bits_cylinder (f g : PartialBits) :
    RefinesBits g f ↔ ∀ x, ReadsBits x g → ReadsBits x f := by
  constructor
  · exact fun h _ r => read_weaker r h
  · intro h i b e
    exact (bits_test g i b).mp (fun x hx => h x hx i b e)

/-!
### 11.4  Turning lists into partial functions

Use the optional lookup operation on a list s to make
a partial record. The first missing entry occurs at
the length of the list. Every coordinate at or beyond
that length has no answer, giving the required bound.

**Lemma 11.4.** A branch reads this partial record
exactly when it fits the original list.

**Proof.** Suppose first that the branch reads the
record. At an index below the length, optional lookup
returns the actual indexed entry. Apply the reading
hypothesis with that entry. This gives the pointwise
equalities in the definition of fitting.

Conversely, an answer from optional lookup says by
Section 1.6 that every branch fitting the list gives
that answer. Apply this statement to the given branch
at the specified index. This handles every recorded
answer, which is the entire reading requirement. □

In the next step we must reflect the order as well.
Cylinder inclusion will supply agreement, but the
length inequality deserves an explicit check.
-/

def asBits (s : Condition) : PartialBits := fun i => s[i]?

theorem as_bits_bounded (s : Condition) : BoundedBits (asBits s) :=
  ⟨s.length, fun _ hi => List.getElem?_eq_none hi⟩

theorem as_bits_read (x : Branch) (s : Condition) :
    ReadsBits x (asBits s) ↔ Fits x s := by
  constructor
  · intro h i hi
    exact h i _ (List.getElem?_eq_getElem hi)
  · intro h i b e
    exact (bit_test s i b).mpr e x h

/-!
### 11.5  Exercise. Reflecting the order

**Problem.** Show that t extends s precisely when
the record of t refines the record of s.

**Difficulty.** ★★★

**Conceptual hint.** If t were shorter, ask what its
own record says at the index equal to its length.

**Strategy.** Once the length comparison is available,
complete t with false and use the shared prefix argument
of Section 1.8.

**Solution.** Suppose first that the records refine in
the indicated order. If t were shorter than s, the
entry of s at the length of t would have to occur at
the same index in t. Lookup there returns no entry.
Thus s is no longer than t. The completion of t fits
t and reads its record. It reads the weaker record of
s and so fits s. The length inequality and shared
prefix lemma give the extension.

For the other direction, a reading of the record of
t fits t. Restrict it to s and convert back to a
reading. Section 11.3 gives refinement. □
-/

theorem as_bits_reflect (s t : Condition) :
    RefinesBits (asBits t) (asBits s) ↔ Extends t s := by
  constructor
  · intro h
    have bound : s.length ≤ t.length := by
      by_contra miss
      have inside := Nat.lt_of_not_ge miss
      have e := h _ _ (List.getElem?_eq_getElem inside)
      change t[t.length]? = some _ at e
      rw [List.getElem?_eq_none le_rfl] at e
      contradiction
    have ht := fill_fits t false
    have hs := read_weaker ((as_bits_read _ _).mpr ht) h
    exact shared_prefix ((as_bits_read _ _).mp hs) ht bound
  · intro h
    apply (bits_cylinder _ _).mpr
    intro x hx
    exact (as_bits_read x s).mpr (restrict_fit h ((as_bits_read x t).mp hx))

/-!
### 11.6  A record outside the image

For an index i and a bit b put a single answer b at i
and leave every other position blank. The successor
of i is a bound. Any index at or beyond the successor
differs from i, so the record there is empty.

**Counterexample 11.6.** The record with just the
answer b at position one is outside the image of
the list representation, for either value of b.

**Proof.** Suppose a list s represents this record.
Its lookup at one succeeds. The test for optional
lookup supplies the strict inequality between one and
the length of s. In particular zero is a valid index.
The proposed equality of records says the lookup at
zero is empty. The indexed lookup rule says it returns
the first bit. Those two conclusions are incompatible. □

The missing record is perfectly legitimate information.
To compare forcing with the two presentations we need
a way to refine it to information from a list while
retaining its answer.
-/

def loneBit (i : Nat) (b : Bool) : PartialBits :=
  fun j => if j = i then some b else none

theorem lone_bound (i : Nat) (b : Bool) : BoundedBits (loneBit i b) := by
  refine ⟨i+1, fun j hj => ?_⟩
  have ne : j ≠ i := Nat.ne_of_gt hj
  simp [loneBit, ne]

theorem gap_at_zero (b : Bool) :
    ¬ ∃ s, asBits s = loneBit 1 b := by
  rintro ⟨s, e⟩
  have h : s[1]? = some b := by
    change asBits s 1 = _
    rw [e]
    rfl
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  have inside : 0 < s.length := Nat.lt_trans (by decide : 0 < 1) hi
  have z : s[0]? = none := by
    change asBits s 0 = _
    rw [e]
    rfl
  rw [List.getElem?_eq_getElem inside] at z
  contradiction

/-!
### 11.7  Refinement along a prescribed branch

**Theorem 11.7.** If a branch reads a bounded partial
record, some initial segment of that same branch
refines the record. Consequently the image of the
list representation is dense among bounded records.

**Proof.** Take a bound n and use the observation of
the branch through position n from Chapter 7. It fits
the branch and has length strictly greater than n.
Consider any recorded answer at i. We have i below n,
since otherwise the bound would say that the answer
is absent. Thus i lies inside the observation. Its
entry is the branch value there, and the reading
hypothesis identifies this with the recorded bit.
Optional lookup on the observation therefore gives
exactly the required answer.

For density, complete the record with false by
Section 11.2 and use this observation. Forget the
equation with the completing branch and retain the
refinement. □

Retaining the specified branch in the first assertion
will be essential when transferring a requirement
already met by a particular branch.
-/

theorem initial_refinement {f : PartialBits} (bound : BoundedBits f)
    {x : Branch} (hx : ReadsBits x f) :
    ∃ s, Fits x s ∧ RefinesBits (asBits s) f := by
  obtain ⟨n, hn⟩ := bound
  obtain ⟨fit, long⟩ := observe_spec x n
  refine ⟨observe x n, fit, ?_⟩
  intro i b e
  have short : i < n := by
    by_contra miss
    rw [hn i (Nat.le_of_not_gt miss)] at e
    contradiction
  have hi := Nat.lt_trans short long
  exact List.getElem?_eq_some_iff.mpr ⟨hi, (fit i hi).symm.trans (hx i b e)⟩

theorem as_bits_dense {f : PartialBits} (bound : BoundedBits f) :
    ∃ s, RefinesBits (asBits s) f := by
  obtain ⟨s, _, h⟩ := initial_refinement bound (resolve_reads f false)
  exact ⟨s, h⟩

/-!
### 11.8  Two records and one branch

Two partial records are *compatible* when some bounded
record refines them both. The bound is part of the
requirement on the witness.

**Theorem 11.8.** For bounded records, compatibility is
equivalent to having a common reading. In particular
the list representation preserves and reflects
compatibility.

**Proof.** Complete a common refinement with false.
Its reading descends to both records. Conversely take
a common reading. Apply Section 11.7 twice, keeping the
same branch throughout. This gives two lists fitting
that branch, each refining its respective record. The
lists are comparable by Section 1.8. In either case,
the longer list represents a bounded record refining
the other list by Section 11.5. Compose the refinements
to obtain a common strengthening of the inputs.

For two lists translate each reading back to fitting
by Section 11.4. The cylinder test of Section 1.8 now
gives exactly the earlier compatibility relation. □
-/

def JointBits (f g : PartialBits) : Prop :=
  ∃ h, BoundedBits h ∧ RefinesBits h f ∧ RefinesBits h g

theorem joint_bits_iff {f g : PartialBits}
    (hf : BoundedBits f) (hg : BoundedBits g) :
    JointBits f g ↔ ∃ x, ReadsBits x f ∧ ReadsBits x g := by
  constructor
  · rintro ⟨h, _, a, b⟩
    have read := resolve_reads h false
    exact ⟨_, read_weaker read a, read_weaker read b⟩
  · rintro ⟨x, a, b⟩
    obtain ⟨s, hs, se⟩ := initial_refinement hf a
    obtain ⟨t, ht, te⟩ := initial_refinement hg b
    rcases comparable hs ht with h | h
    · exact ⟨_, as_bits_bounded t,
        refines_trans ((as_bits_reflect _ _).mpr h) se, te⟩
    · exact ⟨_, as_bits_bounded s,
        se, refines_trans ((as_bits_reflect _ _).mpr h) te⟩

theorem joint_initial (s t : Condition) :
    JointBits (asBits s) (asBits t) ↔ Compatible s t := by
  rw [joint_bits_iff (as_bits_bounded s) (as_bits_bounded t),
    ← cylinder_test]
  exact exists_congr fun x => and_congr (as_bits_read x s) (as_bits_read x t)

/-!
### 11.9  Merging without filling the gaps

A common initial segment may record bits that neither
input specified. We next construct a common refinement
that preserves every gap shared by the two inputs.

Say that f and g *agree on their overlap* if any bit
recorded in f and any bit recorded in g at the same
coordinate are equal. Define the merge by trying f
first. When the answer is absent use g at that
coordinate, even if it too is blank.

**Lemma 11.9.** Under agreement, the merge refines both
records.

**Proof.** A recorded answer in f is taken directly.
For a recorded answer c in g, inspect f at the same
coordinate. If it is blank the definition uses c. If it
supplies b, overlap agreement says b equals c. Thus c
is recovered also in the second case. □

The definition gives priority to f syntactically. We
will see in Section 11.11 why the priority disappears
for compatible inputs.
-/

def sameBits (f g : PartialBits) : Prop :=
  ∀ i b c, f i = some b → g i = some c → b = c

def preferLeft (f g : PartialBits) : PartialBits :=
  fun i => match f i with
    | some b => some b
    | none => g i

theorem merge_bits {f g : PartialBits} (agree : sameBits f g) :
    RefinesBits (preferLeft f g) f ∧ RefinesBits (preferLeft f g) g := by
  constructor
  · intro i b h
    simp [preferLeft, h]
  · intro i c h
    cases e : f i with
    | none => simp [preferLeft, e, h]
    | some b => simp [preferLeft, e, agree i b c e h]

/-!
### 11.10  Exercise. A local compatibility test

**Problem.** Prove that bounded records are compatible
exactly when they agree on the overlap. Use this to
separate the two singleton records giving opposite
answers at the same coordinate.

**Difficulty.** ★★★

**Conceptual hint.** A common refinement must return
a single optional answer at each coordinate.

**Strategy.** For the converse use Section 11.9 and
take the maximum of the support bounds.

**Solution.** Beyond that maximum both records are
blank. Thus their merge is blank there too, and is
bounded. Given agreement, the two refinements from
Section 11.9 now witness compatibility. Conversely any
common refinement must return both prescribed answers
at a shared coordinate. Injectivity of the optional
answer constructor identifies the bits.

Each singleton is bounded by Section 11.6. Compatibility
would give overlap agreement at the specified index
and hence equality of true with false. These are distinct
constructors, giving the required contradiction. □
-/

theorem merge_bound {f g : PartialBits}
    (hf : BoundedBits f) (hg : BoundedBits g) :
    BoundedBits (preferLeft f g) := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨max m n, fun i hi => ?_⟩
  have a := hm i (le_trans (le_max_left m n) hi)
  have b := hn i (le_trans (le_max_right m n) hi)
  simp [preferLeft, a, b]

theorem joint_bit_test {f g : PartialBits}
    (hf : BoundedBits f) (hg : BoundedBits g) :
    JointBits f g ↔ sameBits f g := by
  constructor
  · rintro ⟨h, _, a, b⟩ i u v hu hv
    exact Option.some.inj ((a i u hu).symm.trans (b i v hv))
  · intro agree
    exact ⟨_, merge_bound hf hg, merge_bits agree⟩

theorem opposite_lone (i : Nat) :
    ¬ JointBits (loneBit i true) (loneBit i false) := by
  intro h
  have agree := (joint_bit_test (lone_bound _ _) (lone_bound _ _)).mp h
  have e := agree i true false (by simp [loneBit]) (by simp [loneBit])
  cases e

/-!
### 11.11  Exercise. Does priority matter?

**Problem.** Prove that every common refinement
refines the left-priority merge. Deduce symmetry of
the merge under overlap agreement.

**Difficulty.** ★★★

**Conceptual hint.** No agreement assumption is needed
for the first implication. The premise already gives
the two refinements.

**Strategy.** Trace a recorded bit back to the input
that supplied it. Then compare the two possible merges
by antisymmetry.

**Solution.** Fix a common refinement and an answer v
in the merge. If f is blank there, g records v. Use
refinement of g. If f supplies w, the merge equation
identifies w with v, so use refinement of f. This
proves the first assertion.

Now agreement in the given order implies agreement in
the reverse order by symmetry of equality. Section 11.9
makes each merge a common refinement. The result just
proved makes each refine the other, interchanging the
two input roles for one application. Antisymmetry from
Section 11.2 identifies them. □
-/

theorem merge_least (f g h : PartialBits) :
    RefinesBits h f → RefinesBits h g → RefinesBits h (preferLeft f g) := by
  intro a b i v e
  cases k : f i with
  | none =>
    simp [preferLeft, k] at e
    exact b i v e
  | some w =>
    simp [preferLeft, k] at e
    subst w
    exact a i v k

theorem merge_symmetric {f g : PartialBits} (agree : sameBits f g) :
    preferLeft f g = preferLeft g f := by
  have a := merge_bits agree
  have b := merge_bits (f := g) (g := f)
    (fun i u v hu hv => (agree i v u hv hu).symm)
  exact (refines_order _).2 _ (merge_least _ _ _ a.2 a.1)
    (merge_least _ _ _ b.2 b.1)

/-!
### 11.12  Pulling a requirement back to lists

A requirement U on records is *dense* if every bounded
record has a bounded refinement in U. A branch *hits*
U when it reads some bounded member of U. We put
the bound into both definitions so an unrelated
unbounded record cannot supply a witness.

Let the translated requirement on lists ask for some
bounded f in U refined by the record of the list.
The witnessing f remains part of the evidence even
when U ceases to hold after further refinement.

**Lemma 11.12.** Translation takes a dense requirement
on records to a dense requirement on lists.

**Proof.** Start with s. Apply density to its bounded
record and obtain a stronger g in U. Section 11.7
places a list t below g in the forcing order. The
record of t refines the record of s by composition.
Reflect this comparison by Section 11.5, so t extends
s. The same g witnesses the translated requirement
on t. □

The next step checks the effect on a single branch.
It will not require density.
-/

def BitsDense (U : PartialBits → Prop) : Prop :=
  ∀ f, BoundedBits f → ∃ g, BoundedBits g ∧ RefinesBits g f ∧ U g

def BitsHit (x : Branch) (U : PartialBits → Prop) : Prop :=
  ∃ f, BoundedBits f ∧ ReadsBits x f ∧ U f

def toStems (U : PartialBits → Prop) (s : Condition) : Prop :=
  ∃ f, BoundedBits f ∧ RefinesBits (asBits s) f ∧ U f

theorem to_stems_dense {U : PartialBits → Prop} (d : BitsDense U) :
    Dense (toStems U) := by
  intro s
  obtain ⟨g, bg, ge, visit⟩ := d _ (as_bits_bounded s)
  obtain ⟨t, tg⟩ := as_bits_dense bg
  exact ⟨t, (as_bits_reflect s t).mp (refines_trans tg ge),
    g, bg, tg, visit⟩

/-!
### 11.13  Countably many requirements revisited

**Theorem 11.13.** A branch hits the translated
requirement precisely when it hits the original one.
Consequently any bounded record can be read by a
branch meeting a given sequence of dense requirements
on records.

**Proof.** A hit on the translation supplies a fitting
list s and a bounded record f in U refined by its
record. The branch reads the record of s and hence f.
Conversely take a bounded f in U read by this branch.
Use Section 11.7 along that branch. The resulting list
fits it and witnesses the translation by means of f.

For the second assertion first refine the starting
record by a list. Translate each requirement and use
Section 11.12 to obtain density on lists. Apply
Section 2.6 from the chosen initial list. The resulting
branch reads the initial record by weakening. At each
index the first part of this theorem turns its hit on
the translation into a hit on the original requirement. □
-/

theorem to_stems_hit (x : Branch) (U : PartialBits → Prop) :
    Hits x (toStems U) ↔ BitsHit x U := by
  constructor
  · rintro ⟨s, hs, f, bf, sf, visit⟩
    exact ⟨f, bf, read_weaker ((as_bits_read _ _).mpr hs) sf, visit⟩
  · rintro ⟨f, bf, hx, visit⟩
    obtain ⟨s, hs, sf⟩ := initial_refinement bf hx
    exact ⟨s, hs, f, bf, sf, visit⟩

theorem bits_meet {U : Nat → PartialBits → Prop}
    (h : ∀ i, BitsDense (U i)) {f : PartialBits} (bf : BoundedBits f) :
    ∃ x, ReadsBits x f ∧ ∀ i, BitsHit x (U i) := by
  obtain ⟨s, sf⟩ := as_bits_dense bf
  obtain ⟨x, hx, meet⟩ := meet_countably (D := fun i => toStems (U i))
    (fun i => to_stems_dense (h i)) s
  exact ⟨x, read_weaker ((as_bits_read _ _).mpr hx) sf,
    fun i => (to_stems_hit x _).mp (meet i)⟩

/-!
### 11.14  Exercise. The wrong translation

**Problem.** Require the first coordinate to be blank
and the second to be true. Find a branch meeting this
requirement that does not hit its direct inverse image
under the list representation.

**Difficulty.** ★★★

**Conceptual hint.** A blank can be a requirement in
its own right. We have imposed no closure on U.

**Strategy.** Use the branch from Section 1.2 with
third switch off and the singleton from Section 11.6.
Check what happens to coordinate zero in a list.

**Solution.** The singleton recording true at one is
bounded, meets both requirements and is read by this
branch. At index one both values are true. Elsewhere
the singleton cannot give a recorded answer. A list
meeting the direct inverse image would have an answer
at one. Its length must exceed one, so lookup at zero
also succeeds, contradicting the required blank. □
-/

def freeZero (f : PartialBits) : Prop :=
  f 0 = none ∧ f 1 = some true

theorem direct_pull_fails :
    BitsHit (window false) freeZero ∧
      ¬ Hits (window false) (fun s => freeZero (asBits s)) := by
  constructor
  · refine ⟨loneBit 1 true, lone_bound _ _, ?_, rfl, rfl⟩
    intro i b e
    by_cases h : i = 1
    · subst i
      exact Option.some.inj (show some (window false 1) = some b from e)
    · simp [loneBit, h] at e
  · rintro ⟨s, _, h, e⟩
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp
      (show s[1]? = some true from e)
    have hz : 0 < s.length := Nat.lt_trans (by decide : 0 < 1) hi
    change s[0]? = none at h
    rw [List.getElem?_eq_getElem hz] at h
    contradiction

/-!
### 11.15  Filters on partial records

A *record filter* is a nonempty family of bounded records,
closed under weakening, such that every two members have
a common refinement in the family. We have kept the
ambient type of all optional functions. Thus the first
clause of the definition checks the support of every
member, even when no support bound accompanies the input.

**Lemma 11.15.** A record weaker than a bounded record
is bounded. Hence the weakening clause can quantify over
all functions.

**Proof.** Suppose g refines f and that g has no entries
from n onward. Fix an index at or beyond n. If f has no
entry there we have the desired result. Otherwise take
its recorded bit and apply refinement. This gives an
entry of g at the same coordinate, contrary to its
bound. Use n itself as the bound for f. □

This small point will allow us to state equality of
families on the same ambient type rather than keeping
track of how their members were certified.
-/

def RecordFilter (H : PartialBits → Prop) : Prop :=
  (∀ f, H f → BoundedBits f) ∧ (∃ f, H f) ∧
  (∀ f g, H g → RefinesBits g f → H f) ∧
  ∀ f g, H f → H g → ∃ h, H h ∧ RefinesBits h f ∧ RefinesBits h g

theorem bounded_weaker {f g : PartialBits} (bg : BoundedBits g)
    (gf : RefinesBits g f) : BoundedBits f := by
  obtain ⟨n, hn⟩ := bg
  refine ⟨n, fun i hi => ?_⟩
  cases e : f i with
  | none => rfl
  | some v =>
    have h := gf i v e
    rw [hn i hi] at h
    contradiction

/-!
### 11.16  The filter of a branch

Given a branch x, retain just the bounded records it
reads. We claim the resulting family is a record filter.

**Proof.** Boundedness is built in. The empty list gives
a bounded record read by x. For an arbitrary weakening,
use Section 11.15 to keep the bound and Section 11.1
to keep the reading.

Consider two members f and g. Their common reading gives
compatibility by Section 11.8. The local compatibility
test gives agreement on their overlap. Take the merge
of the records. It is bounded and refines both by
Section 11.10 and Section 11.9.

It remains to show that x reads the merge. Fix an answer
in it. If f is blank at that coordinate, the answer
comes from g and x gives it. If f records a bit, the
merge returns this very bit, so the reading of f applies.
The merge is therefore a member, proving directedness. □

A common refinement chosen solely by compatibility would
lack this last check against the particular branch.
-/

def recordsOf (x : Branch) (f : PartialBits) : Prop :=
  BoundedBits f ∧ ReadsBits x f

theorem records_filter (x : Branch) : RecordFilter (recordsOf x) := by
  refine ⟨fun _ h => h.1, ⟨asBits [], as_bits_bounded _,
    (as_bits_read _ _).mpr (fits_empty x)⟩, ?_, ?_⟩
  · intro f g h gf
    exact ⟨bounded_weaker h.1 gf, read_weaker h.2 gf⟩
  · intro f g hf hg
    have common := (joint_bits_iff hf.1 hg.1).mpr ⟨x, hf.2, hg.2⟩
    have agree := (joint_bit_test hf.1 hg.1).mp common
    refine ⟨_, ⟨merge_bound hf.1 hg.1, ?_⟩, merge_bits agree⟩
    intro i b e
    cases k : f i with
    | none =>
      simp [preferLeft, k] at e
      exact hg.2 i b e
    | some v =>
      simp [preferLeft, k] at e
      subst v
      exact hf.2 i b k

/-!
### 11.17  Deciding individual coordinates

A partial record *decides* i if it has an answer there.
A family is *total* if it contains a record deciding i
for each natural number i. Different indices may use
different witnesses.

**Lemma 11.17.** For any fixed i the records deciding
i form a dense requirement.

**Proof.** Starting with a bounded record, refine it
by a list s using Section 11.7. By Section 2.1 some
extension t of s forces a Boolean answer at i. The
record of t refines the original record by Section 11.5
and transitivity. The bit test of Section 1.6 converts
the forcing assertion to the required lookup. □

**Example.** Every branch gives a total family. For
coordinate i, take its observation through i. This
list fits the branch and its length exceeds i. Its
record is therefore read by the branch and has an
answer there. Boundedness holds for every list record.

The next argument reverses the perspective. Instead of
starting from the branch we start with a total filter
and ask what it forces a reading to look like.
-/

def recordsDecide (i : Nat) (f : PartialBits) : Prop :=
  ∃ b, f i = some b

theorem records_decide_dense (i : Nat) : BitsDense (recordsDecide i) := by
  intro f bf
  obtain ⟨s, sf⟩ := as_bits_dense bf
  obtain ⟨t, ext, b, answer⟩ := decisions_dense i s
  exact ⟨asBits t, as_bits_bounded _,
    refines_trans ((as_bits_reflect _ _).mpr ext) sf,
    b, (bit_test t i b).mp answer⟩

def TotalRecords (H : PartialBits → Prop) : Prop :=
  ∀ i, ∃ f, H f ∧ recordsDecide i f

theorem records_total (x : Branch) : TotalRecords (recordsOf x) := by
  intro i
  obtain ⟨h, long⟩ := observe_spec x i
  exact ⟨asBits (observe x i), ⟨as_bits_bounded _, (as_bits_read _ _).mpr h⟩,
    _, List.getElem?_eq_getElem long⟩

/-!
### 11.18  Extracting a common reading

**Proposition 11.18.** There is a branch reading every
member of a total record filter.

**Proof.** First take two filter members. Directedness
supplies a common refinement inside the filter and hence
a bounded one. Section 11.10 gives agreement at each
coordinate where both have an answer.

Now fix i. Totality supplies a member g recording b
there. If any member f records c there, apply agreement
to g and f at i to get b equal to c. Thus b agrees
with every recorded answer at i.

Use classical choice on these existence statements,
one per coordinate, to form a function x. Given a member
f and any answer at i, the specification of the choice
at i proves the required equality. This verifies the
reading condition for the same x on every member. □

The choice here is made in the ambient theory. Compare
the quite different problem of exhibiting a set inside
a domain in Section 10.102.
-/

theorem records_agree {H : PartialBits → Prop} (filter : RecordFilter H)
    {f g : PartialBits} (a : H f) (b : H g) : sameBits f g := by
  obtain ⟨h, hh, hf, hg⟩ := filter.2.2.2 f g a b
  exact (joint_bit_test (filter.1 _ a) (filter.1 _ b)).mp
    ⟨h, filter.1 _ hh, hf, hg⟩

theorem realized_coordinate {H : PartialBits → Prop}
    (filter : RecordFilter H) (total : TotalRecords H) (i : Nat) :
    ∃ b, ∀ f, H f → ∀ c, f i = some c → b = c := by
  obtain ⟨g, hg, b, e⟩ := total i
  exact ⟨b, fun _ hf c eq => records_agree filter hg hf i b c e eq⟩

theorem records_realized {H : PartialBits → Prop}
    (filter : RecordFilter H) (total : TotalRecords H) :
    ∃ x, ∀ f, H f → ReadsBits x f := by
  let a := realized_coordinate filter total
  exact ⟨fun i => Classical.choose (a i),
    fun f hf i b e => Classical.choose_spec (a i) f hf b e⟩

/-!
### 11.19  Exercise. A finite collection of answers

**Problem.** Given a total record filter and n, find
one member deciding every coordinate below n.

**Difficulty.** ★★★

**Conceptual hint.** Totality supplies answers one at
a time. Directedness combines a finite number of them.

**Strategy.** Induct on the length of the interval.
At zero an actual member is still required.

**Solution.** Take any member at zero by nonemptiness.
There are no coordinates below zero. For the successor
choose a member covering the old interval and a second
member answering at n. Take a common refinement in the
filter. An index below the successor either belongs to
the old interval or equals n. In the first case lift its
old answer through the first refinement. In the second
lift the new answer through the second refinement. □

The order of the quantifiers in the problem is essential.
The witness may depend on the bound n.
-/

theorem covers_initial {H : PartialBits → Prop}
    (filter : RecordFilter H) (total : TotalRecords H) (n : Nat) :
    ∃ f, H f ∧ ∀ i < n, recordsDecide i f := by
  induction n with
  | zero =>
    obtain ⟨f, hf⟩ := filter.2.1
    exact ⟨f, hf, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨f, hf, cover⟩ := ih
    obtain ⟨g, hg, b, e⟩ := total n
    obtain ⟨h, hh, a, c⟩ := filter.2.2.2 f g hf hg
    refine ⟨h, hh, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k | rfl
    · obtain ⟨v, hv⟩ := cover i k
      exact ⟨v, a i v hv⟩
    · exact ⟨b, c n b e⟩

/-!
### 11.20  The reverse inclusion

**Theorem 11.20.** Suppose x reads every member of a
total record filter H. Then H consists of exactly the
bounded records read by x.

**Proof.** Test an arbitrary record f. If it belongs
to H, boundedness follows from the first filter law and
the reading is given.

Conversely suppose f is bounded by n and is read by x.
Choose g in H deciding all positions below n by
Section 11.19. We claim g refines f. Take an answer b
of f at i. The bound forces i below n, so g records
some c at i. Since x reads g, c is the value of x
there. Since x reads f, b is that same value. Thus
g actually records b. This proves refinement, and
weakening now puts f in H. □

The argument is finite even though H can be infinite.
The bound used for the last application of directedness
comes from the record we want to recover.
-/

theorem record_recovery {H : PartialBits → Prop}
    (filter : RecordFilter H) (total : TotalRecords H)
    {x : Branch} (hx : ∀ f, H f → ReadsBits x f) :
    H = recordsOf x := by
  funext f
  apply propext
  constructor
  · exact fun h => ⟨filter.1 f h, hx f h⟩
  · rintro ⟨⟨n, hn⟩, read⟩
    obtain ⟨g, hg, cover⟩ := covers_initial filter total n
    apply filter.2.2.1 f g hg
    intro i b e
    have short : i < n := by
      by_contra miss
      rw [hn i (Nat.le_of_not_gt miss)] at e
      contradiction
    obtain ⟨c, eq⟩ := cover i short
    have same := (hx g hg i c eq).symm.trans (read i b e)
    exact eq.trans (congrArg some same)

/-!
### 11.21  Exercise. Unique representation

**Problem.** Show that two branches giving the same
family of bounded records coincide. Characterize total
record filters by existence of a unique representing
branch.

**Difficulty.** ★★★★

**Conceptual hint.** Recover equality at a coordinate
by choosing a deciding record in the common family.

**Strategy.** For existence use Section 11.18 and
Section 11.20. In the converse direction discard the
uniqueness proof after extracting the representation.

**Solution.** At any i, totality for the first branch
gives a record with an answer b. By equality of the
families both branches read this record, hence both
give b at i. Function extensionality proves injectivity.
For a total filter take a common reading and recover
the filter as its family. Any other representation
gives equality of the two families and therefore of the
two branches. Conversely substitute the representing
family. It is a filter by Section 11.16 and total by
Section 11.17. □
-/

theorem records_injective : Function.Injective recordsOf := by
  intro x y e
  funext i
  obtain ⟨f, hf, b, hb⟩ := records_total x i
  have a := hf.2 i b hb
  rw [e] at hf
  exact a.trans (hf.2 i b hb).symm

theorem records_representation (H : PartialBits → Prop) :
    (RecordFilter H ∧ TotalRecords H) ↔ ∃! x, H = recordsOf x := by
  constructor
  · rintro ⟨filter, total⟩
    obtain ⟨x, hx⟩ := records_realized filter total
    have e := record_recovery filter total hx
    exact ⟨x, e, fun y hy => records_injective (hy.symm.trans e)⟩
  · rintro ⟨x, rfl, _⟩
    exact ⟨records_filter x, records_total x⟩

/-!
### 11.22  A name using only singleton records

A branch x admits the singleton record with answer b
at n precisely when x gives b there. In one direction
read the record at n. Conversely use its support bound.
At n the singleton test identifies any proposed answer
with b. At a different coordinate there can be no
answer, so the reading test is complete.

Build a name by taking one slot per natural number n.
Label it with the singleton record giving true at n
and attach the check name for its numeral. Use the
record of the empty list as the common guard. Call the
result the *Cohen name* for the set of on positions.

**Lemma 11.22.** A set z belongs to the evaluated name
in the family of x precisely when some coordinate n
has value true and its numeral equals z.

**Proof.** The empty list fits x, so its record is a
member. Apply the selection calculation of Section 7.6
to the name. The resulting label test at n is exactly
admission of the singleton just analyzed. Replace it
by the bit equation and retain the numeral equality. □
-/

theorem lone_read (x : Branch) (n : Nat) (b : Bool) :
    recordsOf x (loneBit n b) ↔ x n = b := by
  constructor
  · exact fun h => h.2 n b (by simp [loneBit])
  · intro hn
    refine ⟨lone_bound n b, ?_⟩
    intro i c e
    by_cases h : i = n
    · subst i
      simp [loneBit] at e
      exact hn.trans e
    · simp [loneBit, h] at e

noncomputable def cohenName : NameTree PartialBits :=
  namedSelection (asBits []) (fun n => loneBit n true) numeral

theorem cohen_mem (x : Branch) (z : ZFSet.{0}) :
    z ∈ value (recordsOf x) cohenName ↔
      ∃ n, x n = true ∧ numeral n = z := by
  have empty : recordsOf x (asBits []) :=
    ⟨as_bits_bounded _, (as_bits_read _ _).mpr (fits_empty x)⟩
  rw [cohenName, selection_mem empty]
  exact exists_congr fun n => and_congr (lone_read x n true) Iff.rfl

/-!
### 11.23  Exercise. Equality of the two real names

**Problem.** Compare the values of the names in
Section 11.22 and Section 7.12 on the same branch.
Recover that branch by decoding the first value.

**Difficulty.** ★★★

**Conceptual hint.** The two names use different label
types. Their values inhabit the same universe.

**Strategy.** Test an arbitrary set z for membership.
In the direction starting from the list name, recover
the numeral presentation from the selection calculation.

**Solution.** From membership in the partial record
value obtain a true bit and a numeral equal to z.
Substitute the numeral. The bit calculation of
Section 7.13 gives membership in the other value.
Conversely unpack a slot of the list name using the
empty guard. It gives an index n, a fitting list
forcing true there, and the numeral equation. Apply
the forcing assertion to the branch itself. These data
witness membership by Section 11.22. Extensionality
gives equality. Substituting it into the decoder and
using Section 7.14 recovers the branch. □
-/

theorem cohen_eq_ones (x : Branch) :
    value (recordsOf x) cohenName = value (Fits x) onesName := by
  apply ZFSet.ext
  intro z
  rw [cohen_mem]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact (bit_read x n).mpr hn
  · intro h
    rw [onesName, selection_mem (fits_empty x)] at h
    obtain ⟨⟨⟨n, s⟩, d⟩, hs, e⟩ := h
    exact ⟨n, d x hs, e⟩

theorem cohen_decode (x : Branch) :
    decodeBits (value (recordsOf x) cohenName) = x := by
  rw [cohen_eq_ones, read_back]

/-!
### 11.24  Separating two branches

A record *excludes* y if y fails to read it. For each
fixed y exclusion is dense. Indeed, refine any bounded
record by a list s and then extend s to a list t which
y fails to fit, using Section 2.7. The record of t
refines the starting record by Section 11.5 and is
bounded. Reading it would make y fit t.

**Lemma 11.24.** A branch x hits this requirement
exactly when x differs from y.

**Proof.** A hit supplies a record read by x and
excluded by y, so equality is impossible. Conversely
if the two branches differ, there must be a coordinate
i where their answers differ. Otherwise double negation
elimination at each coordinate would imply equality
by function extensionality.

Take the singleton record carrying the value of x at i.
Section 11.22 puts it in the family of x. A reading
by y would put it in the family of y as well, since
its support is bounded. Section 11.22 would then give
equality of the two bits, a contradiction. □
-/

def excludesBranch (y : Branch) (f : PartialBits) : Prop :=
  ¬ ReadsBits y f

theorem excludes_dense (y : Branch) : BitsDense (excludesBranch y) := by
  intro f bf
  obtain ⟨s, sf⟩ := as_bits_dense bf
  obtain ⟨t, ext, avoid⟩ := avoid_dense y s
  exact ⟨asBits t, as_bits_bounded _,
    refines_trans ((as_bits_reflect _ _).mpr ext) sf,
    fun r => avoid ((as_bits_read y t).mp r)⟩

theorem excludes_hit (x y : Branch) :
    BitsHit x (excludesBranch y) ↔ x ≠ y := by
  constructor
  · rintro ⟨f, _, r, bad⟩ rfl
    exact bad r
  · intro ne
    have diff : ∃ i, x i ≠ y i := by
      by_contra miss
      apply ne
      funext i
      exact Classical.byContradiction fun h => miss ⟨i, h⟩
    obtain ⟨i, d⟩ := diff
    have a := (lone_read x i (x i)).mpr rfl
    exact ⟨_, a.1, a.2, fun r =>
      d ((lone_read y i (x i)).mp ⟨a.1, r⟩).symm⟩

/-!
### 11.25  Meeting and then excluding

Suppose U is dense and we also want to exclude a fixed
branch y. A refinement used for exclusion might lose
membership in U. To remember a hit, ask for a record
g excluding y and a bounded record f in U that g
refines.

**Lemma 11.25.** This combined requirement is dense.
Any branch meeting it hits U and differs from y.

**Proof.** Start with a bounded input. By density of U
take a bounded refinement g in U. By Section 11.24 take
a further bounded refinement h excluding y. The record
h refines the starting input by transitivity. Keep g
as the earlier witness and h as the final one.

Now let a branch read a final witness. By weakening it
reads the earlier bounded witness in U. It also reads
a bounded record excluding y, so it differs from y by
Section 11.24. □

There is no closure assumption on U. The proof uses two
records and a comparison between them. The next theorem
applies this construction separately at each index.
-/

def precededBy (U : PartialBits → Prop) (y : Branch) (g : PartialBits) :
    Prop :=
  excludesBranch y g ∧ ∃ f, BoundedBits f ∧ RefinesBits g f ∧ U f

theorem preceded_dense {U : PartialBits → Prop}
    (hu : BitsDense U) (y : Branch) : BitsDense (precededBy U y) := by
  intro f bf
  obtain ⟨g, bg, gf, visit⟩ := hu f bf
  obtain ⟨h, bh, hg, away⟩ := excludes_dense y g bg
  exact ⟨h, bh, refines_trans hg gf, away, g, bg, hg, visit⟩

theorem preceded_hit {U : PartialBits → Prop} {x y : Branch}
    (h : BitsHit x (precededBy U y)) : BitsHit x U ∧ x ≠ y := by
  obtain ⟨g, bg, r, away, f, bf, gf, visit⟩ := h
  exact ⟨⟨f, bf, read_weaker r gf, visit⟩,
    (excludes_hit x y).mp ⟨g, bg, r, away⟩⟩

/-!
### 11.26  A real outside a prescribed list

**Theorem 11.26.** Given a bounded record, a sequence
of dense requirements and a sequence Z of sets, there
is a total record filter containing that record which
meets every requirement and whose Cohen name evaluates
to a set different from every entry of Z.

**Proof.** At index i combine requirement i with
exclusion of the branch obtained by decoding Z at i.
Section 11.25 gives density. Use Section 11.13 through
the starting record and take the family of the resulting
branch x. It is a total filter containing that record.
For each i, recover a hit on the original requirement
by Section 11.25. Its bounded witness read by x belongs
to the filter. If the evaluated name equalled entry i,
decoding and Section 11.23 would identify x with the
excluded branch. This contradicts the other conclusion
of Section 11.25. □

Both sequences are specified externally. Applying the
result to a model requires separate justification that
the relevant dense sets and candidate reals are covered.
-/

theorem cohen_escape {U : Nat → PartialBits → Prop}
    (dense : ∀ i, BitsDense (U i)) (Z : Nat → ZFSet.{0})
    {f : PartialBits} (bf : BoundedBits f) :
    ∃ H, RecordFilter H ∧ TotalRecords H ∧ H f ∧
      (∀ i, ∃ g, H g ∧ U i g) ∧ ∀ i, value H cohenName ≠ Z i := by
  let V := fun i => precededBy (U i) (decodeBits (Z i))
  have d : ∀ i, BitsDense (V i) := fun i => preceded_dense (dense i) _
  obtain ⟨x, hx, meet⟩ := bits_meet d bf
  refine ⟨recordsOf x, records_filter x, records_total x, ⟨bf, hx⟩, ?_, ?_⟩
  · intro i
    obtain ⟨g, bg, r, visit⟩ := (preceded_hit (meet i)).1
    exact ⟨g, ⟨bg, r⟩, visit⟩
  · intro i e
    apply (preceded_hit (meet i)).2
    rw [← e, cohen_decode]

end MathBooks.Forcing
