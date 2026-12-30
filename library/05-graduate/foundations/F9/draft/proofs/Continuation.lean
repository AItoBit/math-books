import MathBooks.Forcing

set_option doc.verso.suggestions false
set_option warningAsError true

namespace MathBooks.Forcing

variable {P : Type} [Preorder P] {I : Type}
variable {T : Set (NameTree P)} {A : P → Prop}
variable {t : NameTree P} {v : Nat → NameTree P}
variable {f : Formula} {M : Domain} {x : ZFSet.{0}}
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

end MathBooks.Forcing
