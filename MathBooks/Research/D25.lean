import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D25

/-!
# Probabilistically Checkable Proofs

Research study draft · 2026

A verifier reads a small part of a proposed proof, using random coins to
choose its queries. Completeness asks for a proof that is always accepted
on a yes instance. Soundness limits the chance of accepting a no instance.
This draft formalizes finite acceptance counts and independent repetition.
The PCP theorem and its reductions require additional machinery and are
outside the present formal coverage.

The listings use Lean 4.36.0 and Std. All probability statements below
use uniform finite seed lists with multiplicity.
-/

/-!
# 1. Counting accepting seeds

Fix a proof and an input. A verifier becomes a Boolean function of its
random seed. The number of accepting seeds divided by the number of
seeds is the acceptance probability when the list is nonempty and
positions are chosen uniformly.

Exercise 1. Two of the three outcomes below accept.
-/
def accepts {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + accepts p xs

theorem accepts_append {α : Type} (p : α → Bool) (xs ys : List α) :
    accepts p (xs ++ ys) = accepts p xs + accepts p ys := by
  induction xs with
  | nil => simp [accepts]
  | cons x xs ih => simp [accepts, ih, Nat.add_assoc]

theorem accepts_bound {α : Type} (p : α → Bool) (xs : List α) :
    accepts p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases hp : p x <;> simp [accepts, hp] <;> omega

theorem exercise_count : accepts id [true, false, true] = 2 := by decide

/-!
# 2. Transforming the seed space

A change of representation may map each seed to an observable outcome.
Counting accepted outcomes after the map equals counting seeds with
the pulled-back predicate. Repeated outcomes retain their multiplicity.

Exercise 2. Mapping Boolean negation twice restores the input list.
-/
theorem accepts_map {α β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    accepts p (xs.map f) = accepts (fun x => p (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [accepts, ih]

theorem exercise_map : accepts id ([false, true].map Bool.not) = 1 := by decide

/-!
# 3. Complementary events

Every seed accepts or rejects. Adding the two counts recovers the size
of the seed list. This identity allows a rejection guarantee to be
translated into an acceptance bound without division.

Exercise 3. If two seeds accept among five, three reject.
-/
theorem accepts_partition {α : Type} (p : α → Bool) (xs : List α) :
    accepts p xs + accepts (fun x => !(p x)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [accepts, hp] at * <;> omega

theorem exercise_partition :
    accepts (fun b => !b) [true, false, true, true, true] = 1 := by decide

/-!
# 4. Pointwise guarantees

If every seed accepted by a stricter test is accepted by a looser one,
the strict test has at most as many accepting seeds. The proof compares
one seed at a time.

Exercise 4. Adding a condition to a test cannot increase its count.
-/
theorem accepts_mono {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    accepts p xs ≤ accepts q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, p y = true → q y = true := by
      intro y hy
      exact h y (by simp [hy])
    have hi := ih ht
    cases hp : p x <;> cases hq : q x <;> simp [accepts, hp, hq] at * <;> omega

theorem exercise_strict (a b : Bool) : (a && b) = true → a = true := by
  intro h
  exact (Bool.and_eq_true_iff.mp h).1

/-!
# 5. Independent pairs

For two independent uniform seeds, the sample space is the Cartesian
product of the two seed lists. A conjunction accepts precisely the
pairs for which each individual test accepts. Its count is the product
of the individual counts.

Exercise 5. Two accepting seeds in a list of three produce four accepting
ordered pairs when both tests must accept.
-/
def pairCount {α β : Type} (p : α → Bool) (q : β → Bool) :
    List α → List β → Nat
  | [], _ => 0
  | x :: xs, ys => (if p x then accepts q ys else 0) + pairCount p q xs ys

theorem pair_count {α β : Type} (p : α → Bool) (q : β → Bool)
    (xs : List α) (ys : List β) :
    pairCount p q xs ys = accepts p xs * accepts q ys := by
  induction xs with
  | nil => simp [pairCount, accepts]
  | cons x xs ih =>
    cases hp : p x <;> simp [pairCount, accepts, hp, ih, Nat.add_mul]

theorem exercise_pair : pairCount id id [true, false, true] [true, false, true] = 4 := by decide

/-!
# 6. Repetition counts

Independent repetition with acceptance only when all trials accept
multiplies the count at each step. The count after k repetitions is
a^k when a seeds accept in one trial. The total number of seed tuples
is n^k for n available seeds.

Exercise 6. Two accepting choices per trial give eight accepting tuples
after three trials.
-/
def repeatedCount (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => repeatedCount a k * a

theorem repeated_power (a k : Nat) : repeatedCount a k = a ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatedCount, ih, Nat.pow_succ]

theorem exercise_repeat : repeatedCount 2 3 = 8 := by decide

/-!
# 7. Soundness under repetition

Suppose at most a of n seeds accept, and a/n is bounded by u/v.
Cross multiplication avoids division. Independent repetition preserves
the bound after raising both sides to the same power. The interpretation
as a probability requires positive denominators.

Exercise 7. An acceptance fraction bounded by one half becomes at most
one eighth after three independent repetitions.
-/
theorem repeat_bound (a n u v k : Nat) (h : a * v ≤ n * u) :
    repeatedCount a k * v ^ k ≤ n ^ k * u ^ k := by
  rw [repeated_power, ← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h k

theorem exercise_soundness (a n : Nat) (h : a * 2 ≤ n) :
    repeatedCount a 3 * 8 ≤ n ^ 3 := by
  have ht := repeat_bound a n 1 2 3 (by simpa using h)
  simpa using ht

/-!
# 8. Completeness

A perfectly complete verifier has a proof for which every seed
accepts. Repeating the test with the same proof preserves perfect
completeness. The count formulation also covers the empty tuple,
which has exactly one outcome.

Exercise 8. If all n seeds accept, all n^k tuples accept.
-/
theorem repeat_complete (n k : Nat) : repeatedCount n k = n ^ k :=
  repeated_power n k

theorem exercise_complete : repeatedCount 5 2 = 25 := by decide

/-!
# 9. Query budgets

A verifier may read several proof positions per seed. When we repeat
it, the total number of reads is at most the sum of the individual
budgets. Repeated reads of the same position can reduce the number
of distinct positions, but the read count remains a safe upper bound.

Exercise 9. Three runs with at most four reads each use at most twelve
reads.
-/
def budget : List Nat → Nat
  | [] => 0
  | n :: ns => n + budget ns

theorem budget_bound (ns : List Nat) (b : Nat) (h : ∀ n ∈ ns, n ≤ b) :
    budget ns ≤ ns.length * b := by
  induction ns with
  | nil => simp [budget]
  | cons n ns ih =>
    have hn := h n (by simp)
    have ht : ∀ m ∈ ns, m ≤ b := by
      intro m hm
      exact h m (by simp [hm])
    have hi := ih ht
    simp only [budget, List.length_cons, Nat.succ_mul]
    omega

theorem exercise_budget : budget [4, 4, 4] = 12 := by decide

/-!
# 10. Proof-local observations

A nonadaptive verifier sees only the proof positions it queries.
Two proofs agreeing on those positions produce the same observation
list. An adaptive verifier additionally needs a transcript argument
showing that equal answers lead to equal next queries.

Exercise 10. Agreement at positions zero and two suffices for the
query sequence two, zero, two.
-/
def observe (proof : Nat → Bool) (queries : List Nat) : List Bool :=
  queries.map proof

theorem observe_agree (p q : Nat → Bool) (qs : List Nat)
    (h : ∀ i ∈ qs, p i = q i) : observe p qs = observe q qs := by
  induction qs with
  | nil => rfl
  | cons i qs ih =>
    have hi := h i (by simp)
    have ht : ∀ j ∈ qs, p j = q j := by
      intro j hj
      exact h j (by simp [hj])
    simp only [observe, List.map_cons]
    rw [hi]
    exact congrArg (List.cons (q i)) (ih ht)

theorem exercise_observe (p q : Nat → Bool) (h₀ : p 0 = q 0) (h₂ : p 2 = q 2) :
    observe p [2, 0, 2] = observe q [2, 0, 2] := by
  simp [observe, h₀, h₂]

/-!
# 11. Verifier invariance

A verifier that factors through its observations cannot distinguish
proofs with equal observations. This is the basic locality property
behind query lower bounds. The choice of query positions is fixed here.

Exercise 11. If two observations coincide, applying the same decision
rule gives the same answer.
-/
theorem decision_agree (decideOn : List Bool → Bool) (p q : Nat → Bool)
    (qs : List Nat) (h : ∀ i ∈ qs, p i = q i) :
    decideOn (observe p qs) = decideOn (observe q qs) :=
  congrArg decideOn (observe_agree p q qs h)

/-!
# 12. Soundness and completeness are different

A verifier that always accepts has perfect completeness on every yes
instance, but it has no nontrivial soundness on a no instance. A verifier
that always rejects has perfect soundness and fails completeness on
every yes instance. A PCP construction must establish both properties.

Exercise 12. The always-accept test accepts every seed.
-/
theorem always_accept {α : Type} (xs : List α) :
    accepts (fun _ => true) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [accepts, ih, Nat.add_comm]

theorem always_reject {α : Type} (xs : List α) :
    accepts (fun _ => false) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [accepts, ih]

/-!
# 13. From acceptance gaps to reductions

A gap reduction maps yes instances to objects with a fully satisfying
witness and no instances to objects where every witness misses a
specified fraction of tests. Proving such a reduction requires both
directions of the promise and a bound on output size.

The logical lemma below composes implications. It does not construct
a PCP verifier or prove the PCP theorem.

Exercise 13. If a yes instance maps to a fully accepted object and a
no instance maps to an object with a rejected seed for every proof,
the two cases stay distinct.
-/
theorem gap_separates (full rejected : Prop) (h : full → rejected → False) :
    ¬ (full ∧ rejected) := fun ⟨hf, hr⟩ => h hf hr

theorem exercise_gap (full rejected : Prop) (h : full → ¬ rejected) :
    rejected → ¬ full := fun hr hf => h hf hr

end D25
