import Std

namespace MathBooks.AlgorithmsStudy

/-!
# Algorithms · Verified study edition

Undergraduate study chapters, December 2026. This is a partial companion to
D12 Algorithms. The code uses Lean 4.36.0 and its bundled standard library.
The proofs establish the stated properties of the definitions below. They
do not establish machine-level running times.

Topic reference: Duc-Tam Nguyen, *Math 3.0, Volume D12: Algorithms*,
version 0.1.89 (2026), CC BY-NC-SA 4.0. This companion is distributed
under CC BY-NC-SA 4.0 and has newly written
exposition, implementations and proofs. The reference informs the subject
selection. See https://creativecommons.org/licenses/by-nc-sa/4.0/ .
-/

/-!
## 1. Insertion sort

To insert a natural number into an ordered list, compare it with the
first element. If it is no larger, place it at the front. Otherwise retain
the first element and insert into the remaining list. For example, inserting
3 into `[1, 4, 7]` first keeps 1 and then places 3 before 4.

Two separate properties describe sorting. The output must be ordered, and
it must be a permutation of the input. Membership alone would not ensure
that repeated elements are preserved.
-/

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sort xs)

/-!
**A1. Membership.** The inserted list contains exactly the old elements
and the inserted value. Induction on the list handles the case in which
the first element is retained.
-/
theorem mem_insert (x z : Nat) (xs : List Nat) :
    z ∈ insert x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    by_cases h : x ≤ y
    · simp [insert, h]
    · simp [insert, h, ih, or_left_comm]

/-!
**A2. Preservation of multiplicity.** When the new element passes the
head, the induction hypothesis moves it to the front of the tail.
A swap then exchanges it with the retained head.
-/
theorem insert_perm (x : Nat) (xs : List Nat) :
    (insert x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    by_cases h : x ≤ y
    · simp [insert, h]
    · simpa [insert, h] using
        ((List.Perm.cons y ih).trans (List.Perm.swap x y ys))

/-!
**A3. Sorting is a permutation.** Apply A2 to the sorted tail, then
lift its permutation proof under the common head.
-/
theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insert_perm x (sort xs)).trans (List.Perm.cons x ih)

/-!
**A4. Insertion preserves order.** If the new value is at most the head,
transitivity places it below every element of the tail. Otherwise the
retained head is at most the new value and every old tail element.
A1 identifies the possible members of the recursively inserted tail.
-/
theorem insert_sorted (x : Nat) (xs : List Nat)
    (hs : xs.Pairwise (· ≤ ·)) : (insert x xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hs
    by_cases h : x ≤ y
    · simp only [insert, h]
      apply List.pairwise_cons.mpr
      refine ⟨?_, hs⟩
      intro z hz
      rcases List.mem_cons.mp hz with he | hm
      · simpa [he] using h
      · exact Nat.le_trans h (hy z hm)
    · have h' : y ≤ x := by omega
      simp only [insert, h]
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih hys⟩
      intro z hz
      rcases (mem_insert x z ys).mp hz with he | hm
      · simpa [he] using h'
      · exact hy z hm

/-!
**A5. The result is ordered.** The empty list is ordered. For a nonempty
list, the induction hypothesis orders the tail and A4 handles its head.
-/
theorem sort_sorted (xs : List Nat) : (sort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [sort]
  | cons x xs ih => exact insert_sorted x (sort xs) ih

/-!
**A6. Length and membership.** A permutation has the same length and
members as the original list. These consequences are weaker than A3.
-/
theorem sort_length (xs : List Nat) : (sort xs).length = xs.length :=
  (sort_perm xs).length_eq

theorem sort_contains (x : Nat) (xs : List Nat) :
    x ∈ sort xs ↔ x ∈ xs := (sort_perm xs).mem_iff

/-!
Try the following exercises.

1. Insert 2 into `[1, 2, 5]`. Explain why both copies of 2 remain.
2. Prove that sorting preserves length using A3.
3. Explain why equal membership and equal length alone do not characterize
   permutations. The lists `[1, 1, 2]` and `[1, 2, 2]` are a counterexample.

For exercise 2, apply the length equality of a permutation. For exercise 3,
count the occurrences of 1 in the two lists.
-/
example (xs : List Nat) : (sort xs).length = xs.length := sort_length xs

example : insert 2 [1, 2, 5] = [1, 2, 2, 5] := by decide

example : ¬ ([1, 1, 2] : List Nat).Perm [1, 2, 2] := by decide

/-!
## 2. Binary search on a monotone predicate

Suppose a Boolean predicate is false up to some boundary and true from
that boundary onward. Search the half-open interval `[lo, hi)`. If the
midpoint satisfies the predicate, retain the left interval. Otherwise
discard the midpoint and everything to its left. The result may equal
hi, which represents the absence of a satisfying index in the interval.

The measure hi - lo decreases on either recursive call. In particular,
when the interval has length one, both recursive intervals are empty.
-/
def lowerBound (p : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if p mid then lowerBound p lo mid else lowerBound p (mid + 1) hi
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-!
**B1. Search specification.** The result lies between the endpoints.
Every earlier index in the interval fails the predicate. If the result
is below hi, it satisfies the predicate. Monotonicity is needed in the
right branch to show that an index at or below a failed midpoint fails.
The recursive proof follows the same decreasing interval as the search.
-/
theorem lowerBound_spec (p : Nat → Bool)
    (mono : ∀ a b, a ≤ b → p a = true → p b = true)
    (lo hi : Nat) (hle : lo ≤ hi) :
    let r := lowerBound p lo hi
    lo ≤ r ∧ r ≤ hi ∧
      (∀ i, lo ≤ i → i < r → p i = false) ∧ (r < hi → p r = true) := by
  by_cases h : lo < hi
  · let mid := (lo + hi) / 2
    have hm : lo ≤ mid ∧ mid < hi := by dsimp [mid]; omega
    by_cases hp : p mid = true
    · have recS := lowerBound_spec p mono lo mid hm.1
      have eqn : lowerBound p lo hi = lowerBound p lo mid := by
        rw [lowerBound]; simp [h, mid, hp]
      dsimp
      rw [eqn]
      dsimp at recS
      obtain ⟨hl, hr, hf, ht⟩ := recS
      refine ⟨hl, by omega, hf, ?_⟩
      intro _
      by_cases he : lowerBound p lo mid < mid
      · exact ht he
      · have : lowerBound p lo mid = mid := by omega
        simpa [this] using hp
    · have hp' : p mid = false := by cases he : p mid <;> simp_all
      have recS := lowerBound_spec p mono (mid + 1) hi (by omega)
      have eqn : lowerBound p lo hi = lowerBound p (mid + 1) hi := by
        rw [lowerBound]; simp [h, mid, hp]
      dsimp
      rw [eqn]
      dsimp at recS
      obtain ⟨hl, hr, hf, ht⟩ := recS
      refine ⟨by omega, hr, ?_, ht⟩
      intro i hil hir
      by_cases hi' : mid < i
      · exact hf i (by omega) hir
      · have : p i ≠ true := by
          intro hpi
          have := mono i mid (by omega) hpi
          simp [hp'] at this
        cases he : p i <;> simp_all
  · have eqn : lowerBound p lo hi = lo := by rw [lowerBound]; simp [h]
    dsimp
    rw [eqn]
    exact ⟨Nat.le_refl _, hle, by intros; omega, by intro; omega⟩
termination_by hi - lo
decreasing_by all_goals dsimp [mid] at *; omega

/-!
For example, searching `[0, 10)` for the first index at least 6 returns
6. Searching for an index at least 12 returns the upper endpoint 10.
The endpoint is a sentinel and need not satisfy the predicate.

Exercise. Show that searching an empty interval returns its lower
endpoint. Unfold the definition and use the fact that lo < lo is false.
-/
example (p : Nat → Bool) (lo : Nat) : lowerBound p lo lo = lo := by
  rw [lowerBound]
  simp

#guard lowerBound (fun n => decide (6 ≤ n)) 0 10 == 6
#guard lowerBound (fun n => decide (12 ≤ n)) 0 10 == 10

/-!
## 3. Potential and amortized bounds

A costly operation can be paid for by a decrease in a stored potential.
For a sequence of states indexed by natural numbers, suppose the actual
cost of step i is at most its charge plus the potential before the step
minus the potential after it. Summing cancels every intermediate
potential. Integer costs allow the subtraction to have its usual meaning.
-/
def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => total f n + f n

/-!
**C1. Telescoping bound.** Induct on the number of steps. Add the
one-step inequality to the induction hypothesis and cancel the two
occurrences of the intermediate potential.
-/
theorem total_bound (cost charge potential : Nat → Int)
    (step : ∀ i, cost i ≤ charge i + potential i - potential (i + 1))
    (n : Nat) :
    total cost n ≤ total charge n + potential 0 - potential n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hn := step n
    simp only [total]
    omega

/-!
**C2. Nonnegative potential.** If the final potential is nonnegative,
the total cost is bounded by the total charge plus the initial potential.
This is the form useful when the initial state has zero potential.
-/
theorem total_bound_nonnegative (cost charge potential : Nat → Int)
    (step : ∀ i, cost i ≤ charge i + potential i - potential (i + 1))
    (n : Nat) (nonneg : 0 ≤ potential n) :
    total cost n ≤ total charge n + potential 0 := by
  have h := total_bound cost charge potential step n
  omega

/-!
Exercise. If the initial potential is zero and every step has charge
at most c, explain why the total cost is at most n times c, assuming
the final potential is nonnegative. C2 gives the first inequality.
An induction on n establishes that the total charge is at most n times c.
-/
theorem total_uniform (charge : Nat → Int) (c : Int)
    (h : ∀ i, charge i ≤ c) (n : Nat) :
    total charge n ≤ (n : Int) * c := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hn := h n
    change total charge n + charge n ≤ ((n : Int) + 1) * c
    rw [Int.add_mul, Int.one_mul]
    omega

end MathBooks.AlgorithmsStudy
