import Std

namespace MathBooks.ProbabilisticMethodEdition

/-!
# The Probabilistic Method · An Undergraduate Lean 4 Edition

AItoBit Mathematics Series, December 2026. This original opening edition
presents the finite uniform counting form of the union bound. It covers
selected topics from the planned undergraduate volume.

Topic reference: Duc-Tam Nguyen, *Math 3.0, Volume D4: Probabilistic
Method*, version 0.1.89 (2026), CC BY-NC-SA 4.0. The exposition,
implementations and proofs are newly written. This edition is distributed
under CC BY-NC-SA 4.0. See https://creativecommons.org/licenses/by-nc-sa/4.0/ .
-/

/-!
## 1. Counting events

Choose an element uniformly from a finite list of outcomes. An event
is a Boolean test on an outcome. Its probability is the number of
positions passing the test divided by the list length, provided the list
is nonempty. Repeated entries represent separate equally likely positions.

For a fair six-sided die, the event of an even result has three
outcomes. The count is useful even before dividing by six.
-/

def count {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + count p xs

/-!
**P1.1. Count bound.** Each position contributes zero or one, so
the count cannot exceed the number of positions. Induct on the list
and split on the test at the head.
-/
theorem count_le_length {α : Type} (p : α → Bool) (xs : List α) :
    count p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases h : p x <;> simp [count, h] <;> omega

/-!
**P1.2. Complement.** Exactly one of a test and its negation succeeds
at each position. Summing these contributions gives the list length.
-/
theorem count_complement {α : Type} (p : α → Bool) (xs : List α) :
    count p xs + count (fun x => !(p x)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [count, h] at * <;> omega

/-!
## 2. Union bounds

A position that passes both tests is counted twice by the sum of
the individual counts and once by the union. Hence the union count
is at most that sum. This estimate needs no independence assumption.
-/
theorem count_union_le {α : Type} (p q : α → Bool) (xs : List α) :
    count (fun x => p x || q x) xs ≤ count p xs + count q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [count, hp, hq] at * <;> omega

def sumCounts {α : Type} (xs : List α) : List (α → Bool) → Nat
  | [] => 0
  | p :: ps => count p xs + sumCounts xs ps

/-!
**P2.1. Finite union bound.** Add one event at a time. Apply the
two-event bound and then the induction hypothesis for the remaining
events. The result can overcount positions that pass several tests.
-/
theorem union_bound {α : Type} (xs : List α) (events : List (α → Bool)) :
    count (fun x => events.any (fun p => p x)) xs ≤ sumCounts xs events := by
  induction events with
  | nil =>
    induction xs with
    | nil => simp [count, sumCounts]
    | cons x xs ih => simpa [count, sumCounts] using ih
  | cons p ps ih =>
    have h := count_union_le p (fun x => ps.any (fun q => q x)) xs
    change count (fun x => p x || ps.any (fun q => q x)) xs ≤
      count p xs + sumCounts xs ps
    omega

/-!
## 3. Existence by counting

If fewer than all positions pass a test, at least one fails. This
elementary observation is the engine of the probabilistic method
in a finite uniform space.
-/
theorem exists_failure_free {α : Type} (p : α → Bool) (xs : List α)
    (h : count p xs < xs.length) : ∃ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases hp : p x with
    | false => exact ⟨x, by simp, hp⟩
    | true =>
      have ht : count p xs < xs.length := by simp [count, hp] at h; omega
      obtain ⟨y, hy, hf⟩ := ih ht
      exact ⟨y, by simp [hy], hf⟩

/-!
**P3.1. Avoiding every bad event.** If the sum of the bad-event
counts is smaller than the number of outcomes, the union bound
shows that some outcome is outside the union. Its test is false
for every event.

For a die, let the bad events be rolling one and rolling two. Their
counts sum to two, below six, so a roll avoiding both exists.
The argument also works when the events overlap.
-/
theorem avoid_all {α : Type} (xs : List α) (events : List (α → Bool))
    (small : sumCounts xs events < xs.length) :
    ∃ x ∈ xs, ∀ p ∈ events, p x = false := by
  have h := union_bound xs events
  obtain ⟨x, hx, hf⟩ := exists_failure_free
    (fun x => events.any (fun p => p x)) xs (by omega)
  refine ⟨x, hx, ?_⟩
  intro p hp
  cases he : p x with
  | false => rfl
  | true =>
    have ht : events.any (fun p => p x) = true :=
      List.any_eq_true.mpr ⟨p, hp, he⟩
    change events.any (fun p => p x) = false at hf
    rw [ht] at hf
    contradiction

/-!
Exercise. On a four-outcome space, suppose two bad events have counts
one and two. Explain why some outcome avoids both. P3.1 applies since
one plus two is less than four. If the two counts were both two, the
bound alone would give no guarantee. The events could partition the space.
-/
#guard count (fun n : Nat => n % 2 == 0) [1, 2, 3, 4, 5, 6] == 3

end MathBooks.ProbabilisticMethodEdition
