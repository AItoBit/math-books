import Std

namespace MathBooks.CombinatoricsEdition

/-!
# Combinatorics · An Undergraduate Lean 4 Edition

AItoBit Mathematics Series, December 2026. This original opening edition
studies finite counting through executable lists and checked arguments.
It covers selected topics from the planned undergraduate volume.

Topic reference: Duc-Tam Nguyen, *Math 3.0, Volume D2: Combinatorics*,
version 0.1.89 (2026), CC BY-NC-SA 4.0. The exposition, implementations
and proofs here are newly written. This edition is distributed under
CC BY-NC-SA 4.0. See https://creativecommons.org/licenses/by-nc-sa/4.0/ .
-/

/-!
## 1. Choosing a fixed number of positions

Given a list of n distinct items, how many ways are there to select k
items in their original order? Separate the choices according to whether
the first item is selected. If it is omitted, choose k from the tail.
If it is included, choose k - 1 from the tail. This yields Pascal's
recurrence. Choosing zero items has one outcome, the empty list.

Our functions work on positions. If values repeat in the input, two
different choices can produce equal output lists.
-/

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binom n (k + 1) + binom n k

/-!
The enumerator implements the same split. The first list omits the
head. The mapped list adds it to every choice of one fewer item.
-/
def subsetsOfSize {α : Type} : List α → Nat → List (List α)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | _ :: _, 0 => [[]]
  | x :: xs, k + 1 =>
    subsetsOfSize xs (k + 1) ++ (subsetsOfSize xs k).map (x :: ·)

/-!
**C1.1. Counting selections.** Induct on the input list, keeping k
arbitrary. For positive k, lengths of concatenations add and mapping
preserves length. The resulting equation is precisely the recurrence
for the binomial coefficient.
-/
theorem subsets_count {α : Type} (xs : List α) (k : Nat) :
    (subsetsOfSize xs k).length = binom xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [subsetsOfSize, List.length_append, List.length_map,
        List.length_cons, binom, ih]

/-!
**C1.2. Soundness.** Every output is a sublist of the input of length k.
For an output from the first branch, skip the head. For one from the
second branch, retain the head and apply induction to its tail.
-/
theorem subsets_sound {α : Type} (xs ys : List α) (k : Nat)
    (h : ys ∈ subsetsOfSize xs k) :
    ys.Sublist xs ∧ ys.length = k := by
  induction xs generalizing ys k with
  | nil =>
    cases k with
    | zero =>
      have : ys = [] := by simpa [subsetsOfSize] using h
      subst ys
      exact ⟨List.Sublist.slnil, rfl⟩
    | succ k => simp [subsetsOfSize] at h
  | cons x xs ih =>
    cases k with
    | zero =>
      have : ys = [] := by simpa [subsetsOfSize] using h
      subst ys
      exact ⟨(List.nil_sublist (x :: xs)), rfl⟩
    | succ k =>
      simp only [subsetsOfSize, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨zs, hz, he⟩
      · obtain ⟨hs, hl⟩ := ih ys (k + 1) h
        exact ⟨List.Sublist.cons x hs, hl⟩
      · subst ys
        obtain ⟨hs, hl⟩ := ih zs k hz
        exact ⟨List.Sublist.cons_cons x hs, by simp [hl]⟩

/-!
**C1.3. Completeness.** Every sublist appears among the selections
of its own length. Induct on the sublist relation. Its constructors
respectively select nothing, skip a head and retain a head.
Together with C1.2 this characterizes membership in the enumerator.
-/
theorem subsets_complete {α : Type} {ys xs : List α} (h : ys.Sublist xs) :
    ys ∈ subsetsOfSize xs ys.length := by
  induction h with
  | slnil => simp [subsetsOfSize]
  | @cons l₁ l₂ a h ih =>
    cases l₁ with
    | nil => simp [subsetsOfSize]
    | cons b bs =>
      simp only [List.length_cons, subsetsOfSize, List.mem_append]
      exact Or.inl ih
  | @cons_cons l₁ l₂ a h ih =>
    simp only [List.length_cons, subsetsOfSize, List.mem_append, List.mem_map]
    exact Or.inr ⟨l₁, ih, rfl⟩

/-!
## 2. All selections

If the size is unrestricted, each position offers two choices. The
enumerator below first lists selections that omit the head, then lists
the same selections with the head added. For three distinct items this
produces eight selections.
-/
def powerset {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => powerset xs ++ (powerset xs).map (x :: ·)

/-!
**C2.1. Number of selections.** The empty input has one selection.
Each additional position doubles the length of the enumeration.
Induction gives two to the power of the input length.
-/
theorem powerset_count {α : Type} (xs : List α) :
    (powerset xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [powerset, List.length_append, List.length_map, List.length_cons,
      Nat.pow_succ, ih]
    omega

/-!
**C2.2. Validity.** Every enumerated selection is a sublist.
The two branches use the skip and retain constructors.
-/
theorem powerset_sound {α : Type} (xs ys : List α) (h : ys ∈ powerset xs) :
    ys.Sublist xs := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := by simpa [powerset] using h
    subst ys
    exact List.Sublist.slnil
  | cons x xs ih =>
    simp only [powerset, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨zs, hz, he⟩
    · exact List.Sublist.cons x (ih ys h)
    · subst ys
      exact List.Sublist.cons_cons x (ih zs hz)

/-!
**C2.3. Boundary case.** Choosing more positions than exist gives
zero outcomes. Induct on n and use the same recurrence in both
terms for positive k.
-/
theorem binom_outside (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [binom]
      rw [ih (k + 1) (by omega), ih k (by omega)]

/-!
## 3. Product counting

A menu with a choice of one item from each of two lists produces one
ordered pair for each pair of positions. For lists of lengths three
and two, the enumeration has six entries. The order of the coordinates
matters even when both lists have the same element type.
-/
def pairs {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x, y)) ++ pairs xs ys

/-!
**C3.1. Product rule.** Each element of the first list contributes
a block whose length is the length of the second list. Induction
adds one block at a time.
-/
theorem pairs_count {α β : Type} (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_cons, ih,
      Nat.succ_mul]
    omega

/-!
**C3.2. Product membership.** A pair occurs exactly when each
coordinate occurs in its corresponding list. The forward direction
examines the block containing the pair. For the reverse direction,
find the block for the first coordinate and its entry for the second.
-/
theorem pairs_membership {α β : Type} (xs : List α) (ys : List β) (a : α) (b : β) :
    (a, b) ∈ pairs xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    simp only [pairs, List.mem_append, List.mem_map, List.mem_cons, ih]
    constructor
    · intro h
      rcases h with ⟨y, hy, he⟩ | ⟨ha, hb⟩
      · cases he
        exact ⟨Or.inl rfl, hy⟩
      · exact ⟨Or.inr ha, hb⟩
    · intro h
      rcases h with ⟨ha | ha, hb⟩
      · subst x
        exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr ⟨ha, hb⟩

/-!
## 4. Inclusion and exclusion

Suppose each item can satisfy two tests. Adding the two counts counts
an item passing both tests twice. The number passing at least one test
plus the number passing both therefore equals the original sum.
This additive form avoids subtraction on natural numbers.
-/
def countIf {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countIf p xs

/-!
**C4.1. Two tests.** For each item there are four possible pairs of
Boolean results. In each case its contribution to the two sides agrees.
Induct over the list and combine the equality for the head with the
induction hypothesis for the tail.

Exercise. If the two tests cannot both succeed on any item, explain
why the count of their union equals the sum of their counts. The
intersection count is zero, so C4.1 gives the result.
-/
theorem inclusion_exclusion {α : Type} (p q : α → Bool) (xs : List α) :
    countIf (fun x => p x || q x) xs + countIf (fun x => p x && q x) xs =
      countIf p xs + countIf q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp only [countIf, hp, hq, Bool.false_or, Bool.true_or,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-!
The checks below illustrate the formulas on small inputs. They also
provide regression tests for the executable enumerators.
-/
#guard binom 5 2 == 10
#guard (subsetsOfSize [0, 1, 2, 3] 2).length == 6
#guard (powerset [0, 1, 2]).length == 8

end MathBooks.CombinatoricsEdition
