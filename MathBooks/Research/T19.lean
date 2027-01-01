import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace T19

/-!
# The Circle Method

Research study draft · 2026

The circle method counts representations by using Fourier analysis
on the circle. This draft develops the finite coefficient-counting
side of the method. Fourier inversion, major and minor arcs, and
asymptotic estimates remain to be developed.

The Lean 4.36.0 code uses Std. Lists represent multisets of
occurrences, so repeated values count separately.
-/

/-!
# 1. Finite sums

An additive representation of n by two lists is an ordered pair
whose entries sum to n. Counting such pairs is a finite sum of
Boolean indicators.

Exercise 1. The entries 1, 2 and 3 have sum 6.
-/
def sumBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumBy f xs

theorem exercise_sum : sumBy id [1, 2, 3] = 6 := by decide

theorem sum_congr {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : sumBy f xs = sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, f y = g y := by
      intro y hy
      exact h y (by simp [hy])
    simp [sumBy, hx, ih ht]

theorem sum_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumBy (fun x => f x + g x) xs = sumBy f xs + sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumBy, ih]
    omega

/-!
# 2. Exchanging sums

A finite rectangular sum can be evaluated in either order. The
identity will let us exchange the two terms in a representation.

Exercise 2. The table with entries x+y for x in `[0,1]` and y in
`[1,2]` has total 8.
-/
theorem sum_zero {α : Type} (xs : List α) : sumBy (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumBy, ih]

theorem sum_swap {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    sumBy (fun x => sumBy (f x) ys) xs =
      sumBy (fun y => sumBy (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    change 0 = sumBy (fun _ => 0) ys
    exact (sum_zero ys).symm
  | cons x xs ih =>
    change sumBy (f x) ys + sumBy (fun a => sumBy (f a) ys) xs = _
    rw [ih]
    change _ = sumBy (fun y => f x y + sumBy (fun a => f a y) xs) ys
    rw [sum_add]

theorem exercise_swap :
    sumBy (fun x => sumBy (fun y => x + y) [1, 2]) [0, 1] = 8 := by decide

/-!
# 3. Representation counts

The indicator is one when a+b=n and zero otherwise. The
representation count sums it over the two input lists. Order
matters, and repeated entries contribute with multiplicity.

Exercise 3. The lists `[0,1,2]` and `[1,2]` give two ordered
representations of 2.
-/
def indicator (a b n : Nat) : Nat := if a + b == n then 1 else 0

def reps (xs ys : List Nat) (n : Nat) : Nat :=
  sumBy (fun a => sumBy (fun b => indicator a b n) ys) xs

theorem exercise_reps : reps [0, 1, 2] [1, 2] 2 = 2 := by decide

theorem indicator_comm (a b n : Nat) : indicator a b n = indicator b a n := by
  simp [indicator, Nat.add_comm]

/-!
# 4. Symmetry of representation

Switching the two lists preserves the count because addition is
commutative. The proof exchanges the order of summation and then
compares each indicator.

Exercise 4. Swapping the lists in Exercise 3 leaves the count two.
-/
theorem reps_comm (xs ys : List Nat) (n : Nat) : reps xs ys n = reps ys xs n := by
  unfold reps
  rw [sum_swap (fun a b => indicator a b n) xs ys]
  apply sum_congr
  intro b hb
  apply sum_congr
  intro a ha
  exact indicator_comm a b n

theorem exercise_reps_comm : reps [1, 2] [0, 1, 2] 2 = 2 := by
  rw [reps_comm]
  decide

/-!
# 5. Splitting a family

If the first list is concatenated from two lists, the total count
is the sum of the two counts. This expresses additivity over a
partition of the input occurrences.

Exercise 5. Summing a list concatenation adds the two totals.
-/
theorem sum_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumBy f (xs ++ ys) = sumBy f xs + sumBy f ys := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp [sumBy, ih, Nat.add_assoc]

theorem reps_append (xs ys zs : List Nat) (n : Nat) :
    reps (xs ++ ys) zs n = reps xs zs n + reps ys zs n := by
  unfold reps
  exact sum_append _ _ _

theorem exercise_append : reps ([0] ++ [1, 2]) [1, 2] 2 = 2 := by decide

/-!
# 6. Excluding impossible pairs

A pair whose sum is too small cannot contribute to the target.
This elementary observation can reduce a finite search. Natural
numbers are used throughout.

Exercise 6. No pair drawn from `[0,1]` twice sums to three.
-/
theorem indicator_zero (a b n : Nat) (h : a + b ≠ n) : indicator a b n = 0 := by
  simp [indicator, h]

theorem indicator_one (a b n : Nat) (h : a + b = n) : indicator a b n = 1 := by
  simp [indicator, h]

theorem exercise_impossible : reps [0, 1] [0, 1] 3 = 0 := by decide

/-!
# 7. Uniform contributions

For a fixed a, the inner sum counts the choices of b that
complete the representation. If all b contribute the same
amount, the total is a multiple of the list length.

Exercise 7. Three unit contributions total three.
-/
theorem sum_constant {α : Type} (k : Nat) (xs : List α) :
    sumBy (fun _ => k) xs = xs.length * k := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih =>
    simp only [sumBy, List.length_cons, Nat.succ_mul, ih]
    omega

theorem sum_uniform {α : Type} (f : α → Nat) (xs : List α) (k : Nat)
    (h : ∀ x ∈ xs, f x = k) : sumBy f xs = xs.length * k :=
  (sum_congr f (fun _ => k) xs h).trans (sum_constant k xs)

theorem exercise_uniform : sumBy (fun _ => 1) [0, 1, 2] = 3 := by decide

/-!
# 8. Weighted representations

Weights allow each occurrence to contribute a natural-number
multiplicity. The weighted count multiplies the two weights
for each valid pair. Unit weights recover the unweighted count.

Exercise 8. Weights two and three on a valid pair contribute six.
-/
def weighted (xs ys : List Nat) (f g : Nat → Nat) (n : Nat) : Nat :=
  sumBy (fun a => sumBy (fun b => f a * g b * indicator a b n) ys) xs

theorem weighted_unit (xs ys : List Nat) (n : Nat) :
    weighted xs ys (fun _ => 1) (fun _ => 1) n = reps xs ys n := by
  unfold weighted reps
  simp only [Nat.one_mul]

theorem exercise_weight : weighted [1] [2] (fun _ => 2) (fun _ => 3) 3 = 6 := by decide

/-!
# 9. Bounding coefficients

Each indicator is at most one. Thus the representation count
is at most the number of ordered pairs. A stronger analytic
estimate requires information about the input sets.

Exercise 9. A pair of lists of lengths two and three yields at
most six representations of any fixed target.
-/
theorem sum_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumBy f xs ≤ sumBy g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, f y ≤ g y := by
      intro y hy
      exact h y (by simp [hy])
    have hi := ih ht
    simp only [sumBy]
    omega

theorem indicator_bound (a b n : Nat) : indicator a b n ≤ 1 := by
  unfold indicator
  split <;> omega

theorem reps_bound (xs ys : List Nat) (n : Nat) :
    reps xs ys n ≤ xs.length * ys.length := by
  unfold reps
  have h : ∀ a ∈ xs, sumBy (fun b => indicator a b n) ys ≤ ys.length := by
    intro a ha
    have ht := sum_le (fun b => indicator a b n) (fun _ => 1) ys
      (fun b hb => indicator_bound a b n)
    simpa [sum_constant] using ht
  have ht := sum_le (fun a => sumBy (fun b => indicator a b n) ys)
    (fun _ => ys.length) xs h
  simpa [sum_constant] using ht

theorem exercise_bound (n : Nat) : reps [0, 1] [0, 1, 2] n ≤ 6 :=
  reps_bound _ _ _

/-!
# 10. A witness gives a positive count

A specific valid pair contributes one to the total. The
following list lemma makes this reasoning explicit. Its
hypothesis counts occurrences, so it remains valid with repeats.

Exercise 10. A listed positive summand makes the sum positive.
-/
theorem sum_member_le {α : Type} (f : α → Nat) (xs : List α)
    (x : α) (hx : x ∈ xs) : f x ≤ sumBy f xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he | ht
    · subst y
      simp only [sumBy]
      omega
    · have hh := ih ht
      simp only [sumBy]
      omega

theorem reps_positive (xs ys : List Nat) (a b n : Nat)
    (ha : a ∈ xs) (hb : b ∈ ys) (hn : a + b = n) : 0 < reps xs ys n := by
  have h₁ := sum_member_le (fun b => indicator a b n) ys b hb
  rw [indicator_one a b n hn] at h₁
  have h₂ := sum_member_le (fun a => sumBy (fun b => indicator a b n) ys) xs a ha
  unfold reps
  omega

theorem exercise_positive : 0 < reps [1, 3] [2, 4] 5 := by decide

/-!
# 11. Adding an error allowance

An approximation to a coefficient needs an explicit error
bound. If two contributions have respective upper bounds, their
sum has the sum of those upper bounds. This simple inequality
is used when controlling a remainder.

Exercise 11. Bounds two and three combine to five.
-/
theorem combine_bounds (a b c d : Nat) (h : a ≤ c) (g : b ≤ d) :
    a + b ≤ c + d := Nat.add_le_add h g

theorem exercise_combine (a b : Nat) (h : a ≤ 2) (g : b ≤ 3) :
    a + b ≤ 5 := combine_bounds a b 2 3 h g

/-!
# 12. Scope

Finite coefficient counts are the combinatorial starting point
for a generating-function argument. The analytic circle method
also needs the integral that extracts a coefficient and estimates
for the major and minor arcs. Those results are not established
by the finite identities in this draft.

Exercise 12. A witness with target sum five gives a positive count.
-/
theorem exercise_witness : 0 < reps [2] [3] 5 :=
  reps_positive [2] [3] 2 3 5 (by decide) (by decide) (by decide)

end T19
