import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace P14

/-!
# Mixing Times

Research study draft · 2026

A Markov chain evolves a distribution by repeatedly applying a
transition rule. Mixing asks how quickly the resulting distribution
approaches stationarity. This draft develops finite counting and
integer-weighted transition kernels. General convergence rates,
spectral bounds and coupling constructions remain open.

The Lean 4.36.0 listings use Std. Integer weights represent
probability numerators with a common positive denominator.
-/

/-!
# 1. Finite sums

A finite distribution can be presented as a list of states and
nonnegative weights. We count each listed state occurrence.
For a probability interpretation, use a duplicate-free state list
and divide weights by their positive total.

Exercise 1. The weights 2, 0 and 3 have total 5.
-/
def sumBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumBy f xs

theorem exercise_sum : sumBy id [2, 0, 3] = 5 := by decide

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

/-!
# 2. Linearity of finite sums

Summing pointwise sums is equivalent to adding the separate totals.
This identity expresses conservation of mass when several flows
are combined.

Exercise 2. The pointwise sum of `[1,2]` and `[3,4]` has total 10.
-/
theorem sum_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumBy (fun x => f x + g x) xs = sumBy f xs + sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumBy, ih]
    omega

theorem exercise_add : sumBy (fun x => x + x) [1, 2] = 6 := by decide

/-!
# 3. Factoring weights

A common multiplier can be taken outside a finite sum. We will
use this to track the denominator of a transition step.

Exercise 3. Multiplying weights 2 and 3 by 4 gives total 20.
-/
theorem sum_mul_left {α : Type} (k : Nat) (f : α → Nat) (xs : List α) :
    sumBy (fun x => k * f x) xs = k * sumBy f xs := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp only [sumBy, ih, Nat.mul_add]

theorem sum_mul_right {α : Type} (k : Nat) (f : α → Nat) (xs : List α) :
    sumBy (fun x => f x * k) xs = sumBy f xs * k := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp only [sumBy, ih, Nat.add_mul]

theorem exercise_factor : sumBy (fun x => 4 * x) [2, 3] = 20 := by decide

/-!
# 4. Exchanging states

A table of flows has one entry for each ordered pair of states.
Summing by origin or by destination gives the same total.
This is the finite counting identity behind mass conservation.

Exercise 4. The table with rows `[1,2]` and `[3,4]` has total 10.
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
# 5. Transition kernels

A kernel assigns a nonnegative integer weight to each ordered
pair of states. If every row has sum d > 0, dividing each entry
by d gives transition probabilities. A step sends the mass at
each origin to destinations in proportion to these weights.

Exercise 5. In a two-state swap each state sends all its mass
to the other state.
-/
def push {α β : Type} (states : List α) (mu : α → Nat)
    (kernel : α → β → Nat) (b : β) : Nat :=
  sumBy (fun a => mu a * kernel a b) states

def swapKernel (a b : Bool) : Nat := if a == b then 0 else 1

theorem exercise_swap_kernel : push [false, true] (fun b => if b then 3 else 2)
    swapKernel false = 3 := by decide

/-!
# 6. Conservation of mass

When every row has sum d, the pushed weights sum to d times
the input mass. The common denominator also multiplies by d.
The proof exchanges the order of summation and factors out
the weight at each origin.

Exercise 6. A row sum of two sends total weight five to ten.
-/
theorem mass_push {α β : Type} (xs : List α) (ys : List β)
    (mu : α → Nat) (kernel : α → β → Nat) (d : Nat)
    (rows : ∀ a ∈ xs, sumBy (kernel a) ys = d) :
    sumBy (push xs mu kernel) ys = sumBy mu xs * d := by
  unfold push
  rw [← sum_swap (fun a b => mu a * kernel a b) xs ys]
  have h : sumBy (fun a => sumBy (fun b => mu a * kernel a b) ys) xs =
      sumBy (fun a => mu a * d) xs := by
    apply sum_congr
    intro a ha
    rw [sum_mul_left, rows a ha]
  rw [h, sum_mul_right]

theorem exercise_mass :
    sumBy (push [false, true] (fun b => if b then 3 else 2) swapKernel)
      [false, true] = 5 := by decide

/-!
# 7. Iterating the kernel

Repeated steps multiply the denominator by d each time. The
state weights remain integers. The definition below uses a
fixed list of states and a fixed kernel.

Exercise 7. Three steps of a deterministic swap preserve total
weight five.
-/
def evolve {α : Type} (states : List α) (kernel : α → α → Nat)
    (mu : α → Nat) : Nat → α → Nat
  | 0 => mu
  | n + 1 => push states (evolve states kernel mu n) kernel

theorem mass_evolve {α : Type} (xs : List α) (mu : α → Nat)
    (kernel : α → α → Nat) (d n : Nat)
    (rows : ∀ a ∈ xs, sumBy (kernel a) xs = d) :
    sumBy (evolve xs kernel mu n) xs = sumBy mu xs * d ^ n := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    change sumBy (push xs (evolve xs kernel mu n) kernel) xs = _
    rw [mass_push xs xs _ _ d rows, ih, Nat.pow_succ, Nat.mul_assoc]

theorem exercise_evolve :
    sumBy (evolve [false, true] swapKernel (fun b => if b then 3 else 2) 3)
      [false, true] = 5 := by decide

/-!
# 8. Stationary uniform weights

If a kernel is symmetric and every row has sum d, a constant
weight function stays constant after normalization by d. We
prove the numerator identity for each listed state. Symmetry
turns the column sum into the corresponding row sum.

Exercise 8. Uniform weights are unchanged by a swap.
-/
theorem stationary_constant {α : Type} (xs : List α) (kernel : α → α → Nat)
    (d k : Nat) (sym : ∀ a ∈ xs, ∀ b ∈ xs, kernel a b = kernel b a)
    (rows : ∀ a ∈ xs, sumBy (kernel a) xs = d) (b : α) (hb : b ∈ xs) :
    push xs (fun _ => k) kernel b = k * d := by
  unfold push
  rw [sum_mul_left]
  have h : sumBy (fun a => kernel a b) xs = sumBy (kernel b) xs := by
    apply sum_congr
    intro a ha
    exact sym a ha b hb
  rw [h, rows b hb]

theorem exercise_stationary :
    push [false, true] (fun _ => 1) swapKernel true = 1 := by decide

/-!
# 9. Two-state chains

Consider a chain with self-loop weight a and switching weight b.
Both rows have sum a+b. A uniform distribution is stationary.
When a=b, one step sends every distribution to equal weights.

Exercise 9. With a=b=1, initial weights 3 and 1 become 4 and 4.
-/
def twoState (a b : Nat) (x y : Bool) : Nat := if x == y then a else b

theorem equal_rows (a b : Nat) (x : Bool) :
    sumBy (twoState a b x) [false, true] = a + b := by
  cases x <;> simp [sumBy, twoState, Nat.add_comm]

theorem equal_step (mu : Bool → Nat) (a : Nat) (y : Bool) :
    push [false, true] mu (twoState a a) y = (mu false + mu true) * a := by
  cases y <;> simp [push, sumBy, twoState, Nat.add_mul]

theorem exercise_equal :
    push [false, true] (fun b => if b then 1 else 3) (twoState 1 1) false = 4 := by decide

/-!
# 10. Measuring discrepancy

For integer weights, the absolute difference can be written as
the sum of two truncated differences. This avoids signed
arithmetic. A distribution on several states can be compared
by summing these coordinate differences.

Exercise 10. The discrepancy between 7 and 4 is 3.
-/
def gap (a b : Nat) : Nat := (a - b) + (b - a)

theorem gap_symm (a b : Nat) : gap a b = gap b a := by
  unfold gap
  omega

theorem gap_zero (a b : Nat) : gap a b = 0 ↔ a = b := by
  unfold gap
  omega

theorem gap_triangle (a b c : Nat) : gap a c ≤ gap a b + gap b c := by
  unfold gap
  omega

theorem exercise_gap : gap 7 4 = 3 := by decide

/-!
# 11. Total discrepancy

Summing coordinate gaps gives the integer analogue of the
L1 distance. The total is symmetric and obeys the triangle
inequality. Normalizing by the common mass and dividing by two
gives total variation for probability distributions.

Exercise 11. The vectors `[3,1]` and `[1,3]` have L1 gap 4.
-/
def distance {α : Type} (xs : List α) (p q : α → Nat) : Nat :=
  sumBy (fun x => gap (p x) (q x)) xs

theorem distance_symm {α : Type} (xs : List α) (p q : α → Nat) :
    distance xs p q = distance xs q p := by
  unfold distance
  apply sum_congr
  intro x hx
  exact gap_symm _ _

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

theorem distance_triangle {α : Type} (xs : List α) (p q r : α → Nat) :
    distance xs p r ≤ distance xs p q + distance xs q r := by
  unfold distance
  rw [← sum_add]
  apply sum_le
  intro x hx
  exact gap_triangle _ _ _

theorem exercise_distance :
    distance [false, true] (fun b => if b then 1 else 3)
      (fun b => if b then 3 else 1) = 4 := by decide

/-!
# 12. Exact mixing in one step

A kernel whose rows are identical sends every input to a
multiple of that row. Thus normalized output is independent
of the initial distribution when the initial masses agree.
This is a particularly strong form of mixing.

Exercise 12. If each row is `[1,1]`, weights 2 and 3 give
output `[5,5]`.
-/
theorem identical_rows {α β : Type} (xs : List α) (mu : α → Nat)
    (kernel : α → β → Nat) (row : β → Nat)
    (h : ∀ a ∈ xs, ∀ b, kernel a b = row b) (b : β) :
    push xs mu kernel b = sumBy mu xs * row b := by
  unfold push
  rw [← sum_mul_right]
  apply sum_congr
  intro a ha
  rw [h a ha b]

theorem exercise_identical :
    push [false, true] (fun b => if b then 3 else 2) (fun _ _ => 1) false = 5 := by
  decide

/-!
# 13. Scope of the model

The mass and distance identities support finite calculations.
A general mixing-time theorem also needs a definition of
stationarity, a distance threshold and a proof that the chain
converges. Irreducibility and aperiodicity cannot be omitted
from the usual finite-state convergence statement.

Exercise 13. Equal initial masses produce equal outputs for a
kernel with identical rows.
-/
theorem same_mass_same_output {α β : Type} (xs : List α) (p q : α → Nat)
    (kernel : α → β → Nat) (row : β → Nat)
    (h : ∀ a ∈ xs, ∀ b, kernel a b = row b)
    (hm : sumBy p xs = sumBy q xs) (b : β) :
    push xs p kernel b = push xs q kernel b := by
  rw [identical_rows xs p kernel row h, identical_rows xs q kernel row h, hm]

end P14
