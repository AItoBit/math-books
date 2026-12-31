import Std

namespace MathBooks.OlympiadCombinatoricsEdition

/-!
# Olympiad Combinatorics · An Undergraduate Lean 4 Edition

AItoBit Mathematics Series, December 2026. This original opening edition
presents two counting techniques and their formal proofs. It is a study
draft for the planned undergraduate volume.

Topic reference: Duc-Tam Nguyen, *Math 3.0, Volume D11: Olympiad
Combinatorics*, version 0.1.89 (2026), CC BY-NC-SA 4.0. The exposition,
implementations and proofs are newly written. This edition is distributed
under CC BY-NC-SA 4.0. See https://creativecommons.org/licenses/by-nc-sa/4.0/ .
-/

/-!
## 1. Adding odd numbers

Place a square of side n inside a square of side n + 1, sharing a
corner. The new border contains two strips of length n and one corner
cell. Its size is 2n + 1. Adding successive borders therefore builds
a square from the first n odd numbers.

The induction below expresses the border argument as an equality
between natural numbers.
-/

def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

/-!
**O1.1. Sum of odd numbers.** The empty sum is zero. If the sum of
the first n odd numbers is n squared, adding the next odd number gives
n squared plus 2n plus 1, which equals the square of n + 1.
-/
theorem oddSum_square (n : Nat) : oddSum n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [oddSum, ih, Nat.succ_mul, Nat.mul_succ]
    omega

/-!
## 2. Coloring invariants

Color the cells of a chessboard alternately. Give one color weight
+1 and the other weight -1. Every domino covering adjacent cells
has weight zero. Any collection of such dominoes has total weight
zero, because the weights add.

A board with two cells of the same color removed from an initially
balanced board has nonzero weight. This obstruction rules out a
domino covering. The formal model records the colors of the cells.
Geometry is used only to justify that adjacent cells have opposite colors.
-/
def balance : List Bool → Int
  | [] => 0
  | b :: bs => (if b then 1 else -1) + balance bs

/-!
**O2.1. Additivity.** Concatenating two lists adds their balances.
Induct on the first list, collecting the head contribution.
-/
theorem balance_append (xs ys : List Bool) :
    balance (xs ++ ys) = balance xs + balance ys := by
  induction xs with
  | nil => simp [balance]
  | cons x xs ih => simp only [List.cons_append, balance, ih]; omega

def cover : List (Bool × Bool) → List Bool
  | [] => []
  | (a, b) :: ds => a :: b :: cover ds

/-!
**O2.2. Domino balance.** A pair of different colors contributes zero.
Induct over the list of dominoes. Each pair leaves the balance of
the remaining list unchanged.
-/
theorem cover_balanced (ds : List (Bool × Bool))
    (valid : ∀ d ∈ ds, d.1 ≠ d.2) : balance (cover ds) = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨a, b⟩ := d
    have hab := valid (a, b) (by simp)
    have ht : ∀ d ∈ ds, d.1 ≠ d.2 := by
      intro d hd
      exact valid d (by simp [hd])
    have hi := ih ht
    cases a <;> cases b <;> simp_all [cover, balance]

/-!
**O2.3. Two holes of the same color.** Suppose a board was balanced
before two equal-colored cells were removed. If the remainder had a
domino covering, its balance would be zero by O2.2. Adding back the
two equal colors would then give either +2 or -2, contradicting
the original balance.

Exercise. Why does this argument give no obstruction when the two
removed cells have opposite colors? Their weights cancel. The
remaining balance can still be zero, so a different argument would
be needed to decide whether a covering exists.
-/
theorem same_color_holes (b : Bool) (remaining : List Bool)
    (original : balance (b :: b :: remaining) = 0) :
    ¬ ∃ ds, (∀ d ∈ ds, d.1 ≠ d.2) ∧ cover ds = remaining := by
  intro ⟨ds, hv, he⟩
  have h := cover_balanced ds hv
  rw [he] at h
  cases b <;> simp [balance] at original <;> omega

/-!
## 3. The alternating grid

Assign a cell in row r and column c the parity of r + c. Moving
one step horizontally or vertically changes the parity. Moving two
steps along either direction preserves it. This supplies the coloring
used in the domino argument.
-/
def parity (n : Nat) : Bool := n % 2 == 0

/-!
**O3.1. Adjacent positions.** If n is even, n + 1 is odd. If n
is odd, n + 1 is even. Split on the remainder of n modulo two.
-/
theorem adjacent_opposite (n : Nat) : parity n ≠ parity (n + 1) := by
  unfold parity
  by_cases h : n % 2 = 0
  · have hn : (n + 1) % 2 = 1 := by omega
    simp [h, hn]
  · have hn : (n + 1) % 2 = 0 := by omega
    simp [h, hn]

/-!
**O3.2. Two steps.** Adding two leaves the remainder unchanged.
The Boolean parity test consequently has the same value.
-/
theorem parity_step_two (n : Nat) : parity (n + 2) = parity n := by
  unfold parity
  have : (n + 2) % 2 = n % 2 := by omega
  rw [this]

end MathBooks.OlympiadCombinatoricsEdition
