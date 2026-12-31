import Std

namespace MathBooks.CodingTheoryEdition

/-!
# Coding Theory · An Undergraduate Lean 4 Edition

AItoBit Mathematics Series, December 2026. This original opening
edition develops binary distance and a repetition code with checked
proofs. It covers selected topics from the planned coding theory volume.

Topic reference: Duc-Tam Nguyen, *Math 3.0, Volume D5: Coding Theory*,
version 0.1.89 (2026), CC BY-NC-SA 4.0. The exposition, implementations
and proofs here are newly written. This edition is distributed under
CC BY-NC-SA 4.0. See https://creativecommons.org/licenses/by-nc-sa/4.0/ .
-/

/-!
## 1. Distance between binary words

For words of equal length, Hamming distance counts positions where the
bits differ. We extend the function to unequal lengths by counting every
unmatched trailing position as one. This extension compares aligned
positions. It does not allow insertions or shifts.

For example, the words 001 and 011 differ in one position. Comparing
001 with 11 also counts the unmatched last position after alignment
from the left.
-/

def distance : List Bool → List Bool → Nat
  | [], ys => ys.length
  | xs, [] => xs.length
  | a :: xs, b :: ys => (if a = b then 0 else 1) + distance xs ys

/-!
**T1.1. Identity.** A word agrees with itself at every position.
Induct on the word, using equality of the two head bits.
-/
theorem distance_self (xs : List Bool) : distance xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [distance, ih]

/-!
**T1.2. Symmetry.** Swapping the words leaves both the unmatched
length and each comparison unchanged.
-/
theorem distance_symm (xs ys : List Bool) : distance xs ys = distance ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [distance, ih ys]
      by_cases h : x = y
      · simp [h]
      · simp [h, Ne.symm h]

/-!
The following bounds handle the cases where one word is empty in
the triangle inequality. The distance is at most the sum of the
lengths. It also bounds the excess length of either word.
-/
theorem distance_le_lengths (xs ys : List Bool) :
    distance xs ys ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [distance]
  | cons x xs ih =>
    cases ys with
    | nil => simp [distance]
    | cons y ys =>
      have h := ih ys
      cases x <;> cases y <;> simp [distance] <;> omega

theorem length_le_length_add_distance (xs ys : List Bool) :
    xs.length ≤ ys.length + distance xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp [distance]
    | cons y ys =>
      have h := ih ys
      cases x <;> cases y <;> simp [distance] <;> omega

/-!
**T1.3. Triangle inequality.** At each aligned position a disagreement
between the first and third bit requires a disagreement in at least
one of the two intermediate comparisons. Induct on the words. When
one word is empty, the length bounds handle the remaining case.
-/
theorem distance_triangle (xs ys zs : List Bool) :
    distance xs zs ≤ distance xs ys + distance ys zs := by
  induction xs generalizing ys zs with
  | nil =>
    have h := length_le_length_add_distance zs ys
    have hs := distance_symm zs ys
    simp only [distance]
    omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h := distance_le_lengths (x :: xs) zs
      change distance (x :: xs) zs ≤ (x :: xs).length + zs.length
      exact h
    | cons y ys =>
      cases zs with
      | nil =>
        have h := length_le_length_add_distance (x :: xs) (y :: ys)
        change (x :: xs).length ≤ distance (x :: xs) (y :: ys) + (y :: ys).length
        omega
      | cons z zs =>
        have h := ih ys zs
        cases x <;> cases y <;> cases z <;> simp [distance] <;> omega

/-!
**T1.4. Zero distance.** A distance of zero forces both words to
be empty or forces equal heads and zero distance between the tails.
The reverse implication follows from self-distance.
-/
theorem distance_zero (xs ys : List Bool) : distance xs ys = 0 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [distance]
  | cons x xs ih =>
    cases ys with
    | nil => simp [distance]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simp [distance, ih ys]
      · simp [distance, h]

/-!
## 2. A repetition code

Encode a bit by sending it three times. If at most one received bit
has changed, at least two bits still agree with the message. The
decoder returns the majority bit.

The two codewords differ in all three positions. A received word
within distance one of either codeword cannot be within distance one
of the other, by the triangle inequality.
-/
def repetition (b : Bool) : List Bool := [b, b, b]

def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-!
**T2.1. Code distance.** The two possible messages produce words at
distance three. Direct evaluation establishes the result.
-/
theorem repetition_distance : distance (repetition false) (repetition true) = 3 := by
  decide

/-!
**T2.2. Correct decoding.** For each message and each received triple,
check the four possibilities for the received bits. Under the distance
hypothesis, at most one differs from the message, so the majority
returns it. The finite case split checks all sixteen combinations.
-/
theorem repetition_correct (b x y z : Bool)
    (h : distance (repetition b) [x, y, z] ≤ 1) :
    majority x y z = b := by
  cases b <;> cases x <;> cases y <;> cases z <;>
    simp_all [distance, repetition, majority]

/-!
## 3. Unique decoding

A general code can be viewed as a set of allowed words. If distinct
codewords are at distance at least three, a received word cannot lie
within distance one of two distinct codewords. The next result gives
the contradiction for any three words satisfying the stated bounds.

**T3.1. Disjoint radius-one neighborhoods.** The triangle inequality
bounds the distance between the codewords by two. This contradicts
the assumed separation of at least three.

Exercise. Show why a separation of two is insufficient. The words
00 and 11 both lie at distance one from 01. The checks below evaluate
these distances.
-/
theorem unique_decoding (sent received other : List Bool)
    (near₁ : distance sent received ≤ 1)
    (near₂ : distance other received ≤ 1)
    (separated : 3 ≤ distance sent other) : False := by
  have h := distance_triangle sent received other
  have hs := distance_symm received other
  omega

#guard distance [false, false] [false, true] == 1
#guard distance [true, true] [false, true] == 1

end MathBooks.CodingTheoryEdition
