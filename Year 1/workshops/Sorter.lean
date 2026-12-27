import MathBooks.Discrete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Workshop.Sorter

/-!
## Where do the flags come from?

A sorter marks an item as suspicious. Should we expect it to have the mark we seek?
For the model in Section 7.3, write p for the proportion of marked items. The sorter
flags a marked item with probability h and an unmarked item with probability s.
All three numbers lie between zero and one.

First predict what happens if a second batch contains a larger proportion of
marked items, while h and s stay fixed. Which hypotheses ensure a strict increase?
-/

def cell (p h s : ℚ) (marked flagged : Bool) : ℚ :=
  if marked then p * (if flagged then h else 1 - h)
  else (1 - p) * (if flagged then s else 1 - s)

def flags (p h s : ℚ) : ℚ := cell p h s true true + cell p h s false true

/-!
### The four cells form a probability table

Each row splits its mass between two complementary outcomes. Every factor is
nonnegative, so all four cells are nonnegative. The first row sums to p and
the second to 1 − p. Their sum is one. This construction still works when
one of the rows has zero mass.
-/

theorem table (p h s : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hh : 0 ≤ h)
    (hh' : h ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∀ a b, 0 ≤ cell p h s a b) ∧
    cell p h s true true + cell p h s true false = p ∧
    cell p h s false true + cell p h s false false = 1 - p ∧
    flags p h s + cell p h s true false + cell p h s false false = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> simp only [cell, Bool.false_eq_true, if_true, if_false]
    all_goals exact mul_nonneg (by linarith) (by linarith)
  all_goals simp [flags, cell] <;> ring

/-!
### Read the flagged column

Assume at least some items are flagged. The part of the flagged column in the
marked row is ph. Divide this by the whole column and obtain the textbook
formula. Multiplying back by the column mass recovers the joint probability.
The positive column assumption is essential to interpret the division.
-/

theorem conditionOnFlag (p h s : ℚ) (pos : 0 < flags p h s) :
    cell p h s true true / flags p h s = MathBooks.Discrete.S7_3.posterior p h s ∧
    MathBooks.Discrete.S7_3.posterior p h s * flags p h s = cell p h s true true := by
  refine ⟨rfl, ?_⟩
  change cell p h s true true / flags p h s * flags p h s = _
  exact div_mul_cancel₀ _ pos.ne'

/-!
### A change in the population

Let p < q. Suppose both columns have positive mass and h and s are positive.
Cross-multiplication preserves the inequality. The difference between the
cross products is hs(q − p), which is strictly positive. If s is zero,
every flag is genuine whenever flags occur. This explains the strict
hypothesis on s.
-/

theorem moreMarks (p q h s : ℚ) (hpq : p < q) (hh : 0 < h) (hs : 0 < s)
    (hp : 0 < flags p h s) (hq : 0 < flags q h s) :
    MathBooks.Discrete.S7_3.posterior p h s < MathBooks.Discrete.S7_3.posterior q h s := by
  change p * h / flags p h s < q * h / flags q h s
  apply (div_lt_div_iff₀ hp hq).2
  have pos := mul_pos (mul_pos hh hs) (sub_pos.mpr hpq)
  simp [flags, cell]
  linarith

/-!
### Check the example

In a batch of 2,000 items, 20 are marked. Of these, 18 are flagged. The
remaining 1,980 supply another 99 flags. Consequently the flagged fraction
is 117/2,000 and the genuine share is 18/117, or 2/13.
-/

theorem batch :
    cell (1/100) (9/10) (1/20) true true = 18/2000 ∧
    cell (1/100) (9/10) (1/20) false true = 99/2000 ∧
    flags (1/100) (9/10) (1/20) = 117/2000 ∧
    MathBooks.Discrete.S7_3.posterior (1/100) (9/10) (1/20) = 2/13 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, MathBooks.Discrete.S7_3.sorter⟩

end Workshop.Sorter
