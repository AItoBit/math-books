import C26Lab.Coverage
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

set_option warningAsError true

namespace C26.UniformBlocks
open C26.Coverage

/-!
# Chapter 21 · Finite uniform blocks

A word sampled uniformly from all words of length n over a list
of distinct labels is a finite model of n independent draws.
Counting the words whose entries pass a label test gives the
probability of a block event. A history is represented by a
predicate on a separate prefix. The product construction below
counts histories and subsequent blocks independently.

These results concern finite words. The corresponding statements
for infinite sequences on general probability spaces and the
measurability of stopping times remain separate obligations.
-/

/-- The count of words whose letters all pass the test. -/
theorem block_count (xs : Alphabet) (n : Nat) (p : Nat → Bool) :
    ((words xs n).filter (fun w => w.all p)).length =
      (xs.filter p).length ^ n := by
  rw [restrict, count]

/-- The probability of a block under the uniform finite word law. -/
theorem block_mass (xs : Alphabet) (n : Nat) (p : Nat → Bool) :
    (((words xs n).filter (fun w => w.all p)).length : ℚ) /
        ((words xs n).length : ℚ) =
      (((xs.filter p).length : ℚ) / (xs.length : ℚ)) ^ n := by
  simp only [block_count, count, Nat.cast_pow, div_pow]

/-- The number of pairs in a finite Cartesian product of lists. -/
theorem product_count {α β : Type} (us : List α) (vs : List β) :
    (us.flatMap (fun u => vs.map (fun v => (u,v)))).length =
      us.length * vs.length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Enumerate pairs of a prefix and a subsequent block. -/
def windows (xs : Alphabet) (m n : Nat) : List (Alphabet × Alphabet) :=
  (words xs m).flatMap (fun u => (words xs n).map (fun v => (u,v)))

/-- The restricted window has the product count for the two events. -/
theorem history_block_count (xs : Alphabet) (m n : Nat)
    (q : Alphabet → Bool) (p : Nat → Bool) :
    (((words xs m).filter q).flatMap
      (fun u => ((words xs n).filter (fun v => v.all p)).map
        (fun v => (u,v)))).length =
      ((words xs m).filter q).length * (xs.filter p).length ^ n := by
  rw [product_count, block_count]

/-- Clearing the product denominators gives the factorization of masses. -/
theorem mass_factor (h u b r : ℚ) :
    (h*b)/(u*r) = (h/u)*(b/r) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The finite history and block counts yield the conditional product law. -/
theorem history_block_mass (xs : Alphabet) (m n : Nat)
    (q : Alphabet → Bool) (p : Nat → Bool) :
    ((((words xs m).filter q).flatMap
      (fun u => ((words xs n).filter (fun v => v.all p)).map
        (fun v => (u,v)))).length : ℚ) /
        ((windows xs m n).length : ℚ) =
      ((((words xs m).filter q).length : ℚ) / ((words xs m).length : ℚ)) *
        (((xs.filter p).length : ℚ) / (xs.length : ℚ)) ^ n := by
  rw [history_block_count]
  unfold windows
  rw [product_count]
  simp only [Nat.cast_mul]
  rw [mass_factor]
  simp only [count, Nat.cast_pow, div_pow]

end C26.UniformBlocks
