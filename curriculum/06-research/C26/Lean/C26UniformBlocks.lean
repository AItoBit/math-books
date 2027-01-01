import C26Lab.Coverage
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range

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

/-!
# First hits of the number of distinct labels

The set seen after n draws is the image of the first n indices.
A first hit of level j reaches at least j labels and every earlier
prefix has fewer than j. Each new draw adds at most one label.
Consequently the first hit has exactly j labels.
-/

def seen {α : Type} [DecidableEq α] (f : Nat → α) (n : Nat) : Finset α :=
  (Finset.range n).image f

theorem seen_mono {α : Type} [DecidableEq α] (f : Nat → α) {m n : Nat}
    (h : m ≤ n) : seen f m ⊆ seen f n := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨i, Finset.range_mono h hi, rfl⟩

theorem seen_step {α : Type} [DecidableEq α] (f : Nat → α) (n : Nat) :
    seen f (n+1) = insert (f n) (seen f n) := by
  simp [seen, Finset.range_add_one]

theorem seen_agree {α : Type} [DecidableEq α] (f g : Nat → α) (n : Nat)
    (h : ∀ i < n, f i = g i) : seen f n = seen g n := by
  ext a
  simp only [seen, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, e⟩
    exact ⟨i, hi, (h i hi).symm.trans e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨i, hi, (h i hi).trans e⟩

def FirstHit {α : Type} [DecidableEq α] (f : Nat → α) (j n : Nat) : Prop :=
  j ≤ (seen f n).card ∧ ∀ m < n, (seen f m).card < j

theorem hit_unique {α : Type} [DecidableEq α] (f : Nat → α) (j n m : Nat)
    (hn : FirstHit f j n) (hm : FirstHit f j m) : n = m := by
  have hn' := hn.1
  have hm' := hm.1
  rcases lt_trichotomy n m with h | h | h
  · have := hm.2 n h
    omega
  · exact h
  · have := hn.2 m h
    omega

theorem hit_card {α : Type} [DecidableEq α] (f : Nat → α) (j n : Nat)
    (h : FirstHit f j n) : (seen f n).card = j := by
  cases n with
  | zero =>
    have h0 := h.1
    simp [seen] at h0 ⊢
    omega
  | succ n =>
    have hp := h.2 n (Nat.lt_succ_self n)
    have hs : (seen f (n+1)).card ≤ (seen f n).card + 1 := by
      rw [seen_step]
      exact Finset.card_insert_le _ _
    have hl := h.1
    change j ≤ (seen f (n+1)).card at hl
    change (seen f (n+1)).card = j
    omega

theorem hit_exists {α : Type} [DecidableEq α] (f : Nat → α) (j : Nat)
    (h : ∃ n, j ≤ (seen f n).card) : ∃ n, FirstHit f j n := by
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro m hm
  exact Nat.lt_of_not_ge (Nat.find_min h hm)

end C26.UniformBlocks
