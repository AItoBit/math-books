import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C26.SharedEvidence

/-!
# Shared evidence and deflation

This supplement addresses the finite models in Exercises 48.4
and 49.2. The first model repeats one observation in every
group. The second enumerates the four independent sign pairs
for the identity operator on a plane. The calculations use
exact rational arithmetic.
-/

/-!
## A median of repeated observations

For an odd number of observations the middle position is
indexed by h when the positions start at zero. When every
entry is the same, sorting has no effect on the middle value.
The constant list is already sorted.
-/
def sharedMedian {α : Type*} (h : ℕ) (c : α) : α :=
  (List.replicate (2*h+1) c)[h]'(by simp; omega)

theorem sharedMedian_eq {α : Type*} (h : ℕ) (c : α) :
    sharedMedian h c = c := by
  simp [sharedMedian]

theorem sharedMedian_event {α Ω : Type*} (h : ℕ)
    (response : Ω → α) (bad : α → Prop) (ω : Ω) :
    bad (sharedMedian h (response ω)) ↔ bad (response ω) := by
  rw [sharedMedian_eq]

theorem sharedMedian_count {α Ω : Type*} [Fintype Ω]
    (h : ℕ) (response : Ω → α) (bad : α → Prop) [DecidablePred bad] :
    (Finset.univ.filter (fun ω => bad (sharedMedian h (response ω)))).card =
    (Finset.univ.filter (fun ω => bad (response ω))).card := by
  simp only [sharedMedian_eq]

def rareResponse (i : Fin 8) : ℕ := if i = 0 then 1 else 0

theorem rare_count (h : ℕ) :
    (Finset.univ.filter (fun i : Fin 8 =>
      sharedMedian h (rareResponse i) = 1)).card = 1 := by
  simp only [sharedMedian_eq]
  decide

theorem rare_probability (h : ℕ) :
    ((Finset.univ.filter (fun i : Fin 8 =>
      sharedMedian h (rareResponse i) = 1)).card : ℚ) / 8 = 1/8 := by
  rw [rare_count]
  norm_num

/-!
## A sign probe before and after deflation

The full identity quadratic form has value two on each sign
pair. Deflating the line spanned by (1,1) contributes one
exactly. The complementary quadratic form contributes half
the squared difference between the two signs.
-/
def sign (i : Fin 2) : ℚ := if i = 0 then 1 else -1

def full (i j : Fin 2) : ℚ := sign i ^ 2 + sign j ^ 2

def deflated (i j : Fin 2) : ℚ := 1 + (sign i - sign j)^2 / 2

def average (f : Fin 2 → Fin 2 → ℚ) : ℚ :=
  (f 0 0 + f 0 1 + f 1 0 + f 1 1) / 4

def variance (f : Fin 2 → Fin 2 → ℚ) : ℚ :=
  average (fun i j => (f i j - average f)^2)

theorem sign_square (i : Fin 2) : sign i ^ 2 = 1 := by
  fin_cases i <;> norm_num [sign]

theorem full_constant (i j : Fin 2) : full i j = 2 := by
  unfold full
  rw [sign_square, sign_square]
  norm_num

theorem deflated_table :
    deflated 0 0 = 1 ∧ deflated 0 1 = 3 ∧
    deflated 1 0 = 3 ∧ deflated 1 1 = 1 := by
  norm_num [deflated, sign]

theorem full_mean : average full = 2 := by
  norm_num [average, full_constant]

theorem deflated_mean : average deflated = 2 := by
  norm_num [average, deflated, sign]

theorem full_variance : variance full = 0 := by
  norm_num [variance, full_mean, average, full_constant]

theorem deflated_variance : variance deflated = 1 := by
  norm_num [variance, deflated_mean, average, deflated, sign]

theorem mean_add (f g : Fin 2 → Fin 2 → ℚ) :
    average (fun i j => f i j + g i j) = average f + average g := by
  unfold average
  ring

theorem centered_mean (f : Fin 2 → Fin 2 → ℚ) :
    average (fun i j => f i j - average f) = 0 := by
  unfold average
  ring

theorem deflated_is_unbiased : average deflated = average full := by
  rw [deflated_mean, full_mean]

theorem deflation_increases_variance : variance full < variance deflated := by
  rw [full_variance, deflated_variance]
  norm_num

end C26.SharedEvidence
