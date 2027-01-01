import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

noncomputable section
namespace C26.Normalization

/-!
# Isotropy and normalization bias

Exercise 53.2 uses a random axis and a balanced independent sign.
Use eight equally likely tickets, with two signs for each of four
axis tickets. One axis ticket selects the first axis and three
select the second. The second length r satisfies r² = 4/3.
The unnormalized second moments are those of the identity.
-/

def sign (j : Fin 2) : ℝ := if j = 0 then 1 else -1

def probe (r : ℝ) (i : Fin 4) (j : Fin 2) : ℝ × ℝ :=
  if i = 0 then (2*sign j, 0) else (0, r*sign j)

def mean (f : Fin 4 → Fin 2 → ℝ) : ℝ :=
  (f 0 0 + f 0 1 + f 1 0 + f 1 1 +
   f 2 0 + f 2 1 + f 3 0 + f 3 1) / 8

theorem first_mean (r : ℝ) : mean (fun i j => (probe r i j).1) = 0 := by
  norm_num [mean, probe, sign]

theorem second_mean (r : ℝ) : mean (fun i j => (probe r i j).2) = 0 := by
  norm_num [mean, probe, sign] <;> ring

theorem first_second_moment (r : ℝ) :
    mean (fun i j => (probe r i j).1 ^ 2) = 1 := by
  norm_num [mean, probe, sign]

theorem second_second_moment (r : ℝ) (hr : r^2 = 4/3) :
    mean (fun i j => (probe r i j).2 ^ 2) = 1 := by
  norm_num [mean, probe, sign] <;> nlinarith [hr]

theorem mixed_moment (r : ℝ) :
    mean (fun i j => (probe r i j).1 * (probe r i j).2) = 0 := by
  norm_num [mean, probe, sign]

/-!
## Normalized projector measurement

The Rayleigh quotient of the first-coordinate projector is the
first squared coordinate divided by the squared length. It is
one on the first axis and zero on the second axis. Its expected
value is one quarter, although the normalized trace is one half.
-/

def rayleigh (v : ℝ × ℝ) : ℝ := v.1^2 / (v.1^2 + v.2^2)

theorem normalized_value (r : ℝ) (i : Fin 4) (j : Fin 2) :
    rayleigh (probe r i j) = if i = 0 then 1 else 0 := by
  by_cases hi : i = 0
  · subst i
    fin_cases j <;> norm_num [rayleigh, probe, sign]
  · simp [rayleigh, probe, hi]

theorem normalized_mean (r : ℝ) :
    mean (fun i j => rayleigh (probe r i j)) = 1/4 := by
  simp only [mean, normalized_value]
  norm_num

theorem normalization_bias (r : ℝ) (hr : r^2 = 4/3) :
    mean (fun i j => (probe r i j).1^2) = 1 ∧
    mean (fun i j => (probe r i j).2^2) = 1 ∧
    mean (fun i j => (probe r i j).1 * (probe r i j).2) = 0 ∧
    mean (fun i j => rayleigh (probe r i j)) ≠ (1/2 : ℝ) := by
  refine ⟨first_second_moment r, second_second_moment r hr,
    mixed_moment r, ?_⟩
  rw [normalized_mean]
  norm_num

end C26.Normalization
