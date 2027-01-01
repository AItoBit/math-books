import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

noncomputable section
open scoped BigOperators
namespace X11

/-!
# Combinatorial Hodge Theory

A study edition on graph energies, 2026

A finite directed graph gives a difference operator from
vertex functions to edge functions. The squared differences
define an energy. This edition proves elementary positivity
and the characterization of zero energy. A full Hodge
decomposition requires further linear algebra.
-/

variable {V E : Type*}

/-!
# 1. Edge differences

Choose a head and a tail for each edge. The difference
records the change of a vertex function along the edge.

Exercise 1. Verify the effect of constants and scaling.
-/
def difference (head tail : E → V) (f : V → ℝ) (e : E) : ℝ :=
  f (head e) - f (tail e)

theorem difference_constant (head tail : E → V) (c : ℝ) (e : E) :
    difference head tail (fun _ => c) e = 0 := by
  simp [difference]

theorem difference_add (head tail : E → V) (f g : V → ℝ) (e : E) :
    difference head tail (fun v => f v + g v) e =
      difference head tail f e + difference head tail g e := by
  unfold difference
  ring

theorem difference_scale (head tail : E → V) (c : ℝ) (f : V → ℝ) (e : E) :
    difference head tail (fun v => c * f v) e =
      c * difference head tail f e := by
  unfold difference
  ring

/-!
# 2. Energy

The energy sums the square of each edge difference.
Every term is nonnegative, so a zero total forces each
edge difference to vanish.

Exercise 2. Establish the zero-energy criterion.
-/
variable [Fintype E]

def energy (head tail : E → V) (f : V → ℝ) : ℝ :=
  ∑ e, (difference head tail f e)^2

theorem energy_nonnegative (head tail : E → V) (f : V → ℝ) :
    0 ≤ energy head tail f := by
  exact Finset.sum_nonneg (fun e _ => sq_nonneg _)

theorem edge_le_energy (head tail : E → V) (f : V → ℝ) (e : E) :
    (difference head tail f e)^2 ≤ energy head tail f := by
  classical
  exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
    sq_nonneg (difference head tail f j)) (Finset.mem_univ e)

theorem energy_zero_iff (head tail : E → V) (f : V → ℝ) :
    energy head tail f = 0 ↔ ∀ e, f (head e) = f (tail e) := by
  constructor
  · intro h e
    have he := edge_le_energy head tail f e
    rw [h] at he
    have hz : (difference head tail f e)^2 = 0 :=
      le_antisymm he (sq_nonneg _)
    have hd := sq_eq_zero_iff.mp hz
    exact sub_eq_zero.mp hd
  · intro h
    unfold energy
    have hd : ∀ e, difference head tail f e = 0 := by
      intro e
      exact sub_eq_zero.mpr (h e)
    simp [hd]

/-!
# 3. Scaling and orientation

Reversing every edge changes the sign of each difference.
The square removes this sign. Scaling the function by c
scales its energy by c squared.

Exercise 3. Prove both identities.
-/
theorem energy_reverse (head tail : E → V) (f : V → ℝ) :
    energy tail head f = energy head tail f := by
  unfold energy difference
  apply Finset.sum_congr rfl
  intro e he
  ring

theorem energy_scale (head tail : E → V) (c : ℝ) (f : V → ℝ) :
    energy head tail (fun v => c * f v) = c^2 * energy head tail f := by
  unfold energy
  simp only [difference_scale, mul_pow, Finset.mul_sum]

/-!
# 4. Scope

Zero energy means the function agrees at the endpoints
of each edge. On a connected graph this implies constancy.
The decomposition of general edge functions into exact,
coexact and harmonic components requires additional structure.
-/

end X11
