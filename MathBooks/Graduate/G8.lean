import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Riemannian Geometry

## Squared speed

At a point of a Riemannian manifold, the metric is a positive definite inner product on the tangent space. In a real inner product space, the squared length of v is ⟨v,v⟩. It is nonnegative and vanishes exactly for the zero vector.

### Argument

Symmetry and bilinearity give ⟨v+w,v+w⟩ = ⟨v,v⟩ + 2⟨v,w⟩ + ⟨w,w⟩. Scaling a vector by a multiplies squared length by a². These identities are the local algebra behind speed calculations.

### Worked exercise

If v and w are orthogonal unit vectors, find the squared length of 3v + 4w.

### Solution

The cross term vanishes. The squared length is 3² + 4² = 25, hence the length is 5.

## Scope and next work

The full development remains to be written and formalized. Topics include Connections, curvature, geodesic completeness and comparison theorems.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G8: Riemannian Geometry*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G8
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem squared_speed_nonneg (v : E) : 0 ≤ inner ℝ v v :=
  real_inner_self_nonneg

theorem squared_speed_zero (v : E) : inner ℝ v v = 0 ↔ v = 0 :=
  inner_self_eq_zero

theorem metric_symmetry (v w : E) : inner ℝ v w = inner ℝ w v :=
  real_inner_comm _ _

theorem squared_speed_scale (a : ℝ) (v : E) :
    inner ℝ (a • v) (a • v) = a^2 * inner ℝ v v := by
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem squared_speed_add (v w : E) :
    inner ℝ (v+w) (v+w) = inner ℝ v v + 2 * inner ℝ v w + inner ℝ w w := by
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm w v]
  ring

end MathBooks.Graduate.G8
