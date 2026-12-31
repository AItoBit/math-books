import Std

namespace MathBooks.ConvexOptimization

/-!
# Optimization · Convexity and optimality certificates

Undergraduate, year three. December 2026 study edition for Lean 4.36.0.
This companion extends the existing linear optimization material with
selected arguments about convexity and constrained minimization.
-/

/-!
## 1. Convexity of the square

On the rational line the convexity inequality for the square compares
the square of a weighted average to the weighted average of the squares.
The weights are t and 1 − t with 0 ≤ t ≤ 1.

**C4.1.1. The convexity gap.** Expand the square of the weighted
average. The difference factors as t(1 − t)(x − y)². All factors are
nonnegative, which proves the convexity inequality.
-/
theorem square_gap (t x y : Rat) :
    t * (x * x) + (1 - t) * (y * y) -
        (t * x + (1 - t) * y) * (t * x + (1 - t) * y) =
      t * (1 - t) * ((x - y) * (x - y)) := by
  grind

theorem square_convex (t x y : Rat) (lower : 0 ≤ t) (upper : t ≤ 1) :
    (t * x + (1 - t) * y) * (t * x + (1 - t) * y) ≤
      t * (x * x) + (1 - t) * (y * y) := by
  have complement : 0 ≤ 1 - t := by grind
  have square : 0 ≤ (x - y) * (x - y) := by
    rcases (show 0 ≤ x - y ∨ x - y ≤ 0 by grind) with h | h
    · exact Rat.mul_nonneg h h
    · have flipped : 0 ≤ -(x - y) := by grind
      have positive := Rat.mul_nonneg flipped flipped
      have equal : (-(x - y)) * (-(x - y)) = (x - y) * (x - y) := by grind
      rwa [equal] at positive
  have nonnegative := Rat.mul_nonneg (Rat.mul_nonneg lower complement) square
  have identity := square_gap t x y
  grind

/-!
**Exercise C4.1.E1.** Find the gap at t = 0. Solution. The weighted
point is y and the weighted sum is y². Equivalently, set t to zero
in the factored identity.
-/
theorem square_gap_endpoint (x y : Rat) :
    0 * (x * x) + (1 - 0) * (y * y) -
        (0 * x + (1 - 0) * y) * (0 * x + (1 - 0) * y) = 0 := by
  grind

/-!
## 2. A certificate for a constrained minimum

Consider minimizing f(x) subject to g(x) ≤ 0. A nonnegative multiplier
λ gives L(x) = f(x) + λg(x). If x is feasible, L(x) ≤ f(x).
Suppose x₀ is feasible, minimizes L over the full domain and satisfies
λg(x₀) = 0. Then f(x₀) = L(x₀) ≤ L(x) ≤ f(x) for each feasible x.
This statement packages the sufficiency argument without needing
differentiability or a theorem guaranteeing the existence of λ.
-/
theorem minimum_from_multiplier {X : Type} (f g : X → Rat) (candidate : X)
    (multiplier : Rat) (nonnegative : 0 ≤ multiplier)
    (minimum : ∀ x, f candidate + multiplier * g candidate ≤ f x + multiplier * g x)
    (complementary : multiplier * g candidate = 0) (x : X) (feasible : g x ≤ 0) :
    f candidate ≤ f x := by
  have product := Rat.mul_le_mul_of_nonneg_left feasible nonnegative
  have comparison := minimum x
  grind

/-!
**Exercise C4.2.E1.** Minimize x subject to x ≥ 2 using g(x) = 2 − x.
Solution. Choose λ = 1. The augmented objective is constantly 2,
and at x₀ = 2 the multiplier term vanishes. The certificate bound
then gives 2 ≤ x for each feasible x.
-/
theorem affine_constraint_example (x : Rat) (h : 2 - x ≤ 0) : 2 ≤ x := by
  exact minimum_from_multiplier id (fun y => 2 - y) 2 1 (by grind)
    (fun y => by dsimp [id]; grind) (by grind) x h

end MathBooks.ConvexOptimization
