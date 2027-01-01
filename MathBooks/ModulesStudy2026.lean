import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# Modules, maps and presentations

A selective study edition for Duc-Tam Nguyen, *Math 3.0*, A6,
*Modules*, version 0.1.93 (2026). Source and adaptation are licensed
CC BY-NC-SA 4.0. The prose and exercises are newly written.
-/
namespace AItoBit.ModulesStudy2026

variable {R M N P : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-!
## 1. Linear combinations over a ring

A module permits the same calculations as a vector space, even when
nonzero scalars cannot be inverted. A linear map transports a linear
combination by applying the map to its vectors.
-/
theorem combination (f : M →ₗ[R] N) (a b : R) (x y : M) :
    f (a • x + b • y) = a • f x + b • f y := by
  rw [map_add, map_smul, map_smul]

theorem difference (f : M →ₗ[R] N) (x y : M) :
    f (x-y) = f x - f y := map_sub f x y

theorem affineCombination (f : M →ₗ[R] N) (a : R) (x y : M) :
    f (a • x + (1-a) • y) = a • f x + (1-a) • f y :=
  combination f a (1-a) x y

/-! Exercise. If a map kills x and y, every two-term combination of
these vectors is also killed. -/
theorem exerciseRelation (f : M →ₗ[R] N) (a b : R) {x y : M}
    (hx : f x = 0) (hy : f y = 0) : f (a • x + b • y) = 0 := by
  rw [combination, hx, hy]
  simp

/-!
## 2. Kernels and images

The kernel records relations that become zero. After composing with
another map, existing relations remain relations. The image of a
composite is contained in the image of the second map.
-/
theorem kernelComposite (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    LinearMap.ker f ≤ LinearMap.ker (g.comp f) := by
  intro x hx
  change f x = 0 at hx
  change g (f x) = 0
  rw [hx, map_zero]

theorem rangeComposite (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    LinearMap.range (g.comp f) ≤ LinearMap.range g := by
  rintro y ⟨x, rfl⟩
  exact ⟨f x, rfl⟩

theorem kernelEquality (f : M →ₗ[R] N) (x y : M) :
    f x = f y ↔ x-y ∈ LinearMap.ker f := by
  change f x = f y ↔ f (x-y) = 0
  rw [map_sub, sub_eq_zero]

theorem injectiveKernelTest (f : M →ₗ[R] N)
    (h : ∀ x, f x = 0 → x = 0) : Function.Injective f := by
  intro x y he
  apply sub_eq_zero.mp
  apply h
  rw [map_sub, he, sub_self]

/-! Exercise. A linear left inverse prevents loss of information. -/
theorem exerciseRetraction (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (h : ∀ x, g (f x) = x) : Function.Injective f := by
  intro x y he
  calc
    x = g (f x) := (h x).symm
    _ = g (f y) := congrArg g he
    _ = y := h y

/-!
## 3. Splitting a projection

An idempotent endomorphism is a projection in an algebraic sense.
Every vector decomposes into its projected part and a kernel part.
No inner product is needed for this decomposition.
-/
theorem projectionRemainder (p : M →ₗ[R] M)
    (hp : ∀ x, p (p x) = p x) (x : M) :
    p (x - p x) = 0 := by rw [map_sub, hp, sub_self]

theorem projectionDecomposition (p : M →ₗ[R] M) (x : M) :
    p x + (x - p x) = x := by abel

theorem projectionImageFixed (p : M →ₗ[R] M)
    (hp : ∀ x, p (p x) = p x) {y : M} (hy : y ∈ LinearMap.range p) :
    p y = y := by
  obtain ⟨x, rfl⟩ := hy
  exact hp x

theorem projectionUnique (p : M →ₗ[R] M)
    {a b c d : M} (ha : p a = a) (hc : p c = c)
    (hb : p b = 0) (hd : p d = 0) (h : a+b = c+d) :
    a = c ∧ b = d := by
  have hh := congrArg p h
  simp only [map_add, ha, hc, hb, hd, add_zero] at hh
  refine ⟨hh, ?_⟩
  rw [hh] at h
  exact add_left_cancel h

/-! Exercise. Applying a projection twice has no further effect on
its image. Recover the original vector from its two parts. -/
theorem exerciseSplit (p : M →ₗ[R] M) (x : M) :
    p x + (x - p x) = x := projectionDecomposition p x

end AItoBit.ModulesStudy2026
