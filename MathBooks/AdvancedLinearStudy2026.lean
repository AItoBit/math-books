import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Advanced linear algebra through Jordan chains

A selective study edition for Duc-Tam Nguyen, *Math 3.0*, A2,
*Advanced Linear Algebra*, version 0.1.93 (2026). Source and adaptation are
licensed CC BY-NC-SA 4.0. The prose and exercises are newly written.
The repository's *From Vector Spaces to Tensors* develops related topics.
-/
namespace AItoBit.AdvancedLinearStudy2026

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-!
## 1. Removing the eigenvalue

A Jordan chain begins with an eigenvector and continues with vectors
that are carried to themselves times the eigenvalue plus the previous
vector. Subtracting the scalar operator turns the chain into a sequence
of downward steps.
-/
theorem shiftedEigenvector (T : Module.End K V) (a : K) (v : V)
    (h : T v = a • v) : (T - a • 1 : Module.End K V) v = 0 := by
  change T v - a • v = 0
  rw [h, sub_self]

theorem shiftedChainStep (T : Module.End K V) (a : K) (u v : V)
    (h : T v = a • v + u) : (T - a • 1 : Module.End K V) v = u := by
  change T v - a • v = u
  rw [h]
  abel

theorem chainStep (T : Module.End K V) (a : K) (v : ℕ → V)
    (h : ∀ n, T (v (n+1)) = a • v (n+1) + v n) (n : ℕ) :
    (T - a • 1 : Module.End K V) (v (n+1)) = v n :=
  shiftedChainStep T a _ _ (h n)

/-!
## 2. Iterating the shift

Each application of the shifted operator removes one position from
a chain. Induction turns this observation into a formula for powers
of the operator.
-/
theorem chainIteration (T : Module.End K V) (a : K) (v : ℕ → V)
    (h : ∀ n, T (v (n+1)) = a • v (n+1) + v n) (n : ℕ) :
    ((T - a • 1 : Module.End K V)^n) (v n) = v 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change ((T - a • 1 : Module.End K V)^n)
      ((T - a • 1 : Module.End K V) (v (n+1))) = v 0
    rw [chainStep T a v h n, ih]

theorem chainAnnihilation (T : Module.End K V) (a : K) (v : ℕ → V)
    (h : ∀ n, T (v (n+1)) = a • v (n+1) + v n)
    (h0 : T (v 0) = a • v 0) (n : ℕ) :
    ((T - a • 1 : Module.End K V)^(n+1)) (v n) = 0 := by
  rw [pow_succ']
  change (T - a • 1 : Module.End K V)
    (((T - a • 1 : Module.End K V)^n) (v n)) = 0
  rw [chainIteration T a v h n, shiftedEigenvector T a _ h0]

/-! Exercise. The second vector in a chain is killed by the square of
the shifted operator. Use the general annihilation formula at index one. -/
theorem exerciseLengthTwo (T : Module.End K V) (a : K) (v : ℕ → V)
    (h : ∀ n, T (v (n+1)) = a • v (n+1) + v n)
    (h0 : T (v 0) = a • v 0) :
    ((T - a • 1 : Module.End K V)^2) (v 1) = 0 :=
  chainAnnihilation T a v h h0 1

end AItoBit.AdvancedLinearStudy2026
