import Mathlib.Algebra.Lie.Basic

/-!
# Lie algebras and brackets

A selective study edition for Duc-Tam Nguyen, *Math 3.0*, A9,
*Lie Algebras*, version 0.1.93 (2026). Source and adaptation are
licensed CC BY-NC-SA 4.0. The prose and exercises are newly written.
-/
namespace AItoBit.LieStudy2026

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-!
## 1. Bilinearity of the bracket

A Lie bracket is additive in each argument. Its interaction with
scalars allows a bracket of linear combinations to be expanded into
brackets of the individual vectors. The bracket need not be associative.
-/
theorem expandLeft (x y : L) (m : M) :
    ⁅x+y,m⁆ = ⁅x,m⁆+⁅y,m⁆ := add_lie x y m

theorem expandRight (x : L) (m n : M) :
    ⁅x,m+n⁆ = ⁅x,m⁆+⁅x,n⁆ := lie_add x m n

theorem scaleLeft (a : R) (x : L) (m : M) :
    ⁅a • x,m⁆ = a • ⁅x,m⁆ := smul_lie a x m

theorem scaleRight (a : R) (x : L) (m : M) :
    ⁅x,a • m⁆ = a • ⁅x,m⁆ := lie_smul a x m

theorem expandCombination (a b : R) (x y : L) (m : M) :
    ⁅a • x + b • y,m⁆ = a • ⁅x,m⁆ + b • ⁅y,m⁆ := by
  rw [add_lie, smul_lie, smul_lie]

/-! Exercise. If x and y annihilate m, so does every linear combination. -/
theorem exerciseAnnihilator (a b : R) (x y : L) (m : M)
    (hx : ⁅x,m⁆ = 0) (hy : ⁅y,m⁆ = 0) :
    ⁅a • x + b • y,m⁆ = 0 := by
  rw [expandCombination, hx, hy]
  simp

/-!
## 2. Commutators of actions

The Lie module identity identifies the action of a bracket with the
difference between two ordered actions. This explains why commuting
operators act trivially through their bracket.
-/
theorem actionBracket (x y : L) (m : M) :
    ⁅⁅x,y⁆,m⁆ = ⁅x,⁅y,m⁆⁆ - ⁅y,⁅x,m⁆⁆ := lie_lie x y m

theorem commutingActions (x y : L) (m : M)
    (h : ⁅x,⁅y,m⁆⁆ = ⁅y,⁅x,m⁆⁆) : ⁅⁅x,y⁆,m⁆ = 0 := by
  rw [actionBracket, h, sub_self]

theorem bracketActsTrivially (x y : L) (m : M)
    (h : ⁅⁅x,y⁆,m⁆ = 0) : ⁅x,⁅y,m⁆⁆ = ⁅y,⁅x,m⁆⁆ := by
  rw [actionBracket, sub_eq_zero] at h
  exact h

/-! Exercise. A vector killed by two actions is killed by their bracket. -/
theorem exerciseBracketAnnihilates (x y : L) (m : M)
    (hx : ⁅x,m⁆ = 0) (hy : ⁅y,m⁆ = 0) : ⁅⁅x,y⁆,m⁆ = 0 := by
  rw [actionBracket, hx, hy]
  simp

/-!
## 3. The algebra acting on itself

The bracket of a vector with itself vanishes. Applying the same law
to a sum yields skew symmetry even when two is not invertible.
-/
theorem diagonalZero (x : L) : ⁅x,x⁆ = 0 := lie_self x

theorem reverseBracket (x y : L) : -⁅y,x⁆ = ⁅x,y⁆ := lie_skew x y

theorem jacobi (x y z : L) :
    ⁅x,⁅y,z⁆⁆ + ⁅y,⁅z,x⁆⁆ + ⁅z,⁅x,y⁆⁆ = 0 := lie_jacobi x y z

theorem selfActionCommutes (x y : L) :
    ⁅x,⁅y,x⁆⁆ = ⁅y,⁅x,x⁆⁆ + ⁅⁅x,y⁆,x⁆ := by
  rw [leibniz_lie, add_comm]

end AItoBit.LieStudy2026
