import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Lie Groups

## Commutators in associative rings

For elements x and y of an associative ring, define `[x,y]` = xy − yx. The order of multiplication matters. In a matrix algebra this bracket captures the failure of two infinitesimal transformations to commute.

### Argument

The bracket is alternating and additive in each argument. Expanding products proves `[x,yz]` = `[x,y]`z + y`[x,z]`. Expanding the three nested brackets in the Jacobi identity cancels each ordered triple with its negative.

### Worked exercise

Compute the commutator of two elements in a commutative ring.

### Solution

Since xy = yx, the difference is zero. In a noncommutative ring the same conclusion need not hold.

## Scope and next work

The full development remains to be written and formalized. Topics include Exponential maps, Haar measure, representations, compact classification and lattices.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G12: Lie Groups*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G12
variable {R : Type*} [Ring R]

def comm (x y : R) : R := x*y - y*x

theorem comm_self (x : R) : comm x x = 0 := by
  simp [comm]

theorem comm_swap (x y : R) : comm x y = - comm y x := by
  unfold comm
  noncomm_ring

theorem comm_add_left (x y z : R) : comm (x+y) z = comm x z + comm y z := by
  unfold comm
  noncomm_ring

theorem comm_add_right (x y z : R) : comm x (y+z) = comm x y + comm x z := by
  unfold comm
  noncomm_ring

theorem comm_leibniz (x y z : R) :
    comm x (y*z) = comm x y * z + y * comm x z := by
  unfold comm
  noncomm_ring

theorem comm_jacobi (x y z : R) :
    comm x (comm y z) + comm y (comm z x) + comm z (comm x y) = 0 := by
  unfold comm
  noncomm_ring

end MathBooks.Graduate.G12
