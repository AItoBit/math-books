import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false

/-!
# Algebraic Topology

## Boundaries and cancellation

Assign a value to each vertex in an abelian group. An oriented edge from i to j receives the difference between the labels at j and i. Reversing the edge negates its value. This elementary model motivates cochains.

### Argument

Around an oriented triangle, the edge differences add with alternating signs. Every vertex label occurs once with each sign, so the result is zero. This is a local instance of the principle that a coboundary applied twice vanishes.

### Worked exercise

Give the edge values for labels 2, 5 and 9 on vertices 0, 1 and 2. Check the triangle identity.

### Solution

The values on 01, 12 and 02 are 3, 4 and 7. Their alternating sum 4 − 7 + 3 is zero.

## Scope and next work

The full development remains to be written and formalized. Topics include Homotopy, fundamental groups, homology, duality and fixed point theorems.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G5: Algebraic Topology*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G5
variable {V A : Type*} [AddCommGroup A]

def edgeBoundary (label : V → A) (i j : V) : A := label j - label i

def triangleBoundary (edge : V → V → A) (i j k : V) : A :=
  edge j k - edge i k + edge i j

theorem boundary_squared (label : V → A) (i j k : V) :
    triangleBoundary (edgeBoundary label) i j k = 0 := by
  unfold triangleBoundary edgeBoundary
  abel

theorem reversed_edge (label : V → A) (i j : V) :
    edgeBoundary label j i = - edgeBoundary label i j := by
  unfold edgeBoundary
  abel

theorem subdivide_edge (label : V → A) (i j k : V) :
    edgeBoundary label i j + edgeBoundary label j k = edgeBoundary label i k := by
  unfold edgeBoundary
  abel

theorem constant_labels (a : A) (i j : V) :
    edgeBoundary (fun _ : V => a) i j = 0 := by
  simp [edgeBoundary]

end MathBooks.Graduate.G5
