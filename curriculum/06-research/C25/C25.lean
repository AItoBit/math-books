import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C25

/-!
# Finite Element Exterior Calculus

Research study draft · 2026

A discrete differential sends values on oriented simplices to values
on simplices one dimension higher. Cancellation on the boundary of
a boundary makes its square zero. This draft develops the algebra
on a triangle and tetrahedron over integer coefficients. Norms,
commuting projections and convergence of finite elements remain
for a full treatment.
-/

/-!
# 1. Oriented edges

A zero-cochain assigns a value to each vertex. Its differential
on an oriented edge is the value at the head minus that at the tail.

Exercise 1. A constant function has zero difference.
-/
def diff (a b : Int) : Int := b - a
theorem diff_self (a : Int) : diff a a = 0 := by simp [diff]
theorem diff_reverse (a b : Int) : diff b a = -(diff a b) := by
  simp [diff] <;> omega
theorem exercise_constant (a : Int) : diff a a = 0 := diff_self a

/-!
# 2. A triangle

Orient the edges from the smaller to the larger vertex label.
The boundary of the triangle consists of edges 01 and 12 with
positive signs and edge 02 with a negative sign.

Exercise 2. The signed sum of the three differences is zero.
-/
def boundary (e01 e12 e02 : Int) : Int := e01 + e12 - e02
theorem d_squared_triangle (a b c : Int) :
    boundary (diff a b) (diff b c) (diff a c) = 0 := by
  simp [boundary, diff]
  omega
theorem exercise_triangle (a b c : Int) :
    diff a b + diff b c = diff a c := by
  simp [diff] <;> omega

/-!
# 3. Closed edge data

An edge assignment is closed on a triangle when its signed
boundary sum vanishes. Every difference assignment is closed.

Exercise 3. Values obtained from vertices satisfy the closure condition.
-/
def Closed (a b c : Int) : Prop := boundary a b c = 0
theorem exact_closed (a b c : Int) : Closed (diff a b) (diff b c) (diff a c) :=
  d_squared_triangle a b c

theorem closed_equation (a b c : Int) (h : Closed a b c) : a + b = c := by
  unfold Closed boundary at h
  omega
theorem exercise_closed : Closed 2 3 5 := by unfold Closed boundary; decide

/-!
# 4. Recovering a potential

On one triangle, closed edge data comes from vertex values.
Choose zero at vertex zero. The other two values are read
from the edges that start there.

Exercise 4. Recover the remaining edge from its two neighbors.
-/
theorem triangle_potential (e01 e12 e02 : Int) (h : Closed e01 e12 e02) :
    diff 0 e01 = e01 ∧ diff e01 e02 = e12 ∧ diff 0 e02 = e02 := by
  have q := closed_equation _ _ _ h
  simp [diff] <;> omega
theorem exercise_potential :
    diff 0 2 = 2 ∧ diff 2 5 = 3 ∧ diff 0 5 = 5 := by decide

/-!
# 5. Gauge freedom

Adding the same constant to every vertex value leaves all edge
differences unchanged. Conversely, two potentials on an edge
with equal differences differ by a common shift.

Exercise 5. Shift both endpoints by an arbitrary integer.
-/
theorem diff_shift (a b k : Int) : diff (a+k) (b+k) = diff a b := by
  simp [diff] <;> omega
theorem diff_equal_shift (a b c d : Int) (h : diff a b = diff c d) :
    b - d = a - c := by
  unfold diff at h
  omega
theorem exercise_shift (a b k : Int) : diff (a+k) (b+k) = diff a b :=
  diff_shift _ _ _

/-!
# 6. Linearity

The differential is additive. On integer coefficients this is
the first part of the linear cochain structure.

Exercise 6. Differentiate a sum of two vertex assignments.
-/
theorem diff_add (a b c d : Int) : diff (a+c) (b+d) = diff a b + diff c d := by
  simp [diff] <;> omega
theorem boundary_add (a b c d e f : Int) :
    boundary (a+d) (b+e) (c+f) = boundary a b c + boundary d e f := by
  simp [boundary] <;> omega
theorem exercise_add (a b c d : Int) :
    diff (a+c) (b+d) = diff a b + diff c d := diff_add _ _ _ _

/-!
# 7. A tetrahedron

The oriented faces of a tetrahedron are 123, 023, 013 and 012
with alternating signs. Each edge occurs twice in the resulting
boundary expression with opposite signs.

Exercise 7. The sum of face differentials vanishes.
-/
def tetraBoundary (f123 f023 f013 f012 : Int) : Int :=
  f123 - f023 + f013 - f012

theorem d_squared_tetra (e01 e02 e03 e12 e13 e23 : Int) :
    tetraBoundary (boundary e12 e23 e13) (boundary e02 e23 e03)
      (boundary e01 e13 e03) (boundary e01 e12 e02) = 0 := by
  simp [tetraBoundary, boundary] <;> omega
theorem exercise_tetra (a b c d e f : Int) :
    tetraBoundary (boundary d f e) (boundary b f c)
      (boundary a e c) (boundary a d b) = 0 :=
  d_squared_tetra _ _ _ _ _ _

/-!
# 8. Closed face data

An assignment to the four faces is closed when its signed
tetrahedral sum vanishes. The differential of edge data is closed.

Exercise 8. Apply the tetrahedral closure statement to arbitrary edges.
-/
def FaceClosed (a b c d : Int) : Prop := tetraBoundary a b c d = 0
theorem edge_exact_closed (a b c d e f : Int) :
    FaceClosed (boundary d f e) (boundary b f c)
      (boundary a e c) (boundary a d b) :=
  d_squared_tetra _ _ _ _ _ _
theorem exercise_face : FaceClosed 0 0 0 0 := by
  unfold FaceClosed tetraBoundary
  decide

/-!
# 9. Integration over a boundary

A cochain evaluates on an oriented simplex. The signed sum of
its evaluations on boundary faces equals its differential
evaluated on the simplex. This is the finite algebraic form
of Stokes' identity.

Exercise 9. Reverse the orientation of a triangle.
-/
theorem boundary_reverse (a b c : Int) :
    boundary (-a) (-b) (-c) = -(boundary a b c) := by
  simp [boundary] <;> omega
theorem exercise_orientation (a b c : Int) :
    boundary (-a) (-b) (-c) = -(boundary a b c) :=
  boundary_reverse _ _ _

/-!
# 10. Quotients by exact data

Adding an exact assignment to closed data preserves closure.
This permits the definition of cohomology classes after specifying
the equivalence relation generated by exact assignments.

Exercise 10. Add a vertex differential to a closed edge assignment.
-/
theorem closed_add_exact (a b c x y z : Int) (h : Closed a b c) :
    Closed (a + diff x y) (b + diff y z) (c + diff x z) := by
  unfold Closed at *
  rw [boundary_add]
  have e := d_squared_triangle x y z
  rw [h, e] <;> decide
theorem exercise_add_exact (a b c x y z : Int) (h : Closed a b c) :
    Closed (a + diff x y) (b + diff y z) (c + diff x z) :=
  closed_add_exact _ _ _ _ _ _ h

/-!
# 11. Edge reconstruction on a tetrahedron

Closed face data on a tetrahedron can be reconstructed from edge
data by setting all edges from vertex zero to zero. The remaining
face follows from the closure equation.

Exercise 11. Reconstruct the face opposite vertex zero.
-/
theorem reconstruct_face (a b c d : Int) (h : FaceClosed a b c d) :
    a = b - c + d := by
  unfold FaceClosed tetraBoundary at h
  omega
theorem exercise_face_reconstruction (a b c d : Int) (h : FaceClosed a b c d) :
    a + c = b + d := by
  have q := reconstruct_face a b c d h
  omega

/-!
# 12. Scope

Finite cochains give algebraic models for differential forms.
A full finite element treatment also needs geometric realizations,
Hilbert space norms, approximation estimates and stability.

Exercise 12. Verify closure of a triangle after a constant shift.
-/
theorem exercise_shift_closed (a b c k : Int) (h : Closed (diff a b) (diff b c) (diff a c)) :
    Closed (diff (a+k) (b+k)) (diff (b+k) (c+k)) (diff (a+k) (c+k)) := by
  rw [diff_shift, diff_shift, diff_shift]
  exact h

end C25
