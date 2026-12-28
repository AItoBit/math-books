import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace A25

/-!
# Hyperbolic and Cubulated Groups

Imagine walking along a railway whose stations are numbered by integers. The shortest route between two stations uses all the stations between them, in order. If three stations are chosen, the middle one cancels the need for a triangular detour. Now take two such lines and allow horizontal and vertical movement. A shortest route has many possible turns. This change, visible in a square grid, already separates two fundamental phenomena.

# 1. Thin triangles and a square

In an integer grid the distance between two vertices is the sum of the absolute changes in their two coordinates. A vertex belongs to the metric interval between x and z if the sum of its distance from x and its distance to z equals the distance from x to z. On the line we use the usual interval predicate, permitting either order of endpoints.

Say that three chosen sides form a zero-thin triangle if every vertex on any one side lies on one of the other two. The line has this behavior. The grid allows choices of sides that do not. We will treat vertex sets, with no claim here about points inside a geometric edge.
-/

def Between (x z p : Int) : Prop := (x ≤ p ∧ p ≤ z) ∨ (z ≤ p ∧ p ≤ x)

/-!
**Theorem 1.1 · Thinness on the line.** For any three integers x, y and z, every point of the interval from x to z lies in the interval from x to y or the interval from y to z.

**Proof.** First suppose x is at most the given point and the point is at most z. If the point is at most y, use the interval from x to y. Otherwise y lies below it and the interval from y to z works. In the reverse orientation the point lies between z and x. If y lies below it, use the interval from y to x, which is the same set as the one from x to y. Otherwise it lies between z and y. Since the three endpoints were arbitrary, the result works for every choice of a side.
-/

theorem lineThin (x y z p : Int) (h : Between x z p) :
    Between x y p ∨ Between y z p := by
  unfold Between at *
  omega

/-!
## The grid with unit squares

Take vertices with natural coordinates for the computations in this lesson. The distance in a coordinate is the sum of the two truncated differences in opposite directions. One of the two differences vanishes, so this is the absolute difference. A shortest path here is a list of adjacent vertices whose length in edges equals the distance between its endpoints. The witness below uses the metric interval condition and explicit unit length steps.
-/

abbrev Point := Nat × Nat

def dist (a b : Point) : Nat := a.1-b.1 + (b.1-a.1) + (a.2-b.2) + (b.2-a.2)

def OnInterval (a b p : Point) : Prop := dist a p + dist p b = dist a b

/-!
**Exercise 1.2 · Choose the far corner.** Put x at the origin, y one step above it and z one step to the right of y. Show that the two-step path from x to z through the remaining corner is shortest. Check that this corner is outside the metric intervals of the two other sides.

**Solution.** Let p be the corner immediately to the right of x. It is one step from x and one step from z, whose distance from each other is two. Therefore its route realizes the distance. The side from x to y has length one, whereas going through p to y requires one plus two steps. The side from y to z also has length one, whereas going through p requires two plus one. The corner is absent from both other sides. This example distinguishes a zero-thin line from the square even before we quantify how far a point can be from the other sides.
-/

theorem farCorner :
    let x : Point := (0,0)
    let y : Point := (0,1)
    let z : Point := (1,1)
    let p : Point := (1,0)
    dist x p = 1 ∧ dist p z = 1 ∧ dist x z = 2 ∧
      OnInterval x z p ∧ ¬ OnInterval x y p ∧ ¬ OnInterval y z p := by
  change 1 = 1 ∧ 1 = 1 ∧ 2 = 2 ∧ 2 = 2 ∧ ¬ 3 = 1 ∧ ¬ 3 = 1
  decide

end A25
