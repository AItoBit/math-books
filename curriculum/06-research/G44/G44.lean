import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G44

/-!
# Minimal Surfaces and Scalar Curvature

Research study draft · 2026

A triangulated closed surface has three edge incidences per
face and two face incidences per edge. Euler characteristic
then determines the total angle defect in an equilateral
combinatorial model. Smooth scalar curvature and variational
minimal surface theory require further development.
-/

/-!
# 1. Combinatorial counts

A triangulation is summarized by its numbers of vertices,
edges and faces. We use integer arithmetic so that Euler
characteristic can be negative.

Exercise 1. Compute the Euler characteristic of a tetrahedron.
-/
structure Counts where
  vertices : Int
  edges : Int
  faces : Int
def chi (t : Counts) : Int := t.vertices - t.edges + t.faces
def tetra : Counts := ⟨4,6,4⟩
theorem exercise_tetra : chi tetra = 2 := by decide

/-!
# 2. Incidence counting

For a closed triangulation, counting edge-face incidences
by faces gives three per face and by edges gives two per
edge. We record this equality as a hypothesis on the counts.

Exercise 2. Verify the tetrahedron incidence count.
-/
def ClosedIncidence (t : Counts) : Prop := 3*t.faces = 2*t.edges
theorem tetra_incidence : ClosedIncidence tetra := by
  unfold ClosedIncidence tetra
  decide
theorem exercise_incidence (t : Counts) (h : ClosedIncidence t) :
    3*t.faces = 2*t.edges := h

/-!
# 3. Euler characteristic in vertex form

Substituting the incidence identity eliminates the face
count from six times the Euler characteristic.

Exercise 3. Derive the vertex-edge form.
-/
theorem chi_vertex (t : Counts) (h : ClosedIncidence t) :
    6*chi t = 6*t.vertices - 2*t.edges := by
  unfold ClosedIncidence at h
  simp [chi]
  omega
theorem exercise_chi : 6*chi tetra = 6*tetra.vertices - 2*tetra.edges :=
  chi_vertex _ tetra_incidence

/-!
# 4. Degree data

Vertex degrees count edge endpoints. Their sum is twice
the number of edges. A degree list gives a convenient
finite representation of this data.

Exercise 4. Sum a list of degrees.
-/
def sum : List Int → Int
  | [] => 0
  | x :: xs => x + sum xs
def defect (d : Int) : Int := 6-d
def defects : List Int → Int
  | [] => 0
  | x :: xs => defect x + defects xs
theorem exercise_degrees : sum [3,3,3,3] = 12 := by decide

/-!
# 5. Total defect

For an equilateral triangular mesh, six triangles meet
flatly at an interior vertex. The combinatorial defect
is six minus the vertex degree.

Exercise 5. Compute the total defect of four degree-three vertices.
-/
theorem defect_sum (ds : List Int) : defects ds = 6*(ds.length : Int) - sum ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [defects, defect, ih, sum, List.length_cons]
    have e : ((ds.length + 1 : Nat) : Int) = (ds.length : Int)+1 := rfl
    rw [e]
    omega
theorem exercise_defect : defects [3,3,3,3] = 12 := by decide

/-!
# 6. The combinatorial Gauss-Bonnet identity

When the degree sum equals twice the edge count, the total
defect is six times the Euler characteristic.

Exercise 6. Apply both incidence hypotheses.
-/
theorem gauss_bonnet (t : Counts) (ds : List Int)
    (hc : ClosedIncidence t) (hv : (ds.length : Int) = t.vertices)
    (hd : sum ds = 2*t.edges) : defects ds = 6*chi t := by
  rw [defect_sum, hv, hd, chi_vertex t hc]
theorem exercise_gauss : defects [3,3,3,3] = 6*chi tetra := by
  decide

/-!
# 7. Adding degree data

Concatenating degree lists adds the sums of both degrees
and defects. This is useful for decomposing a mesh into
pieces before accounting for their shared boundaries.

Exercise 7. Combine two degree lists.
-/
theorem sum_append (a b : List Int) : sum (a ++ b) = sum a + sum b := by
  induction a with
  | nil => simp [sum]
  | cons x xs ih =>
    simp only [List.cons_append, sum, ih]
    omega
theorem defects_append (a b : List Int) : defects (a ++ b) = defects a + defects b := by
  induction a with
  | nil => simp [defects]
  | cons x xs ih =>
    simp only [List.cons_append, defects, ih]
    omega
theorem exercise_join : defects ([3,3] ++ [3,3]) = 12 := by decide

/-!
# 8. Uniform degrees

A regular degree pattern has the same defect at each
vertex. The resulting formula can test candidate meshes.

Exercise 8. Compute the defect of a flat degree-six vertex.
-/
theorem flat_defect : defect 6 = 0 := by decide
theorem degree_five : defect 5 = 1 := by decide
theorem degree_seven : defect 7 = -1 := by decide
theorem defect_sign (d : Int) (h : d ≤ 6) : 0 ≤ defect d := by
  unfold defect
  omega
theorem exercise_sign : 0 ≤ defect 4 := defect_sign _ (by decide)

/-!
# 9. A numerical consistency condition

The total defect of a spherical triangulation is twelve
under the incidence hypotheses. This constrains possible
degree sequences.

Exercise 9. Derive the defect for Euler characteristic two.
-/
theorem sphere_defect (t : Counts) (ds : List Int)
    (hc : ClosedIncidence t) (hv : (ds.length : Int) = t.vertices)
    (hd : sum ds = 2*t.edges) (hs : chi t = 2) : defects ds = 12 := by
  rw [gauss_bonnet t ds hc hv hd, hs]
  rfl
theorem exercise_sphere : defects [3,3,3,3] = 12 := exercise_defect

/-!
# 10. Scope

This identity is combinatorial. A smooth surface has
curvature and area, and the smooth Gauss-Bonnet theorem
requires geometric hypotheses. Minimality introduces an
additional variational problem.

Exercise 10. Recover the tetrahedral total from Euler characteristic.
-/
theorem exercise_euler (t : Counts) (ds : List Int)
    (hc : ClosedIncidence t) (hv : (ds.length : Int) = t.vertices)
    (hd : sum ds = 2*t.edges) : defects ds = 6*chi t :=
  gauss_bonnet _ _ hc hv hd

end G44
