import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Linear algebra: coordinates, systems and matrices

This chapter develops coordinate calculations, spans and Euclidean geometry.
It follows the subject order of Chapter 1 of Duc-Tam Nguyen, Math 3.0,
Volume A1 (2026), licensed CC BY-NC-SA 4.0. The exposition and proofs
below are newly written. This is a working chapter, with some source
exercises still awaiting formalization.
-/

namespace AItoBit.VectorChapter2026

/-!
## 1. Coordinates and arithmetic

A vector is a function from a finite set of positions to the scalars.
Equality of functions reduces to equality at each position. Addition
and scaling are defined coordinate by coordinate.
-/

theorem coordinate_ext {n : ℕ} (u v : Fin n → ℝ)
    (h : ∀ i, u i = v i) : u = v := funext h

theorem vector_rules {n : ℕ} (u v w : Fin n → ℝ) (c d : ℝ) :
    u + v = v + u ∧ (u + v) + w = u + (v + w) ∧
    v + 0 = v ∧ v + (-v) = 0 ∧ (1 : ℝ) • v = v ∧
    (c*d) • v = c • (d • v) ∧
    c • (u+v) = c • u + c • v ∧
    (c+d) • v = c • v + d • v := by
  constructor
  · exact add_comm _ _
  constructor
  · exact add_assoc _ _ _
  constructor
  · exact add_zero _
  constructor
  · exact add_neg_cancel _
  constructor
  · exact one_smul _ _
  constructor
  · exact mul_smul _ _ _
  constructor
  · exact smul_add _ _ _
  · exact add_smul _ _ _

/-!
## 2. Linear combinations

The span of a family consists of finite linear combinations of its
members. The submodule construction records closure under addition
and scaling. To establish membership it suffices to supply weights.
-/

theorem span_closed {n : ℕ} (s : Set (Fin n → ℝ))
    {u v : Fin n → ℝ} (hu : u ∈ Submodule.span ℝ s)
    (hv : v ∈ Submodule.span ℝ s) (c : ℝ) :
    (0 : Fin n → ℝ) ∈ Submodule.span ℝ s ∧
    u+v ∈ Submodule.span ℝ s ∧ c • u ∈ Submodule.span ℝ s := by
  exact ⟨(Submodule.span ℝ s).zero_mem,
    (Submodule.span ℝ s).add_mem hu hv,
    (Submodule.span ℝ s).smul_mem c hu⟩

theorem span_generators {n : ℕ} (s : Set (Fin n → ℝ))
    {u : Fin n → ℝ} (hu : u ∈ s) : u ∈ Submodule.span ℝ s :=
  Submodule.subset_span hu

/-!
## 3. Inner products and length

In a real inner product space, the inner product generalizes the
coordinate dot product. The norm is the square root of the inner
product of a vector with itself. We use this abstraction to prove
identities that hold in every finite Euclidean space.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pythagoras (u v : E) (h : inner ℝ u v = 0) :
    ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, h, real_inner_comm u v, h]
  simp only [real_inner_self_eq_norm_sq]
  ring

theorem cauchy_schwarz (u v : E) :
    |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v

theorem triangle (u v : E) : ‖u+v‖ ≤ ‖u‖ + ‖v‖ :=
  norm_add_le _ _

theorem parallelogram (u v : E) :
    ‖u+v‖^2 + ‖u-v‖^2 = 2*‖u‖^2 + 2*‖v‖^2 := by
  rw [parallelogram_law_with_norm ℝ u v]
  ring

theorem polarization (u v : E) :
    4 * inner ℝ u v = ‖u+v‖^2 - ‖u-v‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_comm v u]
  ring

/-!
## 4. Three coordinates

For explicit computations we use a triple of real numbers. The cross
product is specified by its three coordinates. Expanding these
coordinates reduces its basic identities to polynomial arithmetic.
-/

abbrev R3 := ℝ × ℝ × ℝ

def dot (u v : R3) : ℝ := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def cross (u v : R3) : R3 :=
  (u.2.1*v.2.2-u.2.2*v.2.1,
   u.2.2*v.1-u.1*v.2.2,
   u.1*v.2.1-u.2.1*v.1)

theorem dot_comm (u v : R3) : dot u v = dot v u := by
  unfold dot
  ring

theorem cross_orthogonal (u v : R3) :
    dot (cross u v) u = 0 ∧ dot (cross u v) v = 0 := by
  constructor <;> unfold dot cross <;> dsimp <;> ring

theorem cross_antisymmetric (u v : R3) :
    cross v u = -(cross u v) := by
  ext <;> simp [cross] <;> ring

theorem cross_add (u v w : R3) :
    cross (u+v) w = cross u w + cross v w := by
  ext <;> simp [cross] <;> ring

theorem cross_scale (c : ℝ) (u v : R3) :
    cross (c • u) v = c • cross u v := by
  ext <;> simp [cross, smul_eq_mul] <;> ring

theorem lagrange (u v : R3) :
    dot (cross u v) (cross u v) = dot u u * dot v v - (dot u v)^2 := by
  unfold dot cross
  dsimp
  ring

theorem triple_cyclic (u v w : R3) :
    dot u (cross v w) = dot v (cross w u) := by
  unfold dot cross
  dsimp
  ring

theorem triple_cross (u v w : R3) :
    cross u (cross v w) = (dot u w) • v - (dot u v) • w := by
  ext <;> simp [cross, dot, smul_eq_mul] <;> ring

theorem jacobi (u v w : R3) :
    cross u (cross v w) + cross v (cross w u) + cross w (cross u v) = 0 := by
  ext <;> simp [cross] <;> ring

/-!
## 5. Worked exercises

Each calculation below states a coordinate claim explicitly. The
proof checks it using arithmetic or polynomial identities. The
examples correspond to the first ten exercises of the source chapter.
-/

theorem exercise_1_1 :
    dot (1,2,-1) (3,0,2) = 1 ∧
    dot (1,2,-1) (1,2,-1) = 6 ∧ dot (3,0,2) (3,0,2) = 13 := by
  norm_num [dot]

theorem exercise_1_2 :
    dot (1,1,0) (0,1,1) = 1 ∧
    (1:ℝ)^2 + 1^2 = 2 ∧
    (-4:ℝ) = -2 * 2 := by norm_num [dot]

theorem exercise_1_3 :
    dot (3/13,4/13,12/13) (3/13,4/13,12/13) = 1 ∧
    dot (-2/3,4/3,-4/3) (-2/3,4/3,-4/3) = 4 := by
  norm_num [dot]

theorem exercise_1_4 :
    (2:ℝ) • ((1,2) : ℝ × ℝ) + (1:ℝ) • ((3,-1) : ℝ × ℝ) = (5,3) ∧
    (3:ℝ) • ((1,2) : ℝ × ℝ) + (-1:ℝ) • ((3,-1) : ℝ × ℝ) = (0,7) := by
  norm_num [Prod.ext_iff, smul_eq_mul]

theorem exercise_1_5 :
    dot (3,-1,4) (1,0,2) = 11 ∧
    ((2,-1,3) : R3) + ((4,0,1) - (2,-1,3)) = (4,0,1) := by
  norm_num [dot, Prod.ext_iff]

theorem exercise_1_6 :
    cross (1,2,3) (4,5,6) = (-3,6,-3) ∧
    dot (-3,6,-3) (-3,6,-3) = 54 := by
  norm_num [cross, dot, Prod.ext_iff]

theorem exercise_1_7 :
    dot (1,1,-1) (1,0,0) = 1 ∧ dot (1,1,-1) (0,1,0) = 1 ∧
    dot (1,1,-1) (1,1,1) = 1 ∧ dot (1,1,-1) (2,3,4) = 1 := by
  norm_num [dot]

theorem exercise_1_8 :
    (dot (1,1,-1) (2,1,3) - 1)^2 = (1:ℝ) ∧
    ((12:ℝ)-3)^2 / dot (1,2,2) (1,2,2) = 9 := by
  norm_num [dot]

theorem exercise_1_9 :
    ((2:ℝ) • ((1,2,0) : R3) + (1:ℝ) • ((0,1,1) : R3)) = (2,5,1) ∧
    dot (1,2,0) (cross (0,1,1) (2,5,1)) = 0 := by
  norm_num [cross, dot, Prod.ext_iff, smul_eq_mul]

theorem exercise_1_10 (t : ℝ) :
    (4-t)^2 + (1-2*t)^2 = 5*(t-6/5)^2 + 49/5 := by ring

/-!
The last identity completes the square. Since a square is nonnegative,
the minimum occurs at the parameter six fifths. The squared distance
is forty-nine fifths.
-/

theorem exercise_1_10_min (t : ℝ) :
    (49:ℝ)/5 ≤ (4-t)^2 + (1-2*t)^2 := by
  rw [exercise_1_10]
  nlinarith [sq_nonneg (t-6/5)]

theorem heron_polynomial (a b c : ℝ) :
    4*a^2*b^2 - (a^2+b^2-c^2)^2 =
    (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) := by ring


/-!
## 6. Linear systems

A system asks for a vector whose image under a linear map is a
specified target. An elementary operation on equations preserves
the common solution set when the operation can be reversed.
The following scalar identities apply pointwise to each candidate.
-/

theorem swap_equations (a b c d : ℝ) :
    (a = b ∧ c = d) ↔ (c = d ∧ a = b) := and_comm

theorem scale_equation (a b c : ℝ) (hc : c ≠ 0) :
    c*a = c*b ↔ a = b := by
  constructor
  · intro h
    have hz : c*(a-b) = 0 := by rw [mul_sub, h, sub_self]
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact (hc h0).elim
    · exact sub_eq_zero.mp h0
  · intro h
    rw [h]

theorem add_equation (a b c d t : ℝ) :
    (a = b ∧ c = d) ↔ (a = b ∧ c+t*a = d+t*b) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hab, h⟩
    subst b
    exact ⟨rfl, by linarith⟩

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

theorem homogeneous_closed (A : V →ₗ[ℝ] W) {x y : V}
    (hx : A x = 0) (hy : A y = 0) (a b : ℝ) :
    A (a • x + b • y) = 0 := by
  simp [map_add, map_smul, hx, hy]

theorem solution_structure (A : V →ₗ[ℝ] W) (p x : V) :
    A x = A p ↔ ∃ z : V, A z = 0 ∧ x = p+z := by
  constructor
  · intro h
    refine ⟨x-p, ?_, ?_⟩
    · rw [map_sub, h, sub_self]
    · abel
  · rintro ⟨z, hz, rfl⟩
    simp [map_add, hz]

theorem rank_nullity [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] W) :
    Module.finrank ℝ A.range + Module.finrank ℝ A.ker =
      Module.finrank ℝ V := A.finrank_range_add_finrank_ker

/-!
## 7. Elimination exercises

Eliminating a variable forms a new equation by subtracting a
multiple of another one. Back substitution then recovers the
remaining variables. The uniqueness statements below check the
result for every solution of each displayed system.
-/

theorem exercise_2_1a (x y : ℝ) :
    (x+3*y = 5 ∧ 2*x-y = 3) ↔ (x = 2 ∧ y = 1) := by
  constructor
  · rintro ⟨h, k⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem exercise_2_1b (x y : ℝ) :
    (2*x+4*y = 6 ∧ 3*x+5*y = 7) ↔ (x = -1 ∧ y = 2) := by
  constructor
  · rintro ⟨h, k⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem exercise_2_2 (x y z : ℝ) :
    (x+2*y+z = 3 ∧ 2*x+5*y+3*z = 8 ∧ -x+y+4*z = 9) ↔
      (x = 2 ∧ y = -1 ∧ z = 3) := by
  constructor
  · rintro ⟨h, k, l⟩
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

theorem elimination_step (a b c d : ℝ) :
    (2*a+4*b) - 2*(a+2*b) = 0 ∧
    (2*c+4*d) - 2*(c+2*d) = 0 := by
  constructor <;> ring


/-!
## 8. Matrices and composition

A matrix sends a coordinate vector to a linear combination of its
columns. Multiplying two matrices describes composition in the same
order as the associated functions. Transposition exchanges the
roles of row and column.
-/

open scoped Matrix

theorem matrix_composition {m n p : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (x : p → ℝ) :
    A.mulVec (B.mulVec x) = (A*B).mulVec x :=
  Matrix.mulVec_mulVec x A B

theorem transpose_product {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A*B).transpose = B.transpose * A.transpose :=
  Matrix.transpose_mul A B

theorem gram_symmetric {m n : Type*} [Fintype m] (A : Matrix m n ℝ) :
    (A.transpose * A).transpose = A.transpose * A := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem inverse_product {n : Type*} [Fintype n] [DecidableEq n]
    (A B C D : Matrix n n ℝ)
    (hAC : A*C = 1) (hCA : C*A = 1)
    (hBD : B*D = 1) (hDB : D*B = 1) :
    (A*B)*(D*C) = 1 ∧ (D*C)*(A*B) = 1 := by
  constructor
  · calc
      (A*B)*(D*C) = A*((B*D)*C) := by simp only [mul_assoc]
      _ = 1 := by rw [hBD, one_mul, hAC]
  · calc
      (D*C)*(A*B) = D*((C*A)*B) := by simp only [mul_assoc]
      _ = 1 := by rw [hCA, one_mul, hDB]

/-!
## 9. Two by two calculations

For small examples the entries can be checked directly. In the
singular example the first column of a hypothetical inverse would
satisfy two incompatible equations.
-/

def matrix2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; c, d]

theorem exercise_3_2a :
    matrix2 3 1 5 2 * matrix2 2 (-1) (-5) 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrix2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem exercise_3_2b : ¬ ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
    matrix2 2 4 1 2 * B = 1 := by
  rintro ⟨B, h⟩
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  norm_num [matrix2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h10
  linarith

theorem nilpotent_example : matrix2 0 1 0 0 ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, matrix2, Matrix.mul_apply, Fin.sum_univ_two]

theorem projection_example :
    matrix2 (1/2) (1/2) (1/2) (1/2) ^ 2 =
      matrix2 (1/2) (1/2) (1/2) (1/2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, matrix2, Matrix.mul_apply, Fin.sum_univ_two]

end AItoBit.VectorChapter2026
